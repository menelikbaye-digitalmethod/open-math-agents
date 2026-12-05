import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H3
-- Credit: @survexman

/-! The abundance bound with sharpened chain weights forces the suppliers of 5 and 7
to be exactly 19 and 13.  What is left is split by whether 37 (the least possible
supplier of 19) divides n. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2 (eq_one_of_pos_not_ge_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1 (remove_charge)

-- Residual case: 19 supplies 5, 13 supplies 7, and 37 (supplier of 19) is present.
def H1 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    13 ∣ n → 19 ∣ n → ¬17 ∣ n → ¬23 ∣ n → 37 ∣ n →
    (∑ q ∈ ((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5, (q+1).factorization 3) ≤ 2 →
    padicValNat 2 n ≤ A

-- Residual case: 19 supplies 5, 13 supplies 7, and 37 is absent.
def H2 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    13 ∣ n → 19 ∣ n → ¬17 ∣ n → ¬23 ∣ n → ¬37 ∣ n →
    (∑ q ∈ ((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5, (q+1).factorization 3) ≤ 2 →
    padicValNat 2 n ≤ A

lemma B_anti' {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : ((((b : ℕ) : ℚ)+1)/(((b : ℕ) : ℚ)-1)) ≤ ((((a : ℕ) : ℚ)+1)/(((a : ℕ) : ℚ)-1)) := by
  simpa using B_anti ha hab

lemma G_bounds {a5 a7 a13 a29 : ℚ} {G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ}
    (hG : ∀ (a5 a7 a13 a29 : ℚ) (p : ℕ), G a5 a7 a13 a29 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=29 then a29 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (b5 : 6/5 ≤ a5 ∧ a5 ≤ 3/2) (b7 : 8/7 ≤ a7 ∧ a7 ≤ 4/3)
    (b13 : 14/13 ≤ a13 ∧ a13 ≤ 7/6) (b29 : 30/29 ≤ a29 ∧ a29 ≤ 15/14) {p : ℕ} (hp : p.Prime) :
    1 ≤ G a5 a7 a13 a29 p ∧ G a5 a7 a13 a29 p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) ∧
      (p ≠ 3 → 1+1/(p:ℚ) ≤ G a5 a7 a13 a29 p) := by
  obtain ⟨l5,r5⟩ := b5
  obtain ⟨l7,r7⟩ := b7
  obtain ⟨l13,r13⟩ := b13
  obtain ⟨l29,r29⟩ := b29
  by_cases h3 : p=3
  · subst p
    refine ⟨by simp [hG],by norm_num [hG],fun h => (h rfl).elim⟩
  by_cases h5 : p=5
  · subst p
    have e : G a5 a7 a13 a29 5 = a5 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h7 : p=7
  · subst p
    have e : G a5 a7 a13 a29 7 = a7 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h13 : p=13
  · subst p
    have e : G a5 a7 a13 a29 13 = a13 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h29 : p=29
  · subst p
    have e : G a5 a7 a13 a29 29 = a29 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h31 : p=31
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h61 : p=61
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h11 : p=11
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h43 : p=43
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  have e : G a5 a7 a13 a29 p = ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) := by simp [hG,h3,h5,h7,h13,h29,h31,h61,h11,h43]
  rw [e]
  have h := one_add_le_B hp.two_le
  have h' : 0 ≤ 1/(p:ℚ) := by positivity
  exact ⟨by linarith,le_rfl,fun _ => h⟩

lemma G_step {m : ℕ} {P : Finset ℕ} {a5 a7 a13 a29 : ℚ} {G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ}
    (hG : ∀ (a5 a7 a13 a29 : ℚ) (p : ℕ), G a5 a7 a13 a29 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=29 then a29 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (s5 : ∀ p ∈ P, 5 ∣ p+1 → (6/5)*G a5 a7 a13 a29 p ≤ a5)
    (s7 : ∀ p ∈ P, 7 ∣ p+1 → (8/7)*G a5 a7 a13 a29 p ≤ a7)
    (s13 : a13 ≠ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 13 ∣ p+1 → (14/13)*G a5 a7 a13 a29 p ≤ a13)
    (s29 : a29 ≠ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 29 ∣ p+1 → (30/29)*G a5 a7 a13 a29 p ≤ a29)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
    (hchange : G a5 a7 a13 a29 c ≠ ((((c : ℕ) : ℚ)+1)/(((c : ℕ) : ℚ)-1))) :
    (1+1/(c:ℚ))*G a5 a7 a13 a29 p ≤ G a5 a7 a13 a29 c := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨_,_,unique,_,_,_,_,sat⟩ := facts hP hK E
  by_cases small : c ∈ ({3,5,7,13,29,31,61,11,43} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h3 hc).elim
    · have e : G a5 a7 a13 a29 5 = a5 := by simp [hG]
      have := s5 p hp hd
      rw [e]
      norm_num
      linarith
    · have e : G a5 a7 a13 a29 7 = a7 := by simp [hG]
      have := s7 p hp hd
      rw [e]
      norm_num
      linarith
    · have e : G a5 a7 a13 a29 13 = a13 := by simp [hG]
      rw [e] at hchange ⊢
      have := s13 hchange p hp hd
      norm_num
      linarith
    · have e : G a5 a7 a13 a29 29 = a29 := by simp [hG]
      rw [e] at hchange ⊢
      have := s29 hchange p hp hd
      norm_num
      linarith
    · rw [unique 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)]
      norm_num [hG]
    · exact (sat 61 (by decide) (by decide) (by decide) (by decide) p hp hd).elim
    · rw [unique 11 (by decide) (by decide) (by decide) p hp 43 h43 hd (by decide)]
      norm_num [hG]
    · rw [unique 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)]
      norm_num [hG]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at small
    obtain ⟨a,b,d,e,f,g,h,i,j⟩ := small
    exact (hchange (by simp [hG,a,b,d,e,f,g,h,i,j])).elim

lemma singleton_product {L : Finset ℕ} (v : ℚ) (h : 1≤v) (k : ℕ) :
    (∏ q ∈ L, (if q=k then v else 1)) ≤ v := by
  classical
  by_cases hk : k ∈ L <;> simp [Finset.prod_ite_eq',hk,h]

lemma pay {q : ℕ} (hq : q.Prime) (hd : 3 ∣ q+1)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ))
    (hne : q≠2 ∧ q≠5 ∧ q≠11 ∧ q≠17 ∧ q≠23 ∧ q≠47) :
    ((((q : ℕ) : ℚ)+1)/(((q : ℕ) : ℚ)-1)) ≤ ((71:ℚ)/70) ^ (q+1).factorization 3 := by
  have ye : (1:ℚ) ≤ ((71:ℚ)/70) := by norm_num
  have hpos := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega) hd
  by_cases h191 : 191 ≤ q
  · exact (B_anti' (by decide) h191).trans ((by norm_num  : ((((191 : ℕ) : ℚ)+1)/(((191 : ℕ) : ℚ)-1)) ≤ ((71:ℚ)/70)^1).trans
      (pow_le_pow_right₀ ye hpos))
  · have check : ∀ x : Fin 191, x.val.Prime → 3 ∣ x.val+1 →
        x.val ∈ ({2,5,11,17,23,47,53,71,107} : Finset ℕ) ∨ 5 ∣ x.val+1 ∨ 7 ∣ x.val+1 ∨
        11 ∣ x.val+1 ∨ 13 ∣ x.val+1 ∨ 17 ∣ x.val+1 ∨ 19 ∣ x.val+1 ∨ 23 ∣ x.val+1 ∨
        29 ∣ x.val+1 ∨ 31 ∣ x.val+1 := by decide +kernel
    have no (c : ℕ) (hc : c.Prime) (h2 : c≠2) (h3 : c≠3) : ¬ c ∣ q+1 :=
      fun h => h3 (Finset.mem_singleton.mp (leaf c hc h2 h))
    rcases check ⟨q,by omega⟩ hq hd with h|h|h|h|h|h|h|h|h|h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h|h|h|h|h|h|h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · subst q
        have hh : 3 ≤ (53+1 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
        exact (by norm_num  : ((((53 : ℕ) : ℚ)+1)/(((53 : ℕ) : ℚ)-1)) ≤ ((71:ℚ)/70)^3).trans (pow_le_pow_right₀ ye hh)
      · subst q
        have hh : 2 ≤ (71+1 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
        exact (by norm_num  : ((((71 : ℕ) : ℚ)+1)/(((71 : ℕ) : ℚ)-1)) ≤ ((71:ℚ)/70)^2).trans (pow_le_pow_right₀ ye hh)
      · subst q
        have hh : 3 ≤ (107+1 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
        exact (by norm_num  : ((((107 : ℕ) : ℚ)+1)/(((107 : ℕ) : ℚ)-1)) ≤ ((71:ℚ)/70)^3).trans (pow_le_pow_right₀ ye hh)
    · exact (no 5 (by decide) (by decide) (by decide) h).elim
    · exact (no 7 (by decide) (by decide) (by decide) h).elim
    · exact (no 11 (by decide) (by decide) (by decide) h).elim
    · exact (no 13 (by decide) (by decide) (by decide) h).elim
    · exact (no 17 (by decide) (by decide) (by decide) h).elim
    · exact (no 19 (by decide) (by decide) (by decide) h).elim
    · exact (no 23 (by decide) (by decide) (by decide) h).elim
    · exact (no 29 (by decide) (by decide) (by decide) h).elim
    · exact (no 31 (by decide) (by decide) (by decide) h).elim

lemma budget_product {P L Q' : Finset ℕ} {R k : ℕ} (β : ℕ → ℚ) (hsub : L ⊆ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2) (hd : ∀ q ∈ L, 3 ∣ q+1)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ))
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (hr : 1000000 ≤ R) (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (hQ : ∀ q ∈ L, q≠5 → q≠11 → q≠R → q ∈ Q')
    (budget : ∑ q ∈ Q', (q+1).factorization 3 ≤ k) :
    ∏ q ∈ L, β q ≤ β 11 * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * β 5 * (((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70)) * ((71:ℚ)/70)^k := by
  classical
  let cost (q : ℕ) : ℕ := if q ∈ Q' then (q+1).factorization 3 else 0
  have hcost : ∑ q ∈ L, cost q ≤ k := by
    calc
      ∑ q ∈ L, cost q = ∑ q ∈ L.filter (· ∈ Q'), (q+1).factorization 3 := by
        simp [cost,Finset.sum_filter]
      _ ≤ ∑ q ∈ Q', (q+1).factorization 3 :=
        Finset.sum_le_sum_of_subset (fun q hq => (Finset.mem_filter.mp hq).2)
      _ ≤ k := budget
  have ye : 1 ≤ ((71:ℚ)/70) := by norm_num
  have be : 1 ≤ ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) := by norm_num 
  have ce : 1 ≤ β 11 := (hweak 11 (by decide)).1
  have de : 1 ≤ ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) := by norm_num 
  have ae : 1 ≤ β 5 := (hweak 5 (by decide)).1
  let a := fun q : ℕ => if q=11 then β 11 else 1
  let b := fun q : ℕ => if q=R then ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) else 1
  let c := fun q : ℕ => if q=5 then β 5 else 1
  let d := fun q : ℕ => if q=47 then ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) else 1
  have pa (q : ℕ) : 1 ≤ a q := by dsimp [a]; split_ifs <;> first | assumption | rfl
  have pb (q : ℕ) : 1 ≤ b q := by dsimp [b]; split_ifs <;> first | assumption | rfl
  have pc (q : ℕ) : 1 ≤ c q := by dsimp [c]; split_ifs <;> first | assumption | rfl
  have pd (q : ℕ) : 1 ≤ d q := by dsimp [d]; split_ifs <;> first | assumption | rfl
  have base (q : ℕ) : 1 ≤ ((71:ℚ)/70) ^ cost q := one_le_pow₀ ye
  have localBound (q : ℕ) (hq : q ∈ L) :
      β q ≤ a q * b q * c q * d q * ((71:ℚ)/70) ^ cost q := by
    have hqp := hsub hq
    have hdq := hd q hq
    have A := pa q
    have Bb := pb q
    have C := pc q
    have D := pd q
    have Y := base q
    by_cases he : q=11
    · have ea : a q = β q := by simp [a,he]
      rw [ea]
      have h0 : 0 ≤ β q := by linarith [(hweak q (hP q hqp).1).1]
      have : 1 ≤ b q * c q * d q * ((71:ℚ)/70) ^ cost q :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le Bb C) D) Y
      calc β q = β q * 1 := (mul_one _).symm
        _ ≤ β q * (b q * c q * d q * ((71:ℚ)/70) ^ cost q) := mul_le_mul_of_nonneg_left this h0
        _ = β q * b q * c q * d q * ((71:ℚ)/70) ^ cost q := by ring
    by_cases hR : q=R
    · have hn : β q ≤ ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) :=
        (hweak q (hP q hqp).1).2.trans (B_anti' (by decide) (by omega))
      have eb : b q = ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) := by simp [b,hR]
      rw [eb]
      have : 1 ≤ a q * c q * d q * ((71:ℚ)/70) ^ cost q :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le A C) D) Y
      calc β q ≤ ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) := hn
        _ = ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * 1 := (mul_one _).symm
        _ ≤ ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * (a q * c q * d q * ((71:ℚ)/70) ^ cost q) :=
          mul_le_mul_of_nonneg_left this (by linarith)
        _ = a q * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * c q * d q * ((71:ℚ)/70) ^ cost q := by ring
    by_cases hq5 : q=5
    · have ec : c q = β q := by simp [c,hq5]
      rw [ec]
      have h0 : 0 ≤ β q := by linarith [(hweak q (hP q hqp).1).1]
      have : 1 ≤ a q * b q * d q * ((71:ℚ)/70) ^ cost q :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le A Bb) D) Y
      calc β q = β q * 1 := (mul_one _).symm
        _ ≤ β q * (a q * b q * d q * ((71:ℚ)/70) ^ cost q) := mul_le_mul_of_nonneg_left this h0
        _ = a q * b q * β q * d q * ((71:ℚ)/70) ^ cost q := by ring
    have hQ' : q ∈ Q' := hQ q hq hq5 he hR
    have hf : cost q = (q+1).factorization 3 := if_pos hQ'
    have hpos := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega) hdq
    have ea : a q = 1 := if_neg he
    have eb : b q = 1 := if_neg hR
    have ec : c q = 1 := if_neg hq5
    rw [ea,eb,ec,hf,one_mul,one_mul,one_mul]
    by_cases h47 : q=47
    · have ed : d q = ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) := if_pos h47
      rw [ed]
      have hy : ((71:ℚ)/70) ≤ ((71:ℚ)/70) ^ (q+1).factorization 3 := by
        simpa using pow_le_pow_right₀ ye hpos
      have h1 : β q ≤ ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) := h47 ▸ (hweak q (hP q hqp).1).2
      have h2 : ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) = ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) * ((71:ℚ)/70) := by norm_num 
      calc β q ≤ ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) := h1
        _ = ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) * ((71:ℚ)/70) := h2
        _ ≤ ((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70) * ((71:ℚ)/70) ^ (q+1).factorization 3 :=
          mul_le_mul_of_nonneg_left hy (by linarith)
    · have ed : d q = 1 := if_neg h47
      rw [ed,one_mul]
      exact (hweak q (hP q hqp).1).2.trans (pay (hP q hqp).1 hdq (leaf q hq)
        ⟨(hP q hqp).2,hq5,he,fun h => h17 (h ▸ hqp),fun h => h23 (h ▸ hqp),h47⟩)
  have hprod := Finset.prod_le_prod
    (fun q hq => ((hweak q (hP q (hsub hq)).1).1.trans' (by norm_num))) localBound
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at hprod
  apply hprod.trans
  gcongr
  · exact singleton_product _ ce _
  · exact singleton_product _ de _
  · exact singleton_product _ ae _
  · exact singleton_product _ be _

lemma global_bound {m R k : ℕ} {P Q' : Finset ℕ} (β : ℕ → ℚ)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (hb : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 → β c ≠ ((((c : ℕ) : ℚ)+1)/(((c : ℕ) : ℚ)-1)) → (1+1/(c:ℚ))*β p ≤ β c)
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (hQ : ∀ q ∈ P, 3 ∣ q+1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ)) →
      q≠5 → q≠11 → q≠R → q ∈ Q')
    (budget : ∑ q ∈ Q', (q+1).factorization 3 ≤ k) :
    2 ≤ (1+1/(2:ℚ)^20)*(244/243)*
      ((β 3*β 7*β 31*β 127)*(2048/2047))*
      (β 11 * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * β 5 * (((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70)) * ((71:ℚ)/70)^k) := by
  classical
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨L,hL,leaf,hmain⟩ := master_gen hP hK (by decide) E β hb
    (fun p hp c hc hd _ hne => step p hp c hc hd hne)
  let M := L.filter (fun q => ¬ 3 ∣ q+1)
  let Z := L.filter (fun q => ¬ ¬ 3 ∣ q+1)
  have zp (q : ℕ) (hq : q ∈ L) : 0 < β q := by linarith only [(hweak q (hP q (hL hq)).1).1]
  have boundM : ∏ q ∈ M, β q ≤ (β 3*β 7*β 31*β 127)*(2048/2047) := by
    apply mersenne_bound
    · exact fun q hq => (hP q (hL (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL,hnd⟩ := Finset.mem_filter.mp hq
      apply two_pow_of_no_odd_prime
      intro c hc hc2 hcd
      exact hnd ((Finset.mem_singleton.mp (leaf q hqL c hc hc2 hcd)) ▸ hcd)
    · exact fun q hq => ⟨zp q (Finset.mem_filter.mp hq).1,(hb q (hL (Finset.mem_filter.mp hq).1)).2⟩
    · exact ⟨(hweak 3 (by decide)).1,(hweak 7 (by decide)).1,(hweak 31 (by decide)).1,(hweak 127 (by decide)).1⟩
  have boundZ := budget_product (P:=P) (L:=Z) (Q':=Q') (R:=R) (k:=k) β
    (fun _ hq => hL (Finset.mem_filter.mp hq).1)
    hP (fun _ hq => not_not.mp (Finset.mem_filter.mp hq).2)
    (fun q hq => leaf q (Finset.mem_filter.mp hq).1) hweak hR h17 h23
    (fun q hq h5 h11 hqR => hQ q (hL (Finset.mem_filter.mp hq).1)
      (not_not.mp (Finset.mem_filter.mp hq).2) (leaf q (Finset.mem_filter.mp hq).1) h5 h11 hqR)
    budget
  have hm' := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^20)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) hm)
  have bin : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^20 := by linarith
  have nonM : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg (fun q hq => (zp q (Finset.mem_filter.mp hq).1).le)
  have nonZ : 0 ≤ ∏ q ∈ Z, β q := Finset.prod_nonneg (fun q hq => (zp q (Finset.mem_filter.mp hq).1).le)
  have hl : ∏ q ∈ L, β q = (∏ q ∈ M, β q)*(∏ q ∈ Z, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => ¬3 ∣ q+1) β).symm
  rw [hl] at hmain
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.cast_ofNat] at hmain
  refine hmain.trans ?_
  rw [←mul_assoc _ (∏ q ∈ M, β q) _]
  gcongr <;> first | assumption | positivity | exact mul_nonneg (by positivity) (nonM.trans boundM)

lemma G_bound {m R k : ℕ} {P Q' : Finset ℕ} {a5 a7 a13 a29 : ℚ} {G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ}
    (hG : ∀ (a5 a7 a13 a29 : ℚ) (p : ℕ), G a5 a7 a13 a29 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=29 then a29 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (b5 : 6/5 ≤ a5 ∧ a5 ≤ 3/2) (b7 : 8/7 ≤ a7 ∧ a7 ≤ 4/3)
    (b13 : 14/13 ≤ a13 ∧ a13 ≤ 7/6) (b29 : 30/29 ≤ a29 ∧ a29 ≤ 15/14)
    (s5 : ∀ p ∈ P, 5 ∣ p+1 → (6/5)*G a5 a7 a13 a29 p ≤ a5)
    (s7 : ∀ p ∈ P, 7 ∣ p+1 → (8/7)*G a5 a7 a13 a29 p ≤ a7)
    (s13 : a13 ≠ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 13 ∣ p+1 → (14/13)*G a5 a7 a13 a29 p ≤ a13)
    (s29 : a29 ≠ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 29 ∣ p+1 → (30/29)*G a5 a7 a13 a29 p ≤ a29)
    (hQ : ∀ q ∈ P, 3 ∣ q+1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ)) →
      q≠5 → q≠11 → q≠R → q ∈ Q')
    (budget : ∑ q ∈ Q', (q+1).factorization 3 ≤ k) :
    2 ≤ (1+1/(2:ℚ)^20)*(244/243)*
      ((1*a7*(64/61)*((((127 : ℕ) : ℚ)+1)/(((127 : ℕ) : ℚ)-1)))*(2048/2047))*
      ((12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) * a5 * (((((47 : ℕ) : ℚ)+1)/(((47 : ℕ) : ℚ)-1)) / ((71:ℚ)/70)) * ((71:ℚ)/70)^k) := by
  have gb {p : ℕ} (hp : p.Prime) := G_bounds hG b5 b7 b13 b29 hp
  have bound := global_bound (G a5 a7 a13 a29) hP hm hR E
    (fun p hp => ⟨(gb (hP p hp).1).2.2 (fun h => h3 (h ▸ hp)),(gb (hP p hp).1).2.1⟩)
    (fun _ hp _ hc hd hne => G_step hG hP h3 h43 h5503 h61 E s5 s7 s13 s29 hp hc hd hne)
    (fun _ hp => ⟨(gb hp).1,(gb hp).2.1⟩) h17 h23 hQ budget
  have e3 : G a5 a7 a13 a29 3 = 1 := by simp [hG]
  have e7 : G a5 a7 a13 a29 7 = a7 := by simp [hG]
  have e31 : G a5 a7 a13 a29 31 = 64/61 := by simp [hG]
  have e127 : G a5 a7 a13 a29 127 = ((((127 : ℕ) : ℚ)+1)/(((127 : ℕ) : ℚ)-1)) := by simp [hG]
  have e11 : G a5 a7 a13 a29 11 = (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) := by simp [hG]
  have e5 : G a5 a7 a13 a29 5 = a5 := by simp [hG]
  rw [e3,e7,e31,e127,e11,e5] at bound
  exact bound

set_option maxHeartbeats 1000000 in
lemma core {m R u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (hu : u ∈ P) (hv : v ∈ P) (du : 5 ∣ u+1) (dv : 7 ∣ v+1)
    (budget : ∑ q ∈ (P \ {11,31,43,61,5503,R}).erase 5, (q+1).factorization 3 ≤ 2) :
    u = 19 ∧ v = 13 := by
  classical
  obtain ⟨G,hG⟩ : ∃ G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ, ∀ (a5 a7 a13 a29 : ℚ) (p : ℕ), G a5 a7 a13 a29 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=29 then a29 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) := ⟨_,fun _ _ _ _ _ => rfl⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  have gle {a5 a7 a13 a29 : ℚ} (b5 : 6/5 ≤ a5 ∧ a5 ≤ 3/2) (b7 : 8/7 ≤ a7 ∧ a7 ≤ 4/3)
      (b13 : 14/13 ≤ a13 ∧ a13 ≤ 7/6) (b29 : 30/29 ≤ a29 ∧ a29 ≤ 15/14)
      {p f : ℕ} (hp : p ∈ P) (hf2 : 2 ≤ f) (hf : f ≤ p) : G a5 a7 a13 a29 p ≤ ((((f : ℕ) : ℚ)+1)/(((f : ℕ) : ℚ)-1)) :=
    (G_bounds hG b5 b7 b13 b29 (hP p hp).1).2.1.trans (B_anti' hf2 hf)
  have hQ2 : ∀ q ∈ P, 3 ∣ q+1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ)) →
      q≠5 → q≠11 → q≠R → q ∈ (P \ {11,31,43,61,5503,R}).erase 5 := by
    intro q hq hd _ h5 h11 hqR
    refine Finset.mem_erase.mpr ⟨h5,Finset.mem_sdiff.mpr ⟨hq,?_⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨h11,by omega,by omega,by omega,by omega,hqR⟩
  have floor5 {p : ℕ} (hp : p.Prime) (h : 5 ∣ p+1) : 19 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 19, x.val.Prime → ¬ 5 ∣ x.val+1 := by decide +kernel
    exact check ⟨p,hh⟩ hp h
  have floor5' {p : ℕ} (hp : p.Prime) (h : 5 ∣ p+1) (h19 : p≠19) (h29 : p≠29) : 59 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 59, x.val.Prime → 5 ∣ x.val+1 → x.val=19 ∨ x.val=29 := by
      decide +kernel
    have key : p=19 ∨ p=29 := check ⟨p,hh⟩ hp h
    omega
  have floor7 {p : ℕ} (hp : p.Prime) (h : 7 ∣ p+1) (h13 : p≠13) (h41 : p≠41) (h83 : p≠83) :
      97 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 97, x.val.Prime → 7 ∣ x.val+1 → x.val=13 ∨ x.val=41 ∨ x.val=83 := by
      decide +kernel
    have key : p=13 ∨ p=41 ∨ p=83 := check ⟨p,hh⟩ hp h
    omega
  have floor13 {p : ℕ} (hp : p.Prime) (h : 13 ∣ p+1) : 103 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 103, x.val.Prime → ¬ 13 ∣ x.val+1 := by decide +kernel
    exact check ⟨p,hh⟩ hp h
  have floor29 {p : ℕ} (hp : p.Prime) (h : 29 ∣ p+1) : 173 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 173, x.val.Prime → ¬ 29 ∣ x.val+1 := by decide +kernel
    exact check ⟨p,hh⟩ hp h
  by_cases hv13 : v = 13
  · subst v
    by_cases hu19 : u = 19
    · exact ⟨hu19,rfl⟩
    exfalso
    by_cases hu29 : u = 29
    · subst u
      have b5 : (6:ℚ)/5 ≤ (6/5)*((30/29)*((((173 : ℕ) : ℚ)+1)/(((173 : ℕ) : ℚ)-1))) ∧ (6/5)*((30/29)*((((173 : ℕ) : ℚ)+1)/(((173 : ℕ) : ℚ)-1))) ≤ (3:ℚ)/2 := by
        norm_num 
      have b7 : (8:ℚ)/7 ≤ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ∧ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ≤ (4:ℚ)/3 := by
        norm_num 
      have b13 : (14:ℚ)/13 ≤ (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ∧ (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ≤ (7:ℚ)/6 := by norm_num 
      have b29 : (30:ℚ)/29 ≤ (30/29)*((((173 : ℕ) : ℚ)+1)/(((173 : ℕ) : ℚ)-1)) ∧ (30/29)*((((173 : ℕ) : ℚ)+1)/(((173 : ℕ) : ℚ)-1)) ≤ (15:ℚ)/14 := by norm_num 
      have bound := G_bound hG (k:=2) hP hm hR h3 h43 h5503 h61 E h17 h23 b5 b7 b13 b29
        (by
          intro p hp hd
          have := unique 5 (by decide) (by decide) (by decide) p hp 29 hu hd du
          subst p
          exact le_of_eq (by simp [hG]))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp 13 hv hd dv
          subst p
          exact le_of_eq (by simp [hG]))
        (fun _ p hp hd => mul_le_mul_of_nonneg_left
          (gle b5 b7 b13 b29 hp (by decide) (floor13 (hP p hp).1 hd)) (by norm_num))
        (fun _ p hp hd => mul_le_mul_of_nonneg_left
          (gle b5 b7 b13 b29 hp (by decide) (floor29 (hP p hp).1 hd)) (by norm_num))
        hQ2 budget
      norm_num  at bound
    · have b5 : (6:ℚ)/5 ≤ (6/5)*((((59 : ℕ) : ℚ)+1)/(((59 : ℕ) : ℚ)-1)) ∧ (6/5)*((((59 : ℕ) : ℚ)+1)/(((59 : ℕ) : ℚ)-1)) ≤ (3:ℚ)/2 := by norm_num 
      have b7 : (8:ℚ)/7 ≤ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ∧ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ≤ (4:ℚ)/3 := by
        norm_num 
      have b13 : (14:ℚ)/13 ≤ (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ∧ (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ≤ (7:ℚ)/6 := by norm_num 
      have b29 : (30:ℚ)/29 ≤ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) ∧ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) ≤ (15:ℚ)/14 := by norm_num 
      have bound := G_bound hG (k:=2) hP hm hR h3 h43 h5503 h61 E h17 h23 b5 b7 b13 b29
        (by
          intro p hp hd
          have := unique 5 (by decide) (by decide) (by decide) p hp u hu hd du
          subst p
          exact mul_le_mul_of_nonneg_left
            (gle b5 b7 b13 b29 hu (by decide) (floor5' (hP u hu).1 du hu19 hu29)) (by norm_num))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp 13 hv hd dv
          subst p
          exact le_of_eq (by simp [hG]))
        (fun _ p hp hd => mul_le_mul_of_nonneg_left
          (gle b5 b7 b13 b29 hp (by decide) (floor13 (hP p hp).1 hd)) (by norm_num))
        (fun h => (h rfl).elim)
        hQ2 budget
      norm_num  at bound
  · exfalso
    have b5 : (6:ℚ)/5 ≤ (6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)) ∧ (6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)) ≤ (3:ℚ)/2 := by norm_num 
    have b13 : (14:ℚ)/13 ≤ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) ∧ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) ≤ (7:ℚ)/6 := by norm_num 
    have b29 : (30:ℚ)/29 ≤ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) ∧ ((((29 : ℕ) : ℚ)+1)/(((29 : ℕ) : ℚ)-1)) ≤ (15:ℚ)/14 := by norm_num 
    by_cases hv' : v = 41 ∨ v = 83
    · have b7 : (8:ℚ)/7 ≤ (8/7)*((((41 : ℕ) : ℚ)+1)/(((41 : ℕ) : ℚ)-1)) ∧ (8/7)*((((41 : ℕ) : ℚ)+1)/(((41 : ℕ) : ℚ)-1)) ≤ (4:ℚ)/3 := by norm_num 
      have v41 : 41 ≤ v := by omega
      have v83 : v ≤ 83 := by omega
      have d3 : 3 ∣ v+1 := by rcases hv' with rfl|rfl <;> decide
      have vmem : v ∈ (P \ {11,31,43,61,5503,R}).erase 5 := by
        refine Finset.mem_erase.mpr ⟨by omega,Finset.mem_sdiff.mpr ⟨hv,?_⟩⟩
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      have budget1 : ∑ q ∈ ((P \ {11,31,43,61,5503,R}).erase 5).erase v,
          (q+1).factorization 3 ≤ 1 :=
        remove_charge vmem (Nat.prime_three.factorization_pos_of_dvd (by omega) d3) budget
      have bound := G_bound hG (k:=1) hP hm hR h3 h43 h5503 h61 E h17 h23 b5 b7 b13 b29
        (fun p hp hd => mul_le_mul_of_nonneg_left
          (gle b5 b7 b13 b29 hp (by decide) (floor5 (hP p hp).1 hd)) (by norm_num))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp v hv hd dv
          subst p
          exact mul_le_mul_of_nonneg_left (gle b5 b7 b13 b29 hv (by decide) v41) (by norm_num))
        (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (by
          intro q hq hd leaf h5 h11 hqR
          refine Finset.mem_erase.mpr ⟨?_,hQ2 q hq hd leaf h5 h11 hqR⟩
          rintro rfl
          have := Finset.mem_singleton.mp (leaf 7 (by decide) (by decide) dv)
          omega)
        budget1
      norm_num  at bound
    · have b7 : (8:ℚ)/7 ≤ (8/7)*((((97 : ℕ) : ℚ)+1)/(((97 : ℕ) : ℚ)-1)) ∧ (8/7)*((((97 : ℕ) : ℚ)+1)/(((97 : ℕ) : ℚ)-1)) ≤ (4:ℚ)/3 := by norm_num 
      have v97 : 97 ≤ v := floor7 (hP v hv).1 dv hv13 (fun h => hv' (Or.inl h))
        (fun h => hv' (Or.inr h))
      have bound := G_bound hG (k:=2) hP hm hR h3 h43 h5503 h61 E h17 h23 b5 b7 b13 b29
        (fun p hp hd => mul_le_mul_of_nonneg_left
          (gle b5 b7 b13 b29 hp (by decide) (floor5 (hP p hp).1 hd)) (by norm_num))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp v hv hd dv
          subst p
          exact mul_le_mul_of_nonneg_left (gle b5 b7 b13 b29 hv (by decide) v97) (by norm_num))
        (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        hQ2 budget
      norm_num  at bound

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 20 (max A B),?_⟩
  intro n R u v hall sup n17 n23 _ hbudget
  obtain ⟨hn,hiff,he,h33,h117,h367,known,sat,hR,hmod,hr,hseed⟩ := hall
  obtain ⟨hu,hv,_,du,dv⟩ := sup
  by_cases hm0 : padicValNat 2 n < 20
  · omega
  have hm : 20 ≤ padicValNat 2 n := by omega
  have n0 : n≠0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr' hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr'
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hr')
    apply eq_one_of_pos_not_ge_two pos
    exact fun h => hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization n0).mpr h⟩)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by rw [he]; decide),n0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have heq : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [Finset.mem_erase,and_comm]
  rw [heq] at hp E
  have mem (p : ℕ) (hpp : p.Prime) (h2 : p≠2) (h3 : p≠3) :
      p ∈ (n.primeFactors.erase 2).erase 3 ↔ p ∣ n := by
    simp [Finset.mem_erase,h2,h3,Nat.mem_primeFactors,hpp,n0]
  have m43 := (mem 43 (by decide) (by decide) (by decide)).mpr (known 43 (by decide))
  have m61 := (mem 61 (by decide) (by decide) (by decide)).mpr (known 61 (by decide))
  have m5503 := (mem 5503 (by norm_num) (by decide) (by decide)).mpr (known 5503 (by decide))
  have no3 : 3 ∉ (n.primeFactors.erase 2).erase 3 := Finset.notMem_erase 3 _
  have hR' : 1000000 ≤ R := by omega
  have m17 : 17 ∉ (n.primeFactors.erase 2).erase 3 :=
    fun h => n17 ((mem 17 (by decide) (by decide) (by decide)).mp h)
  have m23 : 23 ∉ (n.primeFactors.erase 2).erase 3 :=
    fun h => n23 ((mem 23 (by decide) (by decide) (by decide)).mp h)
  obtain ⟨rfl,rfl⟩ := core hp hm hR' no3 m43 m5503 m61 E m17 m23 hu hv du dv hbudget
  have d19 := (mem 19 (by decide) (by decide) (by decide)).mp hu
  have d13 := (mem 13 (by decide) (by decide) (by decide)).mp hv
  have hall' := And.intro hn (And.intro hiff (And.intro he (And.intro h33 (And.intro h117
    (And.intro h367 (And.intro known (And.intro sat (And.intro hR (And.intro hmod
    (And.intro hr hseed))))))))))
  by_cases n37 : 37 ∣ n
  · have hh := hA n R hall' d13 d19 n17 n23 n37 hbudget
    omega
  · have hh := hB n R hall' d13 d19 n17 n23 n37 hbudget
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H3_R1
