import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-! Graham’s abundance bound forces separate small-prime suppliers in the 5503 branch. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2 (fermat_root_ge_two_pow_34 eq_one_of_pos_not_ge_two)

-- When 17 divides n, every residual factor of three is accounted for.
def H1 : Prop := ∃ A : ℕ, ∀ n R u v : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) → (u ∈ ((n.primeFactors.erase 2).erase 3) ∧ v ∈ ((n.primeFactors.erase 2).erase 3) ∧ u ≠ v ∧ 5 ∣ u+1 ∧ 7 ∣ v+1) →
    17 ∣ n → (u=19 ∨ u=79 ∨ v=13) →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 17, (q+1).factorization 3) = 0 →
    padicValNat 2 n ≤ A

-- Without 17, the presence of 23 leaves at most one factor of three.
def H2 : Prop := ∃ A : ℕ, ∀ n R u v : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) → (u ∈ ((n.primeFactors.erase 2).erase 3) ∧ v ∈ ((n.primeFactors.erase 2).erase 3) ∧ u ≠ v ∧ 5 ∣ u+1 ∧ 7 ∣ v+1) →
    ¬17 ∣ n → 23 ∣ n → (u ∈ ({19,29,59,79,89} : Finset ℕ) ∨ v ∈ ({13,41,83} : Finset ℕ)) →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 23, (q+1).factorization 3) ≤ 1 →
    padicValNat 2 n ≤ A

-- When both 17 and 23 are absent, two factors of three remain available.
def H3 : Prop := ∃ A : ℕ, ∀ n R u v : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) → (u ∈ ((n.primeFactors.erase 2).erase 3) ∧ v ∈ ((n.primeFactors.erase 2).erase 3) ∧ u ≠ v ∧ 5 ∣ u+1 ∧ 7 ∣ v+1) →
    ¬17 ∣ n → ¬23 ∣ n → (u ∈ ({19,29,59,79,89} : Finset ℕ) ∨ v ∈ ({13,41,83} : Finset ℕ)) →
    (∑ q ∈ ((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5, (q+1).factorization 3) ≤ 2 →
    padicValNat 2 n ≤ A


lemma remove_charge {Q : Finset ℕ} {p k b : ℕ} (hp : p ∈ Q)
    (h : k ≤ (p+1).factorization 3) (budget : ∑ q ∈ Q, (q+1).factorization 3 ≤ b+k) :
    ∑ q ∈ Q.erase p, (q+1).factorization 3 ≤ b := by
  have hsum := Finset.add_sum_erase Q (fun q => (q+1).factorization 3) hp
  omega

lemma exhausted {Q : Finset ℕ} {u v : ℕ} (h0 : ∑ q ∈ Q, (q+1).factorization 3 ≤ 0)
    (hl : u ∈ ({19,29,59,79,89} : Finset ℕ) ∨ v ∈ ({13,41,83} : Finset ℕ))
    (hu : ∀ p ∈ ({29,59,89} : Finset ℕ), u=p → p ∈ Q)
    (hv : ∀ p ∈ ({41,83} : Finset ℕ), v=p → p ∈ Q) :
    u = 19 ∨ u = 79 ∨ v = 13 := by
  have exclude {p : ℕ} (hp : p ∈ Q) (hd : 3 ∣ p+1) : False := by
    have hh := Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    omega
  rcases hl with h|h
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h
    · exact Or.inl h
    · exact (exclude (hu _ (by decide) h) (by decide)).elim
    · exact (exclude (hu _ (by decide) h) (by decide)).elim
    · exact Or.inr (Or.inl h)
    · exact (exclude (hu _ (by decide) h) (by decide)).elim
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr h)
    · exact (exclude (hv _ (by decide) h) (by decide)).elim
    · exact (exclude (hv _ (by decide) h) (by decide)).elim

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma restrictions {m R : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hm33 : 2^33 ∣ m) (hR : 1000000 ≤ R)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (budget : ∑ q ∈ P \ {11,31,43,61,5503,R}, (q+1).factorization 3 ≤ 3) :
    5 ∈ P ∧ 7 ∈ P ∧ ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ 5 ∣ u+1 ∧ 7 ∣ v+1 ∧ (u ∈ ({19,29,59,79,89} : Finset ℕ) ∨ v ∈ ({13,41,83} : Finset ℕ)) := by
  let B (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
  let W (has7 : Bool) (p : ℕ) : ℚ :=
    if p=3 then 1 else if p=5 then 4/3 else if p=7 then (if has7 then B 7 else 1)
    else if p=31 then 64/61 else if p=61 then 62/61
    else if p=11 then (12/11)*(44/43)*B 5503 else if p=43 then (44/43)*B 5503
    else B p

  have wb (s : Bool) {p : ℕ} (hp : p.Prime) :
      1 ≤ W s p ∧ W s p ≤ B p := by
    dsimp only [W]
    split_ifs <;> first | subst p; norm_num [B] | skip
    have h := one_add_le_B hp.two_le
    have h' : 0 ≤ 1/(p:ℚ) := by positivity
    exact ⟨by dsimp [B]; linarith,le_rfl⟩

  have ws (s : Bool) {p : ℕ} (hp : p.Prime) (h3 : p≠3) (h7 : p=7 → s=true) :
      1+1/(p:ℚ) ≤ W s p := by
    by_cases h : p=7
    · subst p
      norm_num [W,h7 rfl,B]
    · simp only [W,if_neg h3,if_neg h]
      split_ifs <;> first | subst p; norm_num [B] | exact one_add_le_B hp.two_le

  have five_floor {p : ℕ} (hp : p.Prime) (h : 5 ∣ p+1) : 19 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 19, x.val.Prime → ¬ 5 ∣ x.val+1 := by decide +kernel
    exact check ⟨p,hh⟩ hp h

  have transitions {m : ℕ} {P : Finset ℕ} (s : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
      (h3 : 3 ∉ P) (h7 : 7 ∈ P → s=true) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P)
      (h61 : 61 ∈ P)
      (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
      {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hchange : W s c ≠ B c) : (1+1/(c:ℚ))*W s p ≤ W s c := by
    have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
      intro q hq hdq
      simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
    obtain ⟨_,_,unique,_,_,_,_,sat⟩ := facts hP hK E
    by_cases small : c ∈ ({3,5,7,31,61,11,43} : Finset ℕ)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (h3 hc).elim
      · have bound := (wb s (hP p hp).1).2.trans (B_anti (by decide : 2 ≤ 19) (five_floor (hP p hp).1 hd))
        change (1+1/(5:ℚ))*W s p ≤ 4/3
        norm_num [B] at bound ⊢
        linarith
      · exact (hchange (by simp [W,h7 hc])).elim
      · rw [unique 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)]
        norm_num [W]
      · exact (sat 61 (by decide) (by decide) (by decide) (by decide) p hp hd).elim
      · rw [unique 11 (by decide) (by decide) (by decide) p hp 43 h43 hd (by decide)]
        norm_num [W,B]
      · rw [unique 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)]
        norm_num [W,B]
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at small
      obtain ⟨a,b,d,e,f,g,h⟩ := small
      exact (hchange (by simp [W,a,b,d,e,f,g,h])).elim

  let y : ℚ := 15/14
  let extra5 (has5 : Bool) : ℚ := if has5 then (4/3)/y else 1
  let extra23 : ℚ := (24/22)/y

  have singleton_product {L : Finset ℕ} (v : ℚ) (h : 1≤v) (k : ℕ) :
      (∏ q ∈ L, (if q=k then v else 1)) ≤ v := by
    classical
    by_cases hk : k ∈ L <;> simp [Finset.prod_ite_eq',hk,h]

  have pay {p : ℕ} (hp : p.Prime) (hd : 3 ∣ p+1) (hne : p≠2 ∧ p≠5 ∧ p≠11 ∧ p≠23) :
      B p ≤ y ^ (p+1).factorization 3 := by
    by_cases h17 : p=17
    · subst p
      have hh : 2 ≤ (18 : ℕ).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      exact (by norm_num [B,y] : B 17 ≤ y^2).trans (pow_le_pow_right₀ (by norm_num [y]) hh)
    · have h29 : 29 ≤ p := by
        by_contra! hh
        have check : ∀ x : Fin 29, x.val.Prime → 3 ∣ x.val+1 → x.val=2 ∨ x.val=5 ∨ x.val=11 ∨ x.val=17 ∨ x.val=23 := by decide +kernel
        have hh' : p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=23 := check ⟨p,hh⟩ hp hd
        omega
      have hh := Nat.prime_three.factorization_pos_of_dvd (show p+1≠0 by omega) hd
      exact (B_anti (by decide) h29).trans ((by norm_num [B,y] : B 29 ≤ y^1).trans
        (pow_le_pow_right₀ (by norm_num [y]) hh))

  let cost (Q : Finset ℕ) (q : ℕ) : ℕ := if q ∈ Q then (q+1).factorization 3 else 0

  have budget_product {P L : Finset ℕ} {R : ℕ} (β : ℕ → ℚ) (F : ℚ) (hsub : L ⊆ P)
      (hP : ∀ q ∈ P, q.Prime ∧ q≠2) (hd : ∀ q ∈ L, 3 ∣ q+1)
      (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ B p)
      (ae : 1 ≤ F) (h5 : 5 ∈ P → β 5 ≤ F*y) (hr : 1000000 ≤ R)
      (budget : ∑ q ∈ P \ {11,31,43,61,5503,R}, (q+1).factorization 3 ≤ 3) :
      ∏ q ∈ L, β q ≤
        β 11 * B 1000000 * F * extra23 * y^3 := by
    classical
    let Q := P \ {11,31,43,61,5503,R}
    have hcost : ∑ q ∈ L, cost Q q ≤ 3 := by
      calc
        ∑ q ∈ L, cost Q q = ∑ q ∈ L.filter (· ∈ Q), (q+1).factorization 3 := by
          simp [cost,Finset.sum_filter]
        _ ≤ ∑ q ∈ Q, (q+1).factorization 3 :=
          Finset.sum_le_sum_of_subset (fun q hq => (Finset.mem_filter.mp hq).2)
        _ ≤ 3 := budget
    have ye : 1 ≤ y := by norm_num [y]
    have be : 1 ≤ extra23 := by norm_num [extra23,y]
    have ce : 1 ≤ β 11 := (hweak 11 (by decide)).1
    have de : 1 ≤ B 1000000 := by norm_num [B]
    let a := fun q : ℕ => if q=11 then β 11 else 1
    let b := fun q : ℕ => if q=R then B 1000000 else 1
    let c := fun q : ℕ => if q=5 then F else 1
    let d := fun q : ℕ => if q=23 then extra23 else 1
    have pa (q : ℕ) : 1 ≤ a q := by dsimp [a]; split_ifs <;> first | assumption | rfl
    have pb (q : ℕ) : 1 ≤ b q := by dsimp [b]; split_ifs <;> first | assumption | rfl
    have pc (q : ℕ) : 1 ≤ c q := by dsimp [c]; split_ifs <;> first | assumption | rfl
    have pd (q : ℕ) : 1 ≤ d q := by dsimp [d]; split_ifs <;> first | assumption | rfl
    have base (q : ℕ) : 1 ≤ y ^ cost Q q := one_le_pow₀ ye
    have localBound (q : ℕ) (hq : q ∈ L) :
        β q ≤ a q * b q * c q * d q * y ^ cost Q q := by
      have hqp := hsub hq
      have hdq := hd q hq
      by_cases he : q=11
      · subst q
        simp only [a,ite_true,eq_self]
        exact le_mul_of_one_le_right (by linarith only [ce])
          (show 1 ≤ b 11 * c 11 * d 11 * y ^ cost Q 11 from
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (pb _) (pc _)) (pd _)) (base _)) |>.trans_eq (by ring)
      by_cases hR : q=R
      · subst q
        have hn := (hweak R (hP R hqp).1).2.trans (B_anti (by decide) hr)
        rw [show a R=1 by simp [a,he],one_mul,show b R=B 1000000 by simp [b]]
        exact hn.trans ((le_mul_of_one_le_right (by linarith only [de])
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (pc R) (pd R)) (base R))).trans_eq (by dsimp only [B]; ring))
      have hQ : q ∈ Q := by
        refine Finset.mem_sdiff.mpr ⟨hqp,?_⟩
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨he,by omega,by omega,by omega,by omega,hR⟩
      have hf : cost Q q = (q+1).factorization 3 := if_pos hQ
      simp only [a,b,he,hR,ite_false,one_mul,hf]
      by_cases hq5 : q=5
      · subst q
        simp only [c,d,ite_true,eq_self,show (5:ℕ)≠23 by decide,ite_false,mul_one]
        have hy : y ≤ y^(5+1 : ℕ).factorization 3 := by
          simpa using pow_le_pow_right₀ ye (Nat.prime_three.factorization_pos_of_dvd (by decide : 5+1≠0) hdq)
        exact (h5 hqp).trans (mul_le_mul_of_nonneg_left hy (by linarith only [ae]))
      by_cases hq23 : q=23
      · subst q
        simp only [c,d,ite_true,eq_self,show (23:ℕ)≠5 by decide,ite_false,one_mul]
        have first : B 23 = extra23 * y := by norm_num [B,extra23,y]
        have hy : y ≤ y^(23+1 : ℕ).factorization 3 := by
          simpa using pow_le_pow_right₀ ye (Nat.prime_three.factorization_pos_of_dvd (by decide : 23+1≠0) hdq)
        exact (hweak 23 (hP _ hqp).1).2.trans (first.le.trans (mul_le_mul_of_nonneg_left hy (by linarith only [be])))
      simp only [c,d,hq5,hq23,ite_false,one_mul]
      exact (hweak q (hP q hqp).1).2.trans (pay (hP q hqp).1 hdq ⟨(hP q hqp).2,hq5,he,hq23⟩)
    have hprod := Finset.prod_le_prod (fun q hq => ((hweak q (hP q (hsub hq)).1).1.trans' (by norm_num))) localBound
    simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at hprod
    apply hprod.trans
    gcongr
    · exact singleton_product _ ce _
    · exact singleton_product _ de _
    · exact singleton_product _ ae _
    · exact singleton_product _ be _

  have global_bound {m R : ℕ} {P : Finset ℕ} (β : ℕ → ℚ) (F : ℚ)
      (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
      (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
      (hb : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ B p)
      (step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
        (∀ q : ℕ, q.Prime → q≠2 → q ∉ ({3} : Finset ℕ) → q ∣ p+1 → c ≤ q) →
        β c ≠ B c → (1+1/(c:ℚ))*β p ≤ β c)
      (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ B p)
      (hF : 1 ≤ F) (h5 : 5 ∈ P → β 5 ≤ F*y)
      (budget : ∑ q ∈ P \ {11,31,43,61,5503,R}, (q+1).factorization 3 ≤ 3) :
      2 ≤ (1+1/(2:ℚ)^20)*(244/243)*
        ((β 3*β 7*β 31*β 127)*(2048/2047))*
        (β 11 * B 1000000 * F * extra23 * y^3) := by
    classical
    have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
      intro q hq hdq
      simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
    obtain ⟨L,hL,leaf,hmain⟩ := master_gen hP hK (by decide) E β hb step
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
    have boundZ := budget_product (P:=P) (L:=Z) β F (fun _ hq => hL (Finset.mem_filter.mp hq).1)
      hP (fun _ hq => not_not.mp (Finset.mem_filter.mp hq).2) hweak hF h5 hR budget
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

  have force_pair {m R : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
      (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
      (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
      (budget : ∑ q ∈ P \ {11,31,43,61,5503,R}, (q+1).factorization 3 ≤ 3) :
      5 ∈ P ∧ 7 ∈ P := by
    classical
    let s := decide (7 ∈ P)
    let t := decide (5 ∈ P)
    have hs : 7 ∈ P → s=true := fun h => decide_eq_true h
    have ht : 5 ∈ P → t=true := fun h => decide_eq_true h
    have F1 : 1 ≤ extra5 t := by cases t <;> norm_num [extra5,y]
    have bound := global_bound (W s) (extra5 t) hP hm hR E
      (fun p hp => ⟨ws s (hP p hp).1 (fun h => h3 (h ▸ hp)) (fun h => hs (h ▸ hp)),(wb s (hP p hp).1).2⟩)
      (fun _ hp _ hc hd _ => transitions s hP h3 hs h43 h5503 h61 E hp hc hd)
      (fun _ hp => wb s hp) F1 (fun h => by norm_num [W,extra5,ht h,y]) budget
    by_contra h
    have bad : s=false ∨ t=false := by
      by_cases h7 : 7 ∈ P
      · exact Or.inr (decide_eq_false (fun h5 => h ⟨h5,h7⟩))
      · exact Or.inl (decide_eq_false h7)
    have nr (a b : Bool) (bad : a=false ∨ b=false) :
        (1+1/(2:ℚ)^20)*(244/243)*
        ((W a 3*W a 7*W a 31*W a 127)*(2048/2047))*
        (W a 11 * B 1000000 * extra5 b * extra23 * y^3) < 2 := by
      cases a <;> cases b <;> norm_num [W,B,extra5,extra23,y] at *
    exact (not_lt_of_ge bound) (nr s t bad)

  let V (p : ℕ) : ℚ :=
    if p=5 then (6/5)*B 97 else if p=7 then (8/7)*B 97 else W true p

  have vb {p : ℕ} : V p ≤ W true p := by
    dsimp only [V]
    split_ifs <;> first | subst p; norm_num [W,B] | rfl

  have vstrong {p : ℕ} (hp : p.Prime) (h3 : p≠3) : 1+1/(p:ℚ) ≤ V p := by
    dsimp only [V]
    split_ifs <;> first | subst p; norm_num [B] | exact ws true hp h3 (by simp)

  have small_donor {m R : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
      (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
      (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
      (budget : ∑ q ∈ P \ {11,31,43,61,5503,R}, (q+1).factorization 3 ≤ 3) :
      ∃ p ∈ P, p < 97 ∧ (5 ∣ p+1 ∨ 7 ∣ p+1) := by
    classical
    by_contra! notSmall
    have hfloor {p : ℕ} (hp : p ∈ P) (hd : 5 ∣ p+1 ∨ 7 ∣ p+1) : 97 ≤ p := by
      by_contra! hh
      obtain ⟨h5,h7⟩ := notSmall p hp hh
      tauto
    have weak (p : ℕ) (hp : p.Prime) : 1 ≤ V p ∧ V p ≤ B p := by
      refine ⟨?_,vb.trans (wb true hp).2⟩
      dsimp only [V]
      split_ifs <;> first | subst p; norm_num [B] | exact (wb true hp).1
    have bound := global_bound V (V 5 / y) hP hm hR E
      (fun p hp => ⟨vstrong (hP p hp).1 (fun h => h3 (h ▸ hp)),(weak p (hP p hp).1).2⟩)
      (by
        intro p hp c hc hd _ hchange
        by_cases h5 : c=5
        · subst c
          have w := (weak p (hP p hp).1).2.trans (B_anti (by decide) (hfloor hp (Or.inl hd)))
          change (1+1/(5:ℚ))*V p ≤ (6/5)*B 97
          norm_num [B] at w ⊢
          linarith only [w]
        by_cases h7 : c=7
        · subst c
          have w := (weak p (hP p hp).1).2.trans (B_anti (by decide) (hfloor hp (Or.inr hd)))
          change (1+1/(7:ℚ))*V p ≤ (8/7)*B 97
          norm_num [B] at w ⊢
          linarith only [w]
        have heq : V c=W true c := by simp [V,h5,h7]
        rw [heq] at hchange ⊢
        exact (mul_le_mul_of_nonneg_left vb (by positivity)).trans
          (transitions true hP h3 (by simp) h43 h5503 h61 E hp hc hd hchange))
      weak (by norm_num [V,B,y]) (fun _ => by norm_num [V,B,y]) budget
    norm_num [V,W,B,y,extra23] at bound
  obtain ⟨h5,h7⟩ := force_pair hP hm hR h3 h43 h5503 h61 E budget
  refine ⟨h5,h7,?_⟩
  have get {q : ℕ} (hq : q ∈ P) (h : q=5 ∨ q=7) : ∃ p ∈ P, q ∣ p+1 := by
    obtain ⟨hpr,h2⟩ := hP q hq
    have d : q ∣ (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
    rcases hpr.dvd_mul.mp d with hd|hd
    · rcases hpr.dvd_mul.mp hd with hd|hd
      · have hh := fermat_root_ge_two_pow_34 hm33 hpr h2 hd
        rcases h with rfl|rfl <;> norm_num at hh
      · rcases h with rfl|rfl <;> norm_num at hd
    · exact (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
  obtain ⟨u,hu,du⟩ := get h5 (Or.inl rfl)
  obtain ⟨v,hv,dv⟩ := get h7 (Or.inr rfl)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  obtain ⟨p,hp,h97,hs⟩ := small_donor hP hm hR h3 h43 h5503 h61 E budget
  have cert : ∀ k : Fin 97, k.val.Prime →
      (5 ∣ k.val+1 → k.val ∈ ({19,29,59,79,89} : Finset ℕ) ∧ ¬7 ∣ k.val+1) ∧
      (7 ∣ k.val+1 → k.val ∈ ({13,41,83} : Finset ℕ) ∧ ¬5 ∣ k.val+1) := by decide +kernel
  have cert' := cert ⟨p,h97⟩ (hP p hp).1
  rcases hs with hd|hd
  · have hu' := unique 5 (by decide) (by decide) (by decide) u hu p hp du hd
    subst u
    obtain ⟨hh,hn⟩ := cert'.1 hd
    exact ⟨p,hp,v,hv,fun eq => hn (eq ▸ dv),du,dv,Or.inl hh⟩
  · have hv' := unique 7 (by decide) (by decide) (by decide) v hv p hp dv hd
    subst v
    obtain ⟨hh,hn⟩ := cert'.2 hd
    exact ⟨u,hu,p,hp,fun eq => hn (eq ▸ du),du,dv,Or.inr hh⟩



theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H3 := by
  let support (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).erase 3

  let remaining (n R : ℕ) : Finset ℕ := support n \ {11,31,43,61,5503,R}

  let hypotheses (n R : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
    (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
    (∀ p ∈ support n, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
    R ∈ support n ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1

  let suppliers (n u v : ℕ) : Prop :=
    u ∈ support n ∧ v ∈ support n ∧ u ≠ v ∧ 5 ∣ u+1 ∧ 7 ∣ v+1
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 20 (max A (max B C)),?_⟩
  intro n hn hiff he h33 h117 h367 known sat hex
  obtain ⟨R,hR,hmod,hr,hseed,hbudget⟩ := hex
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
  have heq : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) = support n := by
    ext x
    simp [support,Finset.mem_erase,and_comm]
  rw [heq] at hp E
  have mem (p : ℕ) (hpp : p.Prime) (h2 : p≠2) (h3 : p≠3) : p ∈ support n ↔ p ∣ n := by
    simp [support,Finset.mem_erase,h2,h3,Nat.mem_primeFactors,hpp,n0]
  have m43 := (mem 43 (by decide) (by decide) (by decide)).mpr (known 43 (by decide))
  have m61 := (mem 61 (by decide) (by decide) (by decide)).mpr (known 61 (by decide))
  have m5503 := (mem 5503 (by norm_num) (by decide) (by decide)).mpr (known 5503 (by decide))
  have no3 : 3 ∉ support n := Finset.notMem_erase 3 _
  have hR' : 1000000 ≤ R := by omega
  obtain ⟨m5,m7,u,hu,v,hv,hnuv,du,dv,small⟩ := restrictions hp hm h33 hR' no3 m43 m5503 m61 E hbudget
  have sup : suppliers n u v := ⟨hu,hv,hnuv,du,dv⟩
  have hall : hypotheses n R := by
    refine ⟨hn,hiff,he,h33,h117,h367,?_,sat,hR,hmod,hr,hseed⟩
    intro p h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (mem 5 (by decide) (by decide) (by decide)).mp m5
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (mem 7 (by decide) (by decide) (by decide)).mp m7
    exact known p h
  have smallMem {p : ℕ} (h : p ∈ support n) (hsmall : p < 1000000)
      (hfixed : p ∉ ({11,31,43,61,5503} : Finset ℕ)) : p ∈ remaining n R := by
    apply Finset.mem_sdiff.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hfixed ⊢
    exact ⟨h,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have m5' := smallMem m5 (by decide) (by decide)
  have budget5 : ∑ q ∈ (remaining n R).erase 5, (q+1).factorization 3 ≤ 2 :=
    remove_charge m5' (Nat.prime_three.factorization_pos_of_dvd (by decide) (by decide)) hbudget
  by_cases n17 : 17 ∣ n
  · have m17 := (mem 17 (by decide) (by decide) (by decide)).mpr n17
    have m17' := Finset.mem_erase.mpr ⟨(by decide : 17≠5),smallMem m17 (by decide) (by decide)⟩
    have budget17 : ∑ q ∈ ((remaining n R).erase 5).erase 17, (q+1).factorization 3 ≤ 0 :=
      remove_charge m17' ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 3^2 ∣ 17+1)) budget5
    have narrowed := exhausted budget17 small
      (by
        intro p hh e
        subst p
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl|rfl|rfl <;> exact Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,smallMem hu (by decide) (by decide)⟩⟩)
      (by
        intro p hh e
        subst p
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl|rfl <;> exact Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,smallMem hv (by decide) (by decide)⟩⟩)
    have hh := hA n R u v hall sup n17 narrowed (Nat.eq_zero_of_le_zero budget17)
    omega
  by_cases n23 : 23 ∣ n
  · have m23 := (mem 23 (by decide) (by decide) (by decide)).mpr n23
    have m23' := Finset.mem_erase.mpr ⟨(by decide : 23≠5),smallMem m23 (by decide) (by decide)⟩
    have budget23 : ∑ q ∈ ((remaining n R).erase 5).erase 23, (q+1).factorization 3 ≤ 1 :=
      remove_charge m23' (Nat.prime_three.factorization_pos_of_dvd (by decide) (by decide)) budget5
    have hh := hB n R u v hall sup n17 n23 small budget23
    omega
  · have hh := hC n R u v hall sup n17 n23 small budget5
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1
