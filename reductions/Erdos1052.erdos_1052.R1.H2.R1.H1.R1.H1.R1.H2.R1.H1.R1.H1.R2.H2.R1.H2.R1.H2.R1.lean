import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-! Multiplicative descent for the two residual balances. Choose a child of every nonterminal prime. The upward paths have disjoint child edges and give a telescoping charge at their terminal primes. Only the fixed odd numerator and powers of two are available to the terminal successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A bound on isolated terminal primes. It has no exponent or unitary-perfect-number hypothesis. -/
def H1 : Prop :=
  ∀ v c : ℕ, (v,c) ∈ ({(18,262683),(20,1062153)} : Finset (ℕ × ℕ)) →
    ∀ E : Finset ℕ, (∀ r ∈ E, r.Prime ∧ (if v=18 then 2207 else 383) < r) →
    (∃ j : ℕ, 3*(∏ r∈E,(r+1)) ∣ 2^j*c) →
    (∏ r∈E, (((r:ℚ)+1)/(r-1))) ≤ ((2:ℚ)^40/(2^40+1))*((c:ℚ)/2^v)

/-- The residual balance with a small terminal prime in its support. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000<p → p%3=2 →
    ∀ (K : Finset ℕ) (v c L : ℕ), (K,v,c,L)∈
      ({(({23,47}:Finset ℕ),18,262683,563), (({31,47}:Finset ℕ),20,1062153,107)}:Finset (Finset ℕ × ℕ × ℕ × ℕ)) →
    ∀ R : Finset ℕ, (∀r∈R, r.Prime ∧ L≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
      (∀q∈K, ∃! t : ℕ, t∈R ∧ q∣t+1) →
      (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r) →
      (∃ r∈R, r ≤ (if v=18 then 2207 else 383) ∧ (∀ q∈R, ¬ q∣r+1) ∧
        ∃ j : ℕ, 3*(r+1) ∣ 2^j*c) → p≤B

/-- A successor forest's Euler product is bounded by the product of its terminal charges.
    A leaf r has charge (r+1)/(r-1), the exact limiting upper bound for a single path
    whose successive vertices take the smallest permitted values. -/
theorem leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i+1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i+1 → r ∣ j+1 → i=j)
    (grow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i+1 → 2*r ≤ i+1) :
    ∏ r ∈ T, (((r:ℚ)+1)/r) ≤ ∏ r ∈ E, (((r:ℚ)+1)/(r-1)) := by
  classical
  let I := T \ E
  let u (r : ℕ) : ℚ := (r+1)/r
  let v (r : ℕ) : ℚ := (r+1)/(r-1)
  let w (r : ℕ) : ℚ := r/(r-1)
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact uniq _ (hf i hi).1 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      (hf i hi).2 (he ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (hf i hi).1
  have pos {r : ℕ} (hr : r ∈ T) : (1:ℚ) < r := by exact_mod_cast large r hr
  have wone {r : ℕ} (hr : r ∈ T) : 1 ≤ w r := by
    have h := pos hr
    exact (le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)).mpr (by linarith)
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) := by
    have h1 := pos (hf i hi).1
    have h2 := pos (mem_sdiff.mp hi).1
    have h3 : 2*(f i : ℚ) ≤ (i:ℚ)+1 := by
      exact_mod_cast grow _ (hf i hi).1 _ (mem_sdiff.mp hi).1 (hf i hi).2
    apply (div_le_div_iff₀ (by linarith : 0 < (i:ℚ)-1)
      (by linarith : 0 < (f i:ℚ)-1)).mpr
    nlinarith
  have paid : ∏ i ∈ I, v i ≤ ∏ r ∈ T, w r := calc
    _ ≤ ∏ i ∈ I, w (f i) := Finset.prod_le_prod (fun i hi => by
      have h := pos (mem_sdiff.mp hi).1; dsimp [v]; positivity) bound
    _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inc (fun r hr => (wone (inc hr)).trans' zero_le_one) (fun r hr _ => wone hr)
  have eq : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h := pos hr
    dsimp [u,v,w]
    field_simp
  have hu : 0 ≤ ∏ r ∈ T, u r := by
    apply Finset.prod_nonneg; intro r hr; dsimp [u]; positivity
  have total := mul_le_mul_of_nonneg_right paid hu
  rw [eq] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r := Finset.prod_sdiff sub
  rw [← split] at total
  have vi : 0 < ∏ r ∈ I, v r := by
    apply Finset.prod_pos
    intro r hr
    have h := pos (mem_sdiff.mp hr).1
    dsimp [v]; positivity
  exact (le_of_mul_le_mul_left total vi)

/-- Distinct simple support primes can supply a successor only once. -/
lemma unique_parent {R : Finset ℕ} {D k c : ℕ}
    (pr : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ c)
    (hc : 0 < c) (hD : 0 < D)
    (bal : D * (∏ r ∈ R, (r+1)) = 2^k*c*(∏ r ∈ R,r)) :
    ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R, r ∣ i+1 → r ∣ j+1 → i=j := by
  classical
  intro r hr i hi j hj di dj
  by_contra ne
  obtain ⟨rp,r2,rc⟩ := pr r hr
  have nn : ∀ q∈R, q≠0 := fun q hq => (pr q hq).1.ne_zero
  have ledger := congrArg (fun m : ℕ => m.factorization r) bal
  change (D*(∏q∈R,(q+1))).factorization r = (2^k*c*(∏q∈R,q)).factorization r at ledger
  rw [Nat.factorization_mul hD.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nn),
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_prod_apply nn, Nat.factorization_eq_zero_of_not_dvd rc,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply] at ledger
  have sums : (∑ q∈R, q.factorization r) = 1 := by
    calc _ = ∑ q∈R, (if q=r then 1 else 0) := Finset.sum_congr rfl (fun q hq => by
           rw [(pr q hq).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp [hr]
  simp [show 2≠r by omega,sums] at ledger
  have vi := rp.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
  have vj := rp.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
  change 0 < (i+1).factorization r at vi
  change 0 < (j+1).factorization r at vj
  have sub : ({i,j}:Finset ℕ) ⊆ R := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization r) sub (by simp)
  rw [Finset.sum_pair ne] at h
  omega

/-- The terminal successors, together with the seed's factor three, spend only the fixed numerator and powers of two. -/
lemma terminal_budget (R E : Finset ℕ) (sub : E ⊆ R) (p v c : ℕ)
    (seed : 3 ∣ 2^p+1)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (terminal : ∀ x ∈ E, ∀ r ∈ R, ¬ r ∣ x+1)
    (bal : (2^p+1)*(∏ x∈R,(x+1)) = 2^(p-v)*c*(∏r∈R,r)) :
    (3*(∏ x∈E,(x+1))) ∣ 2^(p-v)*c := by
  have div : 3*(∏ x∈E,(x+1)) ∣ (2^p+1)*(∏ x∈R,(x+1)) :=
    Nat.mul_dvd_mul seed (Finset.prod_dvd_prod_of_subset E R (fun x => x+1) sub)
  rw [bal] at div
  have co : (3*(∏ x∈E,(x+1))).Coprime (∏ r∈R,r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have rp := (pr r hr).1
    have rt := (pr r hr).2
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three rp).mpr (by omega)
    · apply Nat.Coprime.prod_left
      intro x hx
      exact (rp.coprime_iff_not_dvd.mpr (terminal x hx r hr)).symm
  exact co.dvd_of_dvd_mul_right div

lemma seed_three (p : ℕ) (hp : Odd p) : 3 ∣ 2^p+1 := by
  simpa using (hp.nat_add_dvd_pow_add_pow 2 1)

lemma successor_growth {r i : ℕ} (hr : r.Prime) (hi : i.Prime)
    (r3 : 3 < r) (i3 : 3 < i) (div : r ∣ i+1) : 2*r ≤ i+1 := by
  obtain ⟨t,ht⟩ := div
  have ro := hr.odd_of_ne_two (by omega)
  have io := hi.odd_of_ne_two (by omega)
  have two : 2 ≤ t := by
    by_contra! small
    obtain ⟨a,ha⟩ := ro
    obtain ⟨b,hb⟩ := io
    rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t <;> simp at ht; omega
  simpa [ht,Nat.mul_comm] using Nat.mul_le_mul_right r two

lemma ratio_lower (R : Finset ℕ) (p v c : ℕ) (pv : v ≤ p) (big : 40 < p)
    (hc : 0 < c) (pos : ∀ r∈R, 0 < r)
    (bal : (2^p+1)*(∏ r∈R,(r+1)) = 2^(p-v)*c*(∏r∈R,r)) :
    ((2:ℚ)^40 / (2^40+1)) * ((c:ℚ) / 2^v) < ∏ r∈R, (((r:ℚ)+1)/r) := by
  have strict : (2:ℚ)^40 < 2^p := pow_lt_pow_right₀ (by norm_num) big
  have frac : (2:ℚ)^40 / (2^40+1) < 2^p/(2^p+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have power : (2:ℚ)^(p-v)*2^v=2^p := by rw [← pow_add,Nat.sub_add_cancel pv]
  have mass : ((2:ℚ)^p+1)*(∏r∈R,((r:ℚ)+1)) =
      (2:ℚ)^(p-v)*c*(∏r∈R,(r:ℚ)) := by
    have h := congrArg (fun t : ℕ => (t:ℚ)) bal
    push_cast at h
    exact h
  have live : 0 < ∏ r∈R,(r:ℚ) := Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  calc _ < ((2:ℚ)^p/(2^p+1))*((c:ℚ)/2^v) :=
           mul_lt_mul_of_pos_right frac (by positivity)
       _ = ((2:ℚ)^(p-v)*c)/(2^p+1) := by rw [← power]; field_simp
       _ = (∏r∈R,((r:ℚ)+1))/(∏r∈R,(r:ℚ)) := by
           apply (div_eq_div_iff (by positivity) live.ne').mpr
           linarith only [mass]
       _ = _ := (Finset.prod_div_distrib ..).symm



theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  rintro caps ⟨B, focus⟩
  refine ⟨B,?_⟩
  intro p pp big pm K v c L row R pr donors bal
  apply focus p pp big pm K v c L row R pr donors bal
  have rows : (K,v,c,L) = (({23,47}:Finset ℕ),18,262683,563) ∨
      (K,v,c,L) = (({31,47}:Finset ℕ),20,1062153,107) := by simpa using row
  have cfg : (v,c)∈({(18,262683),(20,1062153)}:Finset (ℕ×ℕ)) := by
    rcases rows with h|h <;> simp only [Prod.mk.injEq] at h <;> simp [h]
  have vals : 47 < L ∧ v ≤ p ∧ 0 < c := by
    rcases rows with h|h <;> simp only [Prod.mk.injEq] at h <;> omega
  have support (r : ℕ) (hr : r∈R) : r.Prime ∧ 3<r := ⟨(pr r hr).1,by have := (pr r hr).2.1; omega⟩
  have regular (r : ℕ) (hr : r∈R) : r.Prime ∧ 2<r ∧ ¬r∣c := by
    have h := (pr r hr).2.1
    have rp := (pr r hr).1
    have small (q : ℕ) (hq : 0<q) (hl : q≤47) : r.Coprime q := by
      apply rp.coprime_iff_not_dvd.mpr
      intro d
      have := Nat.le_of_dvd hq d
      omega
    refine ⟨rp,by omega,rp.coprime_iff_not_dvd.mp ?_⟩
    rcases rows with e|e <;> simp only [Prod.mk.injEq] at e
    · rw [show c=3^5*23*47 by omega]
      exact (((small 3 (by decide) (by decide)).pow_right 5).mul_right (small 23 (by decide) (by decide))).mul_right (small 47 (by decide) (by decide))
    · rw [show c=3^6*31*47 by omega]
      exact (((small 3 (by decide) (by decide)).pow_right 6).mul_right (small 31 (by decide) (by decide))).mul_right (small 47 (by decide) (by decide))
  let E := R.filter (fun x => ∀ r∈R, ¬r∣x+1)
  have sub : E⊆R := Finset.filter_subset .. 
  have terminal (x : ℕ) (hx : x∈E) : ∀ r∈R, ¬r∣x+1 := (Finset.mem_filter.mp hx).2
  have fund := terminal_budget R E sub p v c (seed_three p (pp.odd_of_ne_two (by omega))) support terminal bal
  have small : ∃ r∈E, r ≤ (if v=18 then 2207 else 383) := by
    by_contra! empty
    have ceiling := caps v c cfg E (fun r hr => ⟨(pr r (sub hr)).1,empty r hr⟩) ⟨p-v,fund⟩
    have child (i : ℕ) (hi : i∈R \ E) : ∃ r∈R, r∣i+1 := by
      obtain ⟨hi,hne⟩ := Finset.mem_sdiff.mp hi
      by_contra! no
      exact hne (Finset.mem_filter.mpr ⟨hi,no⟩)
    have transport := leaf_product R E sub (fun r hr => by have := (support r hr).2; omega) child
      (unique_parent regular vals.2.2 (by positivity) bal)
      (fun r hr i hi d => successor_growth (pr r hr).1 (pr i hi).1 (support r hr).2 (support i hi).2 d)
    have price := ratio_lower R p v c vals.2.1 (by omega) vals.2.2 (fun r hr => (pr r hr).1.pos) bal
    exact price.not_ge (transport.trans ceiling)
  obtain ⟨r,hr,cut⟩ := small
  refine ⟨r,sub hr,cut,terminal r hr,p-v,?_⟩
  exact (Nat.mul_dvd_mul_left 3 (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hr)).trans fund

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
