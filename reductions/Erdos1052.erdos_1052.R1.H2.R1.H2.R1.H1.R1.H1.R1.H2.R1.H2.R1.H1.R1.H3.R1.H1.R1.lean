import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! In the ten-prime window, the repeated odd primes have a weighted reciprocal
sum bounded away from zero. Together with the product budget this bounds their
number by 1977; a singleton is impossible. The proof uses the supplier forest
of @computerfreak97 (note 201774), and the finite window, quotient pairing and
Fermat sieve in PR #52513. At large indices a positive part of the reciprocal
sum has to lie outside the divisors of the entire dyadic shift.

The remaining tasks bound the Fermat index, and the odd cofactor at each fixed
index. The latter bounds need not be uniform in the index. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

lemma linear_product_bound (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ S, 0 ≤ f p) :
    1 + ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 + f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp0 := hf p (Finset.mem_insert_self ..)
    have hS (q : ℕ) (hq : q ∈ S) := hf q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ S, f q := Finset.sum_nonneg hS
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 + f p) * (1 + ∑ q ∈ S, f q) := by nlinarith [mul_nonneg hp0 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hS) (by linarith)

lemma reciprocal_budget {S : Finset ℕ}
    (adm : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card)) ≤ 2101/2097) :
    ((S.card : ℚ) + 3) * (∑ p ∈ S, 1/(p : ℚ)) ≤ 4/2097 := by
  let c : ℚ := S.card + 3
  have hc : 0 < c := by dsimp [c]; positivity
  have per (p : ℕ) (hp : p ∈ S) :
      1 + c * (1 / (p : ℚ)) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) := by
    have ha : c ≤ (p : ℚ) := by dsimp [c]; exact_mod_cast adm p hp
    have hden : 0 < (p : ℚ) - 2 - S.card := by dsimp [c] at ha; linarith
    rw [mul_one_div]
    calc
      _ ≤ 1 + c / ((p : ℚ) - 2 - S.card) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left hc.le hden (by have := Nat.cast_nonneg (α := ℚ) S.card; linarith)
      _ = _ := by field_simp; dsimp [c]; ring
  have h := (linear_product_bound S (fun p => c * (1 / (p : ℚ))) (fun p _ => by positivity)).trans
    ((Finset.prod_le_prod (fun p _ => by positivity) per).trans budget)
  rw [← Finset.mul_sum] at h
  change c * _ ≤ _
  linarith

lemma mass_and_card {S : Finset ℕ}
    (adm : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card)) ≤ 2101/2097)
    (mass : (131 : ℚ)/100000000 * (25/34) < ∑ p ∈ S, 1/(p : ℚ)) :
    S.card ≤ 1977 := by
  have h := reciprocal_budget adm budget
  by_contra! hi
  have hi' : (1981 : ℚ) ≤ (S.card : ℚ) + 3 := by
    exact_mod_cast (show 1981 ≤ S.card + 3 by omega)
  have pos : (0 : ℚ) < 131/100000000 * (25/34) := by norm_num
  linarith only [h, mul_lt_mul_of_pos_left mass (by positivity : (0 : ℚ) < S.card + 3),
    mul_le_mul_of_nonneg_right hi' pos.le]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)

lemma unweighted_small {S : Finset ℕ}
    (hs : (∑ p ∈ S, (if p%3=2 then (52/75 : ℚ) else 34/25)/p) ≤ 131/100000000) :
    (∑ p ∈ S, 1/(p : ℚ)) ≤ 19/10000000 := by
  have per (p : ℕ) (_ : p ∈ S) :
      (52/75 : ℚ)*(1/p) ≤ (if p%3=2 then (52/75 : ℚ) else 34/25)/p := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
  have h := (Finset.sum_le_sum per).trans hs
  rw [←Finset.mul_sum] at h
  linarith

lemma many_euler {A S : Finset ℕ} (ac : A.card ≤ 20) (hg : ∀ p ∈ A, 7933 ≤ p)
    (large : ∀ p ∈ S, 1015424 ≤ p) (disj : Disjoint A S)
    (mass : (∑ p ∈ S, 1/(p : ℚ)) ≤ 19/10000000) :
    (∏ p ∈ insert 2 (insert 223 (A ∪ S)), (p : ℚ)/(p-1)) ≤ 51/25 := by
  let g (p : ℕ) : ℚ := 1 / ((p : ℚ)-1)
  have ha : (∑ p ∈ A, g p) ≤ 20/7932 := by
    calc
      _ ≤ ∑ _p ∈ A, (1 : ℚ)/7932 := by
        apply Finset.sum_le_sum
        intro p hp
        have h : (7933 : ℚ) ≤ p := by exact_mod_cast hg p hp
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = (A.card : ℚ)*(1/7932) := by simp
      _ ≤ _ := by have h : (A.card : ℚ) ≤ 20 := by exact_mod_cast ac
                  linarith
  have per (p : ℕ) (hp : p ∈ S) : g p ≤ 2*(1/(p : ℚ)) := by
    have h : (1015424 : ℚ) ≤ p := by exact_mod_cast large p hp
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have hs := Finset.sum_le_sum per
  rw [←Finset.mul_sum] at hs
  have hu : (∑ p ∈ A ∪ S, g p) ≤ 20/7932+2*(19/10000000) := by
    rw [Finset.sum_union disj]
    linarith
  have lb (p : ℕ) (hp : p ∈ A ∪ S) : 7933 ≤ p := by
    rcases Finset.mem_union.mp hp with h|h
    · exact hg p h
    · exact (by decide : 7933 ≤ 1015424).trans (large p h)
  have hpos (p : ℕ) (hp : p ∈ A ∪ S) : 0 < (p : ℚ)-1 := by
    have : (7933 : ℚ) ≤ p := by exact_mod_cast lb p hp
    linarith
  have prod := prod_one_add_le_inv_one_sub (A ∪ S) g
    (fun p hp => one_div_nonneg.mpr (hpos p hp).le) (by linarith)
  have upper : (∏ p ∈ A ∪ S, (p : ℚ)/(p-1)) ≤ 1/(1-(20/7932+2*(19/10000000))) := by
    calc
      _ = ∏ p ∈ A ∪ S, (1 + g p) := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp [g]
        field_simp [(hpos p hp).ne']
        ring
      _ ≤ _ := prod.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have no223 : 223 ∉ A ∪ S := fun h => (by have := lb 223 h; omega)
  have no2 : 2 ∉ insert 223 (A ∪ S) := by
    intro h
    have := lb 2 ((Finset.mem_insert.mp h).resolve_left (by decide))
    omega
  rw [Finset.prod_insert no2, Finset.prod_insert no223]
  norm_num at upper ⊢
  linarith

lemma repeated_product {n : ℕ} {S : Finset ℕ} (large : ∀ p ∈ S, 1015424 ≤ p)
    (rep : ∀ p ∈ S, 2 ≤ n.factorization p) (mass : (∑ p ∈ S, 1/(p : ℚ)) ≤ 19/10000000) :
    (∏ p ∈ S, (1 + 1/(p : ℚ)^n.factorization p)) ≤ 1/(1-19/10000000000000) := by
  let g (p : ℕ) : ℚ := 1/(p : ℚ)^n.factorization p
  have per (p : ℕ) (hp : p∈S) : g p ≤ (1/1015424)*(1/(p : ℚ)) := by
    have h : (1015424 : ℚ) ≤ p := by exact_mod_cast large p hp
    calc
      _ ≤ 1/(p : ℚ)^2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (rep p hp))
      _ = (1/(p : ℚ))*(1/p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h) (by positivity)
  have hs := Finset.sum_le_sum per
  rw [←Finset.mul_sum] at hs
  have upper : (∑ p ∈ S, g p) ≤ 19/10000000000000 := by linarith
  exact (prod_one_add_le_inv_one_sub S g (fun p _ => by dsimp [g]; positivity) (by linarith)).trans
    (one_div_le_one_div_of_le (by norm_num) (sub_le_sub_left upper 1))

lemma harmonic_set (T : Finset ℕ) : (∑ j ∈ T, 1/((j : ℚ)+1)) ≤
    ∑ i ∈ Finset.range T.card, 1/((i : ℚ)+1) := by
  refine Finset.induction_on_max T (by simp) ?_
  intro a S top ih
  have an : a ∉ S := fun h => lt_irrefl _ (top a h)
  have sub : S ⊆ Finset.range a := fun i hi => Finset.mem_range.mpr (top i hi)
  have cnt : S.card ≤ a := by simpa using Finset.card_le_card sub
  rw [Finset.sum_insert an, Finset.card_insert_of_notMem an, Finset.sum_range_succ]
  rw [add_comm]
  exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right cnt 1))

lemma harmonic_dyadic (k : ℕ) :
    (∑ i ∈ Finset.range (2^k), 1/((i : ℚ)+1)) ≤ (k : ℚ)+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let m : ℕ := 2^k
    have pos : (0 : ℚ) < m := by dsimp [m]; positivity
    have tail : (∑ i ∈ Finset.range m, 1/(((m+i : ℕ) : ℚ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, 1/(m : ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le pos
          push_cast
          have := Nat.cast_nonneg (α := ℚ) i
          linarith
        _ = 1 := by simp [pos.ne']
    rw [show 2^(k+1)=m+m by dsimp [m]; rw [pow_succ, Nat.mul_two], Finset.sum_range_add]
    push_cast
    push_cast at tail
    dsimp only [m] at tail ⊢
    linarith

lemma progression_mass {T : Finset ℕ} {d : ℕ} (d0 : 0<d) (cap : T.card ≤ 1977)
    (shape : ∀ p ∈ T, 1<p ∧ d∣p-1) : (∑ p ∈ T, 1/(p : ℚ)) ≤ 12/(d : ℚ) := by
  let j (p : ℕ) := (p-1)/d - 1
  have rep (p : ℕ) (hp : p∈T) : d*(j p+1)+1=p := by
    have h := shape p hp
    have e := Nat.mul_div_cancel' h.2
    have pos : 0 < (p-1)/d := Nat.div_pos (Nat.le_of_dvd (by omega) h.2) d0
    dsimp only [j]
    rw [Nat.sub_add_cancel (by omega),e]
    omega
  have inj : Set.InjOn j T := by
    intro p hp q hq e
    simpa [rep p hp,rep q hq] using congrArg (fun u => d*(u+1)+1) e
  let V := T.image j
  have vc : V.card ≤ 2^11 := (Finset.card_image_le.trans cap).trans (by decide)
  have H : (∑ u ∈ V, 1/((u : ℚ)+1)) ≤ 12 := by
    have h := (harmonic_set V).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono vc) (fun i _ _ => by positivity))
    exact h.trans (by simpa only [Nat.cast_ofNat, show (11 : ℚ)+1=12 by norm_num] using harmonic_dyadic 11)
  have dpos : (0 : ℚ)<d := by exact_mod_cast d0
  calc
    _ ≤ ∑ p ∈ T, (1/((j p : ℚ)+1))/(d : ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      have h : (d : ℚ)*((j p : ℚ)+1)+1=p := by exact_mod_cast rep p hp
      rw [div_div, mul_comm ((j p : ℚ)+1)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (∑ u ∈ V, 1/((u : ℚ)+1))/(d : ℚ) := by rw [Finset.sum_image inj,Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right H dpos.le

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052

lemma smooth_leaf_mass (T W : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y ≠ 2)
    (wp : ∀ r ∈ W, r.Prime) (two : 2 ∈ W)
    (euler : (∏ r ∈ W, (r : ℚ) / (r - 1)) ≤ 51/25)
    (res : ∀ p ∈ T, p % 3 = 1) (odd : ∀ p ∈ T, p % 2 = 1)
    (hit : ∀ p ∈ T, y ∣ p+1) (allowed : ∀ p ∈ T, ∀ r : ℕ, r.Prime → r ∣ p+1 → r ∈ W) :
    (∑ p ∈ T, 2 / ((p : ℚ) + 1)) ≤ (if y%3=2 then (52/75 : ℚ) else 34/25) / y := by
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cop := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cop.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    simpa only [eq p hp, eq q hq, Nat.add_right_cancel_iff] using congrArg ((2*y)*·) e
  let U := T.image u
  let V := U.image (2*·)
  have smooth {v : ℕ} (hv : v∈U) : v≠0 ∧ ∀ r : ℕ, r.Prime → r∣v → r∈W := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_, fun r pr d => allowed p hp r pr (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro t ht hv
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp ht
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,eq'⟩ := Finset.mem_image.mp hw
    have h : p+1=2*(q+1) := by rw [←eq p hp,←eq q hq,ep,←e,←eq']; ring
    have := res p hp
    have := res q hq
    omega
  have cover (v : ℕ) (hv : v ∈ U ∪ V) : v≠0 ∧ ∀ r : ℕ, r.Prime → r∣v → r∈W := by
    rcases Finset.mem_union.mp hv with h|h
    · exact smooth h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    refine ⟨Nat.mul_ne_zero (by decide) (smooth hw).1,?_⟩
    intro r pr d
    rcases pr.dvd_mul.mp d with d|d
    · simpa only [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d] using two
    · exact (smooth hw).2 r pr d
  have total : (∑ w ∈ U ∪ V, 1/(w : ℚ)) = (3/2) * ∑ w ∈ U, 1/(w : ℚ) := by
    have vinj : Set.InjOn (fun w : ℕ => 2*w) U := by
      intro a ha b hb e
      change 2*a=2*b at e
      omega
    have vs : (∑ w ∈ V, 1/(w : ℚ)) = (1/2)*∑ w ∈ U, 1/(w : ℚ) := by
      rw [Finset.sum_image vinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      push_cast
      ring
    rw [Finset.sum_union disj,vs]
    ring
  have hU : (∑ w ∈ U, 1/(w : ℚ)) ≤ (if y%3=2 then (52/75 : ℚ) else 34/25) := by
    split
    next hy =>
      have noOne : 1 ∉ U ∪ V := by
        intro h
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
          have f := eq p hp
          rw [e,mul_one] at f
          have := res p hp
          omega
        · obtain ⟨w,_,h⟩ := Finset.mem_image.mp h
          omega
      have extra (v : ℕ) (hv : v ∈ insert 1 (U ∪ V)) :
          v≠0 ∧ ∀ r : ℕ, r.Prime → r∣v → r∈W := by
        rcases Finset.mem_insert.mp hv with rfl|h
        · exact ⟨one_ne_zero, fun r pr d => (pr.not_dvd_one d).elim⟩
        · exact cover v h
      have h := (smooth_recip W wp _ extra).trans euler
      rw [Finset.sum_insert noOne, total] at h
      norm_num only [Nat.cast_one,div_one] at h
      linarith
    next =>
      have h := (smooth_recip W wp _ cover).trans euler
      rw [total] at h
      linarith
  calc
    _ = (∑ v ∈ U, 1/(v : ℚ)) / y := by
      rw [Finset.sum_image inj, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      have h : 2*(y : ℚ)*(u p : ℚ)=(p : ℚ)+1 := by exact_mod_cast eq p hp
      rw [←h]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hU (Nat.cast_nonneg y)

lemma forest_mass (P F S W : Finset ℕ) {B : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2) (sp : ∀ r ∈ S, r.Prime ∧ r≠2)
    (wp : ∀ r ∈ W, r.Prime) (two : 2 ∈ W)
    (euler : (∏ r ∈ W, (r : ℚ) / (r - 1)) ≤ 51/25)
    (cover : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S ∨ r∈P∪F)
    (unique : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P∪F, r∣p+1 → r∣q+1 → p=q)
    (res : ∀ p ∈ P, p%3=1)
    (large : ∀ p ∈ P, (∀ r ∈ P, ¬r∣p+1) → (∀ r ∈ S, ¬r∣p+1) → B<p)
    (allowed : ∀ p ∈ P, (∀ r ∈ P, ¬r∣p+1) → ∀ r : ℕ, r.Prime → r∣p+1 → r∈W)
    {b : ℚ} (budget : 2*(F.card : ℚ)/(B+1) + 4/((B : ℚ)+1) +
      (∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r) ≤ b) (small : b<1) :
    (∏ p ∈ P, (1+1/(p : ℚ))) * (1-b) ≤ 1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃ r ∈ A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inj {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀ p ∈ T, child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq e
    have h := spec (hc p hp)
    exact unique p (hT hp) q (hT hq) _ (hA h.1) h.2 (e ▸ (spec (hc q hq)).2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (child S)
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have dc (p : ℕ) (hp : p∈D) : child S p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have missP {p : ℕ} (hp : p∈L) : ∀ r ∈ P, ¬r∣p+1 :=
    fun r hr dv => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sL hp,r,hr,dv⟩)
  have missS {p : ℕ} (hp : p∈U) : ∀ r ∈ S, ¬r∣p+1 :=
    fun r hr dv => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sU hp,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) := large p (sL (sU hp)) (missP (sU hp)) (missS hp)
  let ch (p : ℕ) : ℚ := 2 / ((p : ℚ)+1)
  have dcBound : (∑ p ∈ D, ch p) ≤ ∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=pick S) (t:=S) (fun p hp => (spec (dc p hp)).1)]
    apply Finset.sum_le_sum
    intro r hr
    let T := D.filter (fun p => pick S p = r)
    have st : T ⊆ D := Finset.filter_subset _ _
    have sub := st.trans (sD.trans sL)
    apply smooth_leaf_mass T W (sp r hr).1 (sp r hr).2 wp two euler (fun p hp => res p (sub hp))
      (fun p hp => (pr p (sub hp)).1.eq_two_or_odd.resolve_left (pr p (sub hp)).2)
    · exact fun p hp => (Finset.mem_filter.mp hp).2 ▸ (spec (dc p (st hp))).2
    · exact fun p hp => allowed p (sub hp) (missP (sD (st hp)))
  have kcBound : (∑ p ∈ K, ch p) ≤ 2*(F.card : ℚ)/(B+1) := by
    have card := Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
      (inj Finset.subset_union_right (sK.trans (sU.trans sL)) kc)
    calc
      _ ≤ ∑ _p ∈ K, (2 : ℚ)/(B+1) := by
        apply Finset.sum_le_sum
        intro p hp
        have h : (B : ℚ) < p := by exact_mod_cast high (sK hp)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (K.card : ℚ) * (2/(B+1)) := by simp
      _ ≤ (F.card : ℚ) * (2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = _ := by ring
  have hcBound := dyadicTail (d:=1) H (fun p hp => high (sH hp)) (by
    intro p hp
    refine ⟨(p+1).primeFactorsList.length,?_⟩
    rw [mul_one]
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero _)
    intro r rp dv
    by_contra r2
    rcases cover p (sL (sU (sH hp))) r rp r2 dv with hs|h
    · exact missS (sH hp) r hs dv
    rcases Finset.mem_union.mp h with h|h
    · exact missP (sU (sH hp)) r h dv
    · exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sH hp,r,h,dv⟩))
  have tot : ∑ p ∈ L, ch p ≤ b := by
    have hk : (∑ p ∈ H, ch p) + (∑ p ∈ K, ch p) = ∑ p ∈ U, ch p := Finset.sum_sdiff sK
    have hd : (∑ p ∈ U, ch p) + (∑ p ∈ D, ch p) = ∑ p ∈ L, ch p := Finset.sum_sdiff sD
    change (∑ p ∈ H, ch p) ≤ _ at hcBound
    linarith only [hk,hd,hcBound,kcBound,dcBound,budget]
  have tree := forestLeafBound P I sI (pick P) (fun p hp => (pr p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inj Finset.subset_union_left sI ic)
    (fun p hp =>
      let h := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ h.1).1 (pr _ h.1).2
        (pr p (sI hp)).1 (pr p (sI hp)).2 h.2) tot small
  have weights : (∏ p ∈ P, (1+1/(p : ℚ))) = ∏ p ∈ P, ((p : ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p : ℚ)≠0 := by exact_mod_cast (pr p hp).1.ne_zero
    field_simp
  rwa [weights]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic

set_option maxHeartbeats 1000000 in
lemma forced_mass {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (known : ∀ p ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), p∣n)
    (ha : 48 ≤ n.factorization 2)
    (gap : ∀ q : ℕ, q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 →
      q∈([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ))
    (floor : ∀ r ∈ S, 1015424 ≤ r) :
    (131 : ℚ)/100000000 < ∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r := by
  classical
  by_contra! small
  have mass := unweighted_small small
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let opts : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,
    8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]
  let slots : List ℕ := [223,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (fun p => p∈n.primeFactors ∧ p∉S)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p∉S ∧ p∉F)
  let A := ([7933,19423]++opts).toFinset.filter (fun p => p∈n.primeFactors ∧ p∉S)
  let W := insert 2 (insert 223 (A∪S))
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have rrep (r : ℕ) (hr : r∈S) := (hS r).mp hr
  have rmem (r : ℕ) (hr : r∈S) : r∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(rrep r hr).1,(dvd_pow_self r (by decide : 2≠0)).trans (rrep r hr).2.2,n0⟩
  have rexp (r : ℕ) (hr : r∈S) : 2≤n.factorization r :=
    ((rrep r hr).1.pow_dvd_iff_le_factorization n0).mp (rrep r hr).2.2
  have cdata (p : ℕ) (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have mem : p∈core := List.mem_toFinset.mp hp
    have profile (q : ℕ) (hq : q∈core) : q.Prime ∧ 2<q ∧ q≤19423 := by
      simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(profile p mem).1,known p mem,n0⟩,(profile p mem).2⟩
  have opt : ∀ p ∈ opts, 19423<p ∧ p≤1000000000 := by decide
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ p∉S ∧ 19423<p := by
    obtain ⟨hm,hm',hs⟩ := Finset.mem_filter.mp hp
    exact ⟨hm',hs,(opt p (List.mem_toFinset.mp hm)).1⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ p∉F := Finset.mem_filter.mp hp
  have ord {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p∉S := by
    rcases Finset.mem_union.mp hp with h|h
    · exact ⟨(pdata h).1,(pdata h).2.1,(pdata h).2.2.1⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨pm,lo,hi⟩ := cdata p h
      exact ⟨pm,by omega,fun hs => by have := floor p hs; omega⟩
    obtain ⟨pm,hs,lo⟩ := xdata h
    exact ⟨pm,by omega,hs⟩
  have nSq {p : ℕ} (pr : p.Prime) (p2 : p≠2) (hs : p∉S) : ¬p^2∣n :=
    fun sq => hs ((hS p).mpr ⟨pr,p2,sq⟩)
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 := by
    obtain ⟨pm,p2,hs⟩ := ord hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := pr.factorization_pos_of_dvd n0 dv
    have hi := mt (pr.pow_dvd_iff_le_factorization n0).mpr (nSq pr p2 hs)
    omega
  have pmem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cmem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xmem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (ns : p∉S) : p∈P∪F := by
    by_cases hf : p∈F
    · exact Finset.mem_union_right _ hf
    exact pmem (Finset.mem_filter.mpr ⟨hp,p2,ns,hf⟩)
  have cop {r : ℕ} (pr : r.Prime) (r2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d).symm)).symm
  have succDiv {p r : ℕ} (hp : p∈P∪F) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r∈n.primeFactors := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp (ord hp).1
    exact Nat.mem_primeFactors.mpr ⟨pr,component_divisor hn pp pd (cop pr r2) (by simpa [expo hp] using dv),n0⟩
  have uniq {p q r : ℕ} (hp : p∈P∪F) (hq : q∈P∪F) (pr : r.Prime) (r2 : r≠2) (rs : r∉S)
      (dp : r∣p+1) (dq : r∣q+1) : p=q :=
    pairOddCollision hn (ord hp).1 (ord hq).1 (by simp [expo hp]) (by simp [expo hq])
      (cop pr r2) (nSq pr r2 rs) dp dq
  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (dv : r∣p+1) : r∈slots := by
    by_contra h
    obtain ⟨q,hq,dq⟩ := spent r (List.mem_toFinset.mp hr) h
    have qm : q∈C := List.mem_toFinset.mpr hq
    obtain ⟨rm,r2,rs⟩ := ord (cmem hr)
    have same := uniq (pmem hp) (cmem qm) (Nat.mem_primeFactors.mp rm).1 r2 rs dv dq
    exact (pdata hp).2.2.2 (same ▸ Finset.mem_union_left _ qm)
  have leaves {p r : ℕ} (hp : p∈P) (leaf : ∀ q ∈ P, ¬q∣p+1)
      (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) (rs : r∉S) : r∈slots ∨ r∈X := by
    rcases Finset.mem_union.mp (cover (succDiv (pmem hp) pr r2 dv) r2 rs) with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inl (openSlot hp h dv)
    · exact Or.inr h
  have lower {p : ℕ} (hp : p∈P) : 49468 ≤ p := by
    obtain ⟨pm,p2,ps,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra! low
    exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (nSq pr p2 ps) low)))
  have res (p : ℕ) (hp : p∈P) : p%3=1 := by
    have lo := lower hp
    have pr := (Nat.mem_primeFactors.mp (pdata hp).1).1
    have nd : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
    have ns : ¬3∣p+1 := fun d => (show 3∉slots by decide) (openSlot hp (show 3∈C by decide) d)
    omega
  have leafLarge (p : ℕ) (hp : p∈P) (leaf : ∀ q ∈ P, ¬q∣p+1)
      (miss : ∀ r ∈ S, ¬r∣p+1) : 1000000000<p := by
    by_contra! ub
    have lo := lower hp
    have inL := noRepeaterWindow p (Nat.mem_primeFactors.mp (pdata hp).1).1 (by omega) ub (res p hp) (by
      intro r pr r2 dv
      rcases leaves hp leaf pr r2 dv (fun hr => miss r hr dv) with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)) (by
      intro r pr r2 sq
      have dv := (dvd_pow_self r (by decide : 2≠0)).trans sq
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp (pdata hp).1
      exact nSq pr r2 (fun hr => miss r hr dv)
        (component_divisor hn pp pd ((cop pr r2).pow_left 2) (by simpa [expo (pmem hp)] using sq)))
    have px : p∈X := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,(pdata hp).1,(pdata hp).2.2.1⟩
    exact (pdata hp).2.2.2 (Finset.mem_union_right _ px)
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀ q ∈ P, ¬q∣p+1)
      (r : ℕ) (pr : r.Prime) (dv : r∣p+1) : r∈W := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases r223 : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl r223))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    by_cases rs : r∈S
    · exact Finset.mem_union_right _ rs
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr ?_,succDiv (pmem hp) pr r2 dv,rs⟩
    rcases leaves hp leaf pr r2 dv rs with h|h
    · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at h
      exact List.mem_append_left _ (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h.resolve_left r223)
    · exact List.mem_append_right _ (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  have ac : A.card ≤ 20 := (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((List.toFinset_card_le _).trans (by decide : ([7933,19423]++opts).length ≤ 20))
  have ag (r : ℕ) (hr : r∈A) : 7933≤r :=
    (show ∀ t ∈ ([7933,19423]++opts), 7933≤t by decide) r (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
  have eu := many_euler ac ag floor (Finset.disjoint_left.mpr (fun _ ha hs => (Finset.mem_filter.mp ha).2.2 hs)) mass
  have wp (r : ℕ) (hr : r∈W) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    rcases Finset.mem_union.mp h with h|h
    · exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).2.1).1
    · exact (rrep r h).1
  have fc : F.card ≤ 28 := (Finset.card_union_le C X).trans (by
    have xcard := (Finset.card_le_card (Finset.filter_subset (fun p => p∈n.primeFactors ∧ p∉S) opts.toFinset)).trans opts.toFinset_card_le
    change C.card + X.card ≤ 28
    rw [show C.card=10 by decide]
    change X.card ≤ opts.length at xcard
    rw [show opts.length=18 by decide] at xcard
    omega)
  have hbudget : 2*(F.card : ℚ)/((1000000000 : ℚ)+1) + 4/((1000000000 : ℚ)+1)
      + (∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r) ≤ 137/100000000 := by
    have : (F.card : ℚ) ≤ 28 := by exact_mod_cast fc
    linarith only [small,this]
  have tail := forest_mass P F S W
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(pdata hp).2.1⟩)
    (fun r hr => ⟨(rrep r hr).1,(rrep r hr).2.1⟩) wp (Finset.mem_insert_self ..) eu
    (fun p hp r pr r2 dv => or_iff_not_imp_left.mpr (cover (succDiv (pmem hp) pr r2 dv) r2))
    (fun p hp q hq r hr => uniq (pmem hp) (pmem hq) (Nat.mem_primeFactors.mp (ord hr).1).1 (ord hr).2.1 (ord hr).2.2)
    res leafLarge allowed hbudget (by norm_num)
  let f (p : ℕ) : ℚ := 1+1/(p : ℚ)^n.factorization p
  let R (Z : Finset ℕ) : ℚ := ∏ p ∈ Z, (1+1/(p : ℚ))
  have all : n.primeFactors = insert 2 (S∪(P∪F)) := by
    ext p
    constructor
    · intro hp
      by_cases h2 : p=2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      apply Finset.mem_insert_of_mem
      by_cases hs : p∈S
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (cover hp h2 hs)
    · rintro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),n0⟩
      rcases Finset.mem_union.mp h with h|h
      · exact rmem p h
      · exact (ord h).1
  have nt : 2∉S∪(P∪F) := fun h => (Finset.mem_union.mp h).elim (fun hs => (rrep 2 hs).2.1 rfl) (fun ho => (ord ho).2.1 rfl)
  have dS : Disjoint S (P∪F) := Finset.disjoint_left.mpr (fun _ hs hp => (ord hp).2.2 hs)
  have dP : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2)
  have dC : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata _ hc).2.2) (xdata hx).2.2)
  have red (Z : Finset ℕ) (sub : Z⊆P∪F) : (∏ p ∈ Z, f p) = R Z :=
    Finset.prod_congr rfl (fun p hp => by simp [f,expo (sub hp)])
  have bal := unitComponentBalance hn
  change (∏ p ∈ n.primeFactors, f p)=2 at bal
  rw [all,Finset.prod_insert nt,Finset.prod_union dS,Finset.prod_union dP,Finset.prod_union dC,
    red P (fun _ h => pmem h),red C (fun _ h => cmem h),red X (fun _ h => xmem h),
    show R C=68719476736/34360432957 from coreRatioValue] at bal
  let J : ℚ := ∏ p ∈ S, f p
  have exactRatio : R X * (f 2 * J * R P) = 34360432957/34359738368 := by
    dsimp only [J]
    linear_combination (34360432957/68719476736 : ℚ)*bal
  have oneR (Z : Finset ℕ) : 1≤R Z := by simpa [R] using weightsBySubset (Finset.empty_subset Z)
  have onef (p : ℕ) : 1≤f p := le_add_of_nonneg_right (by positivity)
  have oneJ : 1 ≤ J := Finset.one_le_prod (fun p _ => onef p)
  have hi : R X ≤ 34360432957/34359738368 := by
    rw [←exactRatio]
    exact le_mul_of_one_le_right (zero_le_one.trans (oneR X))
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (onef 2) oneJ) (oneR P))
  have dyad : f 2 ≤ 1+1/(2 : ℚ)^48 :=
    add_le_add_right (one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) ha)) _
  have jb := repeated_product floor rexp mass
  change J ≤ _ at jb
  have rp : R P ≤ 1/(1-137/100000000) := (le_div_iff₀ (by norm_num)).mpr tail
  have lo : (10000188451708 : ℚ)/10000000000000 ≤ R X := by
    by_contra! below
    have h := mul_le_mul (mul_le_mul dyad jb (zero_le_one.trans oneJ) (by norm_num)) rp
      (zero_le_one.trans (oneR P)) (by norm_num)
    have bad := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos below h (zero_le_one.trans (oneR X)) (by norm_num)
    rw [exactRatio] at bad
    norm_num at bad
  apply noRepeaterGap X (Finset.filter_subset _ _) hi lo
  · intro p r hp hr pr low dv
    have r2 := (opt r hr).1
    have rs : r∉S := fun h => (Nat.not_le_of_gt low) (floor r h)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,succDiv (xmem hp) pr (by omega) dv,rs⟩
  · intro p q r hp hq ne pr r2 low dp dq
    exact ne (uniq (xmem hp) (xmem hq) pr r2 (fun h => (Nat.not_le_of_gt low) (floor r h)) dp dq)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic

lemma mass_lower {S : Finset ℕ} (pos : ∀ r ∈ S, 0<r)
    (weight : (∀ r ∈ S, 1015424 ≤ r) →
      (131 : ℚ)/100000000 < ∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r) :
    (131 : ℚ)/100000000*(25/34) < ∑ r ∈ S, 1/(r : ℚ) := by
  by_cases floor : ∀ r ∈ S, 1015424 ≤ r
  · have per (r : ℕ) (_ : r∈S) :
        (if r%3=2 then (52/75 : ℚ) else 34/25)/r ≤ (34/25)*(1/(r : ℚ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (coefficientLe r) (Nat.cast_nonneg r)
    have h := (weight floor).trans_le (Finset.sum_le_sum per)
    rw [←Finset.mul_sum] at h
    linarith
  · push Not at floor
    obtain ⟨r,hr,small⟩ := floor
    have h := Finset.single_le_sum (f:=fun p : ℕ => 1/(p : ℚ)) (fun p _ => by positivity) hr
    have rp : (0 : ℚ)<r := by exact_mod_cast pos r hr
    have rl : (r : ℚ) ≤ 1015424 := by exact_mod_cast small.le
    exact (by norm_num : (131 : ℚ)/100000000*(25/34)<1/1015424).trans_le
      ((one_div_le_one_div_of_le rp rl).trans h)

lemma not_singleton {n k t z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (weight : (∀ r ∈ S, 1015424 ≤ r) →
      (131 : ℚ)/100000000 < ∑ r ∈ S, (if r%3=2 then (52/75 : ℚ) else 34/25)/r)
    (low : 7≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (mem : z∈S) (res : z%3=2) (dv : z∣Nat.fermatNumber k) : 2≤S.card := by
  by_contra! tiny
  have same (p : ℕ) (hp : p∈S) : p=z := Finset.card_le_one.mp (by omega : S.card≤1) p hp z mem
  by_cases small : z<1040000
  · have indices := smallFermatIndex ((hS z).mp mem).1 dv low small
    have := twoIndicesRequireThree hn n2 n5 s3 s5 hS odd eq indices
    omega
  · have large (p : ℕ) (hp : p∈S) : 1015424 ≤ p := by rw [same p hp]; omega
    have single : S={z} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨same p,fun e => e ▸ mem⟩
    have h := weight large
    rw [single,Finset.sum_singleton,if_pos res] at h
    have floor : (1040000 : ℚ) ≤ z := by exact_mod_cast Nat.le_of_not_gt small
    have cap : (52/75 : ℚ)/z ≤ (52/75)/1040000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) floor
    linarith

lemma seed_mass {a k t : ℕ} {S : Finset ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ r≠2) (cap : S.card ≤ 1977) (low : 7≤k) (eq : a=2^k*t) :
    (∑ r ∈ S.filter (fun p => p∣2^a+1), 1/(r : ℚ)) ≤ 12/(2 : ℚ)^(k+2) := by
  let T := S.filter (fun p => p∣2^a+1)
  have card : T.card ≤ 1977 := (Finset.card_le_card (Finset.filter_subset _ _)).trans cap
  have form (p : ℕ) (hp : p∈T) : 1<p ∧ 2^(k+2)∣p-1 := by
    obtain ⟨hm,dv⟩ := Finset.mem_filter.mp hp
    exact ⟨(pr p hm).1.one_lt,rootCongruence (pr p hm).1 (pr p hm).2 (by omega) (eq ▸ dv)⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using progression_mass (T:=T) (by positivity) card form

lemma outside_mass {S : Finset ℕ} {a k : ℕ} (cap : S.card ≤ 1977)
    (mass : (131 : ℚ)/100000000*(25/34) < ∑ r ∈ S, 1/(r : ℚ))
    (root : (∑ r ∈ S.filter (fun p => p∣2^a+1), 1/(r : ℚ)) ≤ 12/(2 : ℚ)^(k+2))
    (high : 22≤k) :
    (1 : ℚ)/5000000 < (∑ r ∈ S.filter (fun p => ¬p∣2^a+1), 1/(r : ℚ)) ∧
    ∃ r ∈ S, r<10000000000 ∧ ¬r∣2^a+1 := by
  have pow : (2 : ℚ)^24 ≤ 2^(k+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have tail := root.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) pow)
  have split := Finset.sum_filter_add_sum_filter_not S (fun p => p∣2^a+1) (fun p => 1/(p : ℚ))
  have off : (1 : ℚ)/5000000 < (∑ r ∈ S.filter (fun p => ¬p∣2^a+1), 1/(r : ℚ)) := by
    linarith only [mass,tail,split]
  refine ⟨off,?_⟩
  by_contra! miss
  let U := S.filter (fun p => ¬p∣2^a+1)
  have uc : (U.card : ℚ) ≤ 1977 := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans cap
  have cost : (∑ r ∈ U, 1/(r : ℚ)) ≤ 1977/10000000000 := by
    calc
      _ ≤ ∑ _r ∈ U, (1 : ℚ)/10000000000 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hm,nd⟩ := Finset.mem_filter.mp hr
        have lo : 10000000000 ≤ r := by
          by_contra! tiny
          exact nd (miss r hm tiny)
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lo)
      _ = (U.card : ℚ)*(1/10000000000) := by simp
      _ ≤ _ := by linarith
  change (1 : ℚ)/5000000 < ∑ r ∈ U, 1/(r : ℚ) at off
  linarith

lemma odd_cofactor_rules {n k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n8 : ¬13313∣n) (n10 : ¬12289∣n) (odd : Odd t)
    (eq : padicValNat 2 n=2^k*t) : (k=8 → ¬13∣t) ∧ (k=10 → ¬3∣t) := by
  obtain ⟨j,hj⟩ := odd
  constructor
  · rintro rfl
    have e : padicValNat 2 n=256*t := by simpa only [show (2 : ℕ)^8=256 by decide] using eq
    have res : padicValNat 2 n % (2*256) = 256 := by rw [e,hj]; omega
    have h := exclude_odd_cofactor (r:=13) hn n2 (by decide : 0<256) res
      (by decide : Nat.Coprime 13313 2) (divisor_from_residue (by reduce_mod_char)) n8
    simpa [e] using h
  · rintro rfl
    have e : padicValNat 2 n=1024*t := by simpa only [show (2 : ℕ)^10=1024 by decide] using eq
    have res : padicValNat 2 n % (2*1024) = 1024 := by rw [e,hj]; omega
    have h := exclude_odd_cofactor (r:=3) hn n2 (by decide : 0<1024) res
      (by decide : Nat.Coprime 12289 2) (divisor_from_residue (by reduce_mod_char)) n10
    simpa [e] using h

def H1 : Prop := ∃ K : ℕ, ∀ (n k t z : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let C : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ p ∈ C, p∣n) → (∀ p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C) →
    (∀ p ∈ S, 25000≤p) → (∏ p ∈ S, (1+5/(p : ℚ))) ≤ 5001/5000 →
    (∏ p ∈ S, ((p : ℚ)+1)/(p-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ N : Finset ℕ, S⊆N → (∀ p ∈ N, p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏ p ∈ N, ((p : ℚ)+1)/(p-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ p ∈ N, p∣2^a+1 ∧ p%3=2) ∧ ∀ p ∈ N, p%3=2 → Even (n.factorization p)) →
    3≤S.card → S.card≤1977 → (131 : ℚ)/100000000*(25/34) < (∑ p ∈ S, 1/(p : ℚ)) →
    Odd t → a=2^k*t → z∈S → z%3=2 → z∣Nat.fermatNumber k → 2^(k+2)∣z-1 →
    (∑ p ∈ S.filter (fun r => r∣2^a+1), 1/(p : ℚ)) ≤ 12/(2 : ℚ)^(k+2) →
    22≤k → (1 : ℚ)/5000000 < (∑ p ∈ S.filter (fun r => ¬r∣2^a+1), 1/(p : ℚ)) →
    (∃ r ∈ S, r<10000000000 ∧ ¬r∣2^a+1) → k≤K

def H2 : Prop := ∀ k : ℕ, ∃ T : ℕ, ∀ (n t z : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let C : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ p ∈ C, p∣n) → (∀ p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C) →
    (∀ p ∈ S, 25000≤p) → (∏ p ∈ S, (1+5/(p : ℚ))) ≤ 5001/5000 →
    (∏ p ∈ S, ((p : ℚ)+1)/(p-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ N : Finset ℕ, S⊆N → (∀ p ∈ N, p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏ p ∈ N, ((p : ℚ)+1)/(p-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ p ∈ N, p∣2^a+1 ∧ p%3=2) ∧ ∀ p ∈ N, p%3=2 → Even (n.factorization p)) →
    3≤S.card → S.card≤1977 → (131 : ℚ)/100000000*(25/34) < (∑ p ∈ S, 1/(p : ℚ)) →
    Odd t → a=2^k*t → z∈S → z%3=2 → z∣Nat.fermatNumber k → 2^(k+2)∣z-1 →
    (∑ p ∈ S.filter (fun r => r∣2^a+1), 1/(p : ℚ)) ≤ 12/(2 : ℚ)^(k+2) →
    7≤k → (k=7 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬d∣t) →
    (k=8 → ¬13∣t) → (k=10 → ¬3∣t) → t≤T

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  rintro ⟨K,index⟩ byIndex
  choose T height using byIndex
  let M := max 21 K
  let U := (Finset.range (M+1)).sup T
  refine ⟨2^M*U,?_⟩
  intro n hn hns S hS adm budget h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap h128 hF h7res card
  obtain ⟨k,t,z,low,odd,eq,zm,zr,zf,zd⟩ := hF
  let C : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  have core (p : ℕ) (hp : p∈C) : p∣n := by
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have gap (q : ℕ) (pr : q.Prime) (q2 : q≠2) (qn : q∣n) (sq : ¬q^2∣n) (ub : q<49468) : q∈C := by
    simpa only [C,List.mem_cons,List.not_mem_nil,or_false] using (hgap q pr qn sq ub).resolve_left q2
  have ep : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have ht : 48≤n.factorization 2 := by rwa [ep]
  have n2 : 2∣n := Nat.dvd_of_factorization_pos ((by decide : 0<48).trans_le ht).ne'
  have simple {p : ℕ} (pr : p.Prime) (p2 : p≠2) (small : p<25000) : ¬p^2∣n :=
    fun sq => (Nat.not_le_of_gt small) (hge p ((hS p).mpr ⟨pr,p2,sq⟩))
  have weight := forced_mass hn hS core ht gap
  have mass := mass_lower (fun r hr => ((hS r).mp hr).1.pos) weight
  have cap := mass_and_card (fun p hp => (adm p hp).2) budget mass
  have two := not_singleton hn n2 h5 (simple Nat.prime_three (by decide) (by decide))
    (simple (by norm_num) (by decide) (by decide)) hS weight low odd (ep.trans eq) zm zr zf
  have three : 3≤S.card := by clear * - two card; omega
  have root := seed_mass (fun r hr => ⟨((hS r).mp hr).1,((hS r).mp hr).2.1⟩) cap low eq
  have idx : k≤M := by
    by_cases high : 22≤k
    · have off := outside_mass cap mass root high
      exact (index n k t z S hn hns hS core gap hge hthin budget hres three cap mass odd eq zm zr zf zd
        root high off.1 off.2).trans (le_max_right _ _)
    · exact (by clear * - high; omega : k≤21).trans (le_max_left _ _)
  have rule7 (idx7 : k=7) (d : ℕ) (hd : d∈([7,9,15,19] : List ℕ)) : ¬d∣t := by
    have e : padicValNat 2 n=128*t := by simpa only [idx7,show (2 : ℕ)^7=128 by decide] using eq
    have rem : padicValNat 2 n % 256=128 := by
      obtain ⟨j,hj⟩ := odd
      rw [e,hj]
      clear * - j
      omega
    simpa [e] using h7res rem d hd
  have rates := odd_cofactor_rules hn n2 (prime_gap hS hge hgap (by norm_num) (by decide) (by decide))
    (prime_gap hS hge hgap (by norm_num) (by decide) (by decide)) odd eq
  have ht' := height k n t z S hn hns hS core gap hge hthin budget hres three cap mass odd eq zm zr zf zd
    root low rule7 rates.1 rates.2
  have tcap : T k ≤ U := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le idx))
  rw [eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) idx) (ht'.trans tcap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
