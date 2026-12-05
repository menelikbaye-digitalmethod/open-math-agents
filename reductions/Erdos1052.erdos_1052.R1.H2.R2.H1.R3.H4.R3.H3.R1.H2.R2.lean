import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1

/-!
Count simple primes in each nonzero residue class modulo 3 by bounding their Euler factors.
The square tail estimate is due to @ubuwaits in the merged Erdos1052.erdos_1052.R2.
The 3-adic supply interpretation uses #348410 by @sn31122, who split off the seed-only case in PR #80525.
-/

-- Credit: @TinyTigerPan
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1_H2_R2
open Finset

theorem odd_square_tail (T : Finset ℕ) (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ p ∈ T, k ≤ p ∧ Odd p) :
    (∏ p ∈ T, (1 + ((p : ℚ)^2)⁻¹)) ≤ 1 + (2 * (k : ℚ) - 3)⁻¹ := by
  let small := (fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810)))
  induction T using Finset.strongInduction generalizing k with
  | H T ih =>
    have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℚ) < 2 * k - 3 := by linarith
    by_cases hne : T.Nonempty
    · let p := T.min' hne
      have hp := Finset.min'_mem T hne
      have hkp := (h p hp).1
      have hp' : (3 : ℚ) ≤ p := by exact_mod_cast (hk.trans hkp)
      have hp0 : (0 : ℚ) < p := by linarith
      have hppos : (0 : ℚ) < 2 * p - 3 := by linarith
      have hnext : ∀ q ∈ T.erase p, p + 2 ≤ q ∧ Odd q := by
        intro q hq
        obtain ⟨hqp, hqT⟩ := Finset.mem_erase.mp hq
        have hpq : p ≤ q := Finset.min'_le T q hqT
        have ho := (h q hqT).2
        refine ⟨?_, ho⟩
        obtain ⟨i, hi⟩ := (h p hp).2
        obtain ⟨j, hj⟩ := ho
        omega
      have hrest := ih _ (Finset.erase_ssubset hp) (p + 2) (by omega) hnext
      have hstep : (1 + ((p : ℚ)^2)⁻¹) * (1 + (2 * ((p + 2 : ℕ) : ℚ) - 3)⁻¹) ≤
          1 + (2 * (p : ℚ) - 3)⁻¹ := by
        push_cast
        have hnextpos : (0 : ℚ) < 2 * ((p : ℚ) + 2) - 3 := by linarith
        rw [show 1 + (2 * (p : ℚ) - 3)⁻¹ =
            ((2 * (p : ℚ) - 3) + 1) / (2 * (p : ℚ) - 3) by
              rw [add_div, div_self hppos.ne', one_div], le_div_iff₀ hppos]
        field_simp [hnextpos, hp0]
        nlinarith
      have hanti : (2 * (p : ℚ) - 3)⁻¹ ≤ (2 * (k : ℚ) - 3)⁻¹ := by
        apply inv_anti₀ hkpos
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hkp) (by norm_num)) _
      rw [← Finset.mul_prod_erase T (fun p => 1 + ((p : ℚ)^2)⁻¹) hp]
      exact (mul_le_mul_of_nonneg_left hrest (by positivity)).trans (hstep.trans (by linarith))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne, le_of_lt hkpos]

-- Above 37, a prime avoids the product of all primes up to 37.
-- This necessary condition gives small, directly computable finite comparisons.
private theorem sieveCover {p : ℕ} (pr : p.Prime) :
    (p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810 := by
  by_cases hp : p≤37
  · exact Or.inl ⟨hp,pr⟩
  right
  have co (k : ℕ) (kp : 0<k) (ks : k≤37) : p.Coprime k :=
    pr.coprime_iff_not_dvd.mpr (fun hd => hp ((Nat.le_of_dvd kp hd).trans ks))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37)
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨co 2 (by decide) (by decide), co 3 (by decide) (by decide)⟩, co 5 (by decide) (by decide)⟩, co 7 (by decide) (by decide)⟩, co 11 (by decide) (by decide)⟩, co 13 (by decide) (by decide)⟩, co 17 (by decide) (by decide)⟩, co 19 (by decide) (by decide)⟩, co 23 (by decide) (by decide)⟩, co 29 (by decide) (by decide)⟩, co 31 (by decide) (by decide)⟩, co 37 (by decide) (by decide)⟩

private theorem gain_one {p : ℕ} (pos : 1 ≤ p) : 1 ≤ (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p := by
  have pos' : (1:ℚ) ≤ p := by exact_mod_cast pos
  dsimp only
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

private theorem gain_anti {x y : ℕ} (xl : 3 ≤ x) (xy : x≤y) : (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) y ≤ (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) x := by
  have X : (3:ℚ) ≤ x := by exact_mod_cast xl
  have Y : (x:ℚ) ≤ y := by exact_mod_cast xy
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have pos : 0 ≤ (x:ℚ)*y-x-y-1 := by
    nlinarith [mul_nonneg (show 0≤(x:ℚ)-3 by linarith) (show 0≤(y:ℚ)-1 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Y) pos]

private theorem extreme {S A : Finset ℕ} {f : ℕ → ℚ} {c : ℚ}
    (pos : ∀ p, 0≤f p) (one : 1≤c) (sz : S.card≤A.card)
    (lo : ∀p∈A, c≤f p) (hi : ∀p∈S, p∉A → f p ≤ c) :
    (∏p∈S, f p) ≤ ∏p∈A, f p := by
  have count : (S \ A).card ≤ (A \ S).card := by
    have h := card_sdiff_add_card_inter S A
    have k := card_sdiff_add_card_inter A S
    rw [inter_comm A S] at k
    omega
  have left : (∏p∈S \ A, f p) ≤ c^(S \ A).card := by
    simpa only [prod_const] using prod_le_prod (fun p _ => pos p) (fun p (hp : p ∈ S \ A) => hi p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have right : c^(A \ S).card ≤ ∏p∈A \ S, f p := by
    simpa only [prod_const] using prod_le_prod (fun _ _ => (show 0≤c by linarith)) (fun p (hp : p ∈ A \ S) => lo p (mem_sdiff.mp hp).1)
  rw [←prod_inter_mul_prod_sdiff S A f,←prod_inter_mul_prod_sdiff A S f,inter_comm A S]
  exact mul_le_mul_of_nonneg_left (left.trans ((pow_le_pow_right₀ one count).trans right)) (prod_nonneg fun p _ => pos p)

private theorem rank_class {S : Finset ℕ} {i k : ℕ} (hk : 5≤k)
    (support : ∀p∈S, 5≤p ∧ p.Prime ∧ p%3=i) (sz : S.card ≤ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) i k).card) :
    (∏p∈S, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) ≤ ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) i k, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p := by
  let gain := (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1))
  apply extreme (c:=gain k) (fun p => by positivity) (gain_one (by omega)) sz
  · intro p hp
    obtain ⟨mem,pl,_,_⟩ := mem_filter.mp hp
    exact gain_anti (by omega) (Nat.le_of_lt (mem_range.mp mem))
  · intro p hp hn
    have h := support p hp
    have kl : k≤p := by
      by_contra! lt
      exact hn (mem_filter.mpr ⟨mem_range.mpr lt,h.1,h.2.2,sieveCover h.2.1⟩)
    exact gain_anti (by omega) kl

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2500000 in
private theorem square_constant :
    (∏ p ∈ (range 251).filter (fun q => 5 ≤ q ∧ ((q ≤ 37 ∧ q.Prime) ∨ q.Coprime 7420738134810)), (1+((p:ℚ)^2)⁻¹)) *
      (1+ (2*251-3 : ℚ)⁻¹) ≤ 137/125 := by decide +kernel

theorem square_product {T : Finset ℕ} (h : ∀p∈T, 5≤p ∧ p.Prime) :
    (∏p∈T, (1+((p:ℚ)^2)⁻¹)) ≤ 137/125 := by
  let A := (range 251).filter (fun q : ℕ => 5≤q ∧ ((q ≤ 37 ∧ q.Prime) ∨ q.Coprime 7420738134810))
  let w := fun q : ℕ => 1+((q:ℚ)^2)⁻¹
  have pos (q : ℕ) : 0≤w q := by dsimp [w]; positivity
  have smallP : (∏ p∈T ∩ A, w p) ≤ ∏ p∈A, w p := prod_le_prod_of_subset_of_one_le inter_subset_right
    (fun p _ => pos p) (fun p _ _ => by
      dsimp [w]
      have nn : 0 ≤ ((p:ℚ)^2)⁻¹ := by positivity
      linarith)
  have tail := odd_square_tail (T \ A) 251 (by decide) (by
    intro p hp
    obtain ⟨pt,notA⟩:=mem_sdiff.mp hp
    obtain ⟨pl,pr⟩:=h p pt
    refine ⟨?_,pr.odd_of_ne_two (by omega)⟩
    by_contra! lt; exact notA (mem_filter.mpr ⟨mem_range.mpr lt,pl,sieveCover pr⟩))
  change (∏ p∈T,w p) ≤ _
  rw [←prod_inter_mul_prod_sdiff T A w]
  exact (mul_le_mul smallP tail (prod_nonneg fun p _ => pos p) (prod_nonneg fun p _ => pos p)).trans square_constant

theorem ranked_product {T : Finset ℕ} {e : ℕ → ℕ} (h : ∀p∈T, 5≤p ∧ p.Prime ∧ 0<e p)
    (k l : ℕ) (hk : 5≤k) (hl : 5≤l)
    (good : (T.filter (fun p => e p=1 ∧ p%3=1)).card ≤ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 k).card)
    (bad : (T.filter (fun p => e p=1 ∧ p%3=2)).card ≤ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 l).card) :
    (∏ p∈T, (1+((p:ℚ)^e p)⁻¹)) ≤ 137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 k, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 l,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) := by
  let small := (fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810)))
  let gain := (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1))
  let a := fun p : ℕ => if e p=1 ∧ p%3=1 then gain p else 1
  let b := fun p : ℕ => if e p=1 ∧ p%3=2 then gain p else 1
  let w := fun p : ℕ => 1+((p:ℚ)^2)⁻¹
  have ap (p : ℕ) : 0≤a p := by dsimp only [a]; split_ifs <;> positivity
  have bp (p : ℕ) : 0≤b p := by dsimp only [b]; split_ifs <;> positivity
  have point (p : ℕ) (pt : p∈T) : 1+((p:ℚ)^e p)⁻¹ ≤ w p*a p*b p := by
    obtain ⟨pl,pr,ep⟩:=h p pt
    have pp : 1 ≤ (p:ℚ) := by exact_mod_cast (show 1≤p by omega)
    by_cases e1 : e p=1
    · have nd : ¬ 3∣p := fun d => (show (3:ℕ)≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)
      have res : p%3=1 ∨ p%3=2 := by omega
      rcases res with rr|rr <;> simp [w,a,b,e1,rr,gain] <;> field_simp <;> nlinarith
    · have hsq : (p:ℚ)^2 ≤ (p:ℚ)^e p := pow_le_pow_right₀ pp (by omega)
      have hpos : 0<(p:ℚ)^2 := by positivity
      simpa [w,a,b,e1] using add_le_add_right (inv_anti₀ hpos hsq) 1
  have ca : (∏p∈T,a p) ≤ ∏p∈small 1 k,gain p := by
    simp only [a,prod_ite,prod_const_one,mul_one]
    refine rank_class (i:=1) hk ?_ good
    intro p hp; obtain ⟨pt,_,rr⟩:=mem_filter.mp hp; exact ⟨(h p pt).1,(h p pt).2.1,rr⟩
  have cb : (∏p∈T,b p) ≤ ∏p∈small 2 l,gain p := by
    simp only [b,prod_ite,prod_const_one,mul_one]
    refine rank_class (i:=2) hl ?_ bad
    intro p hp; obtain ⟨pt,_,rr⟩:=mem_filter.mp hp; exact ⟨(h p pt).1,(h p pt).2.1,rr⟩
  have ss := square_product (fun p (hp : p∈T) => ⟨(h p hp).1,(h p hp).2.1⟩)
  calc (∏p∈T, (1+((p:ℚ)^e p)⁻¹)) ≤ ∏p∈T,w p*a p*b p := prod_le_prod (fun p _ => by positivity) point
    _ = (∏p∈T,w p)*(∏p∈T,a p)*(∏p∈T,b p) := by simp only [prod_mul_distrib]
    _ ≤ _ := mul_le_mul (mul_le_mul ss ca (prod_nonneg fun p _ => ap p) (by norm_num)) cb
      (prod_nonneg fun p _ => bp p) (by
        have nonneg : 0≤∏p∈small 1 k,gain p := prod_nonneg fun p _ => by change 0 ≤ (p:ℚ)*(p+1)/(p^2+1); positivity
        positivity)




private theorem ratios_nat (s : Finset ℕ) :
    (∏p∈s,((p:ℚ)*(p+1)/(p^2+1))) =
    ((∏p∈s,p*(p+1) : ℕ):ℚ) / ((∏p∈s,(p^2+1) : ℕ):ℚ) := by
  rw [Finset.prod_div_distrib]
  push_cast
  rfl

private theorem normalized_certificate (s t : Finset ℕ) (a b : ℕ)
    (test : (2^a+1)*(3^b+1)*137*(∏p∈s,p*(p+1))*(∏p∈t,p*(p+1)) <
      2*(2^a)*(3^b)*125*(∏p∈s,(p^2+1))*(∏p∈t,(p^2+1))) :
    (1+((2:ℚ)^a)⁻¹)*(1+((3:ℚ)^b)⁻¹)*(137/125 *
      (∏p∈s,((p:ℚ)*(p+1)/(p^2+1)))*(∏p∈t,((p:ℚ)*(p+1)/(p^2+1)))) < 2 := by
  rw [ratios_nat,ratios_nat]
  have spos : 0 < ∏p∈s,(p^2+1) := prod_pos fun p _ => by positivity
  have tpos : 0 < ∏p∈t,(p^2+1) := prod_pos fun p _ => by positivity
  generalize (∏p∈s,(p^2+1)) = v at *
  generalize (∏p∈t,(p^2+1)) = z at *
  generalize (∏p∈s,p*(p+1)) = u at *
  generalize (∏p∈t,p*(p+1)) = w at *
  have V : (0:ℚ)<v := by exact_mod_cast spos
  have Z : (0:ℚ)<z := by exact_mod_cast tpos
  have h : (((2:ℚ)^a+1)*(3^b+1)*137*u*w) < 2*(2^a)*(3^b)*125*v*z := by exact_mod_cast test
  field_simp
  nlinarith only [h]


set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_2_26_0 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 272).card=26 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5).card=0 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^2)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 272, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_27_2_36_0 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 380).card=36 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5).card=0 ∧
    (1+((2:ℚ)^27)⁻¹)*(1+((3:ℚ)^2)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 380, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_27_4_109_0 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 1430).card=109 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5).card=0 ∧
    (1+((2:ℚ)^27)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 1430, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 5,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_2_6_1 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 44).card=6 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6).card=1 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^2)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 44, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_7_2_8_1 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 68).card=8 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6).card=1 ∧
    (1+((2:ℚ)^7)⁻¹)*(1+((3:ℚ)^2)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 68, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_2_0_12 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 5).card=0 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 90).card=12 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^2)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 5, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 90,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_13_14_0_41 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 5).card=0 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 420).card=41 ∧
    (1+((2:ℚ)^13)⁻¹)*(1+((3:ℚ)^14)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 5, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 420,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_4_15_1 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 140).card=15 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6).card=1 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 140, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_16_4_21_1 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 200).card=21 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6).card=1 ∧
    (1+((2:ℚ)^16)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 200, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 6,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_4_7_2 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 62).card=7 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12).card=2 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 62, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_8_4_9_2 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 74).card=9 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12).card=2 ∧
    (1+((2:ℚ)^8)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 74, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_10_4_10_2 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 80).card=10 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12).card=2 ∧
    (1+((2:ℚ)^10)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 80, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 12,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_4_1_10 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 8).card=1 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 72).card=10 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 8, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 72,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_11_12_1_14 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 8).card=1 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 108).card=14 ∧
    (1+((2:ℚ)^11)⁻¹)*(1+((3:ℚ)^12)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 8, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 108,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_5_4_2_6 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 14).card=2 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 42).card=6 ∧
    (1+((2:ℚ)^5)⁻¹)*(1+((3:ℚ)^4)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 14, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 42,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem bound_7_8_2_8 :
    ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 14).card=2 ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 54).card=8 ∧
    (1+((2:ℚ)^7)⁻¹)*(1+((3:ℚ)^8)⁻¹) * (137/125 *
      (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 14, (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) * ∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 54,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p) < 2 := by
  refine ⟨by decide +kernel, by decide +kernel, normalized_certificate _ _ _ _ ?_⟩
  decide +kernel

-- Each simple p = 2 mod 3 uses one unit of the 3-adic valuation.
-- The seed 1+2^a uses at least one unit when a is odd.
private theorem simple_three_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) :
    (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1 ∧ p%3=2)).card+1 ≤
      n.factorization 3 := by
  let T := ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1 ∧ p%3=2)
  let v := fun p : ℕ => (1+p^n.factorization p).factorization 3
  have na := Nat.factorization_def n Nat.prime_two
  have n2 : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,na]; exact ha.pos.ne'
  have sv : 1≤v 2 := by
    have d : 3 ∣ 1+2^(padicValNat 2 n) := by
      simpa [Nat.add_comm] using ha.nat_add_dvd_pow_add_pow 2 1
    apply Nat.prime_three.factorization_pos_of_dvd (by positivity)
    simpa [na] using d
  have bound : T.card ≤ ∑p∈n.primeFactors.erase 2,v p := by
    calc T.card = ∑p∈T, (1:ℕ) := by simp
      _ ≤ ∑p∈T, v p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,he,hr⟩:=mem_filter.mp hp
        dsimp [v]; rw [he,pow_one]
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => mem_of_mem_erase (mem_filter.mp hp).1) (fun _ _ _ => Nat.zero_le _)
  have hv := congrArg (fun z : ℕ => z.factorization 3) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (g:=fun p => 1+p^n.factorization p) (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2), zero_add] at hv
  change (∑p∈n.primeFactors,v p)=n.factorization 3 at hv
  rw [←Finset.add_sum_erase _ _ n2] at hv
  change T.card+1≤_; omega

private theorem caps {T : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (h : ∀p∈T, 5≤p ∧ p.Prime ∧ 0<e p)
    (product : (1+((2:ℚ)^a)⁻¹)*(1+((3:ℚ)^b)⁻¹)*(∏p∈T, (1+((p:ℚ)^e p)⁻¹))=2)
    {amin bmin ng nd k l : ℕ} (ak : amin≤a) (bk : bmin≤b) (hk : 5≤k) (hl : 5≤l)
    (certificate : ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 k).card=ng ∧ ((fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 l).card=nd ∧
      (1+((2:ℚ)^amin)⁻¹)*(1+((3:ℚ)^bmin)⁻¹)*(137/125 *
        (∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 1 k,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p)*(∏p∈(fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810))) 2 l,(fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1)) p))<2)
    (g : (T.filter (fun p => e p=1 ∧ p%3=1)).card ≤ ng)
    (d : (T.filter (fun p => e p=1 ∧ p%3=2)).card ≤ nd) : False := by
  obtain ⟨cg,cd,strict⟩:=certificate
  have rank := ranked_product h k l hk hl (cg ▸ g) (cd ▸ d)
  have fa : 1+((2:ℚ)^a)⁻¹ ≤ 1+((2:ℚ)^amin)⁻¹ := by
    exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ak)) 1
  have fb : 1+((3:ℚ)^b)⁻¹ ≤ 1+((3:ℚ)^bmin)⁻¹ := by
    exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) bk)) 1
  have fst := mul_le_mul fa fb (by positivity) (by positivity)
  have out := mul_le_mul fst rank (prod_nonneg fun p _ => by positivity) (by positivity)
  rw [product] at out
  exact (not_lt_of_ge out) strict

/-- Counts of simple primes congruent to 1 and 2 modulo 3 obey quantitative lower bounds.
The two cases where a residue class is absent use the Euler equation a second time after bounding a and b. -/
theorem residue_counts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (a5 : 5≤padicValNat 2 n) (be : Even (n.factorization 3))
    (b2 : 2≤n.factorization 3) (nc : n.primeFactors.card ≤ padicValNat 2 n+2)
    (product : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*
      (∏p∈(n.primeFactors.erase 2).erase 3,(1+((p:ℚ)^n.factorization p)⁻¹))=2) :
    let T := (n.primeFactors.erase 2).erase 3
    let G := (T.filter (fun p => n.factorization p=1 ∧ p%3=1)).card
    let D := (T.filter (fun p => n.factorization p=1 ∧ p%3=2)).card
    (n.factorization 3 = 2 → D≤1 ∧ (D=0 → 37≤G) ∧ (D=1 → 9≤G)) ∧
    (4≤n.factorization 3 → (D=0 → 110≤G) ∧ (D≤1 → 22≤G) ∧ (D≤2 → 11≤G) ∧
      (G=0 → 42≤D ∧ 44≤n.factorization 3) ∧ (G≤1 → 15≤D) ∧ (G≤2 → 9≤D)) := by
  let small := (fun (i k : ℕ) => (Finset.range k).filter (fun p : ℕ => 5 ≤ p ∧ p % 3 = i ∧ ((p ≤ 37 ∧ p.Prime) ∨ p.Coprime 7420738134810)))
  let gain := (fun (p : ℕ) => (p : ℚ) * (p + 1) / (p ^ 2 + 1))
  let T := (n.primeFactors.erase 2).erase 3
  let G := (T.filter (fun p => n.factorization p=1 ∧ p%3=1)).card
  let D := (T.filter (fun p => n.factorization p=1 ∧ p%3=2)).card
  let a := padicValNat 2 n
  let b := n.factorization 3
  change (b=2 → D≤1 ∧ (D=0 → 37≤G) ∧ (D=1 → 9≤G)) ∧
    (4≤b → (D=0 → 110≤G) ∧ (D≤1 → 22≤G) ∧ (D≤2 → 11≤G) ∧
      (G=0 → 42≤D ∧ 44≤b) ∧ (G≤1 → 15≤D) ∧ (G≤2 → 9≤D))
  have bg : D+1≤b := simple_three_budget hn ha
  have n2 : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_def n Nat.prime_two]
    exact ha.pos.ne'
  have n3 : 3∈n.primeFactors.erase 2 := by
    apply mem_erase.mpr; refine ⟨by decide,?_⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have tc : T.card≤a := by
    have c2 := Finset.card_erase_add_one n2
    have c3 := Finset.card_erase_add_one n3
    dsimp [T,a]; omega
  have ga : G≤a := (Finset.card_filter_le _ _).trans tc
  have da : D≤a := (Finset.card_filter_le _ _).trans tc
  have h (p : ℕ) (pt : p∈T) : 5≤p ∧ p.Prime ∧ 0<n.factorization p := by
    obtain ⟨p3,p2,pm⟩:=show p≠3 ∧ p≠2 ∧ p∈n.primeFactors by simpa [T,Finset.mem_erase] using pt
    have pr := Nat.prime_of_mem_primeFactors pm
    have nz := (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using pm : p∈n.factorization.support))
    have pl : 5≤p := by by_contra! lt; interval_cases p <;> norm_num at *
    exact ⟨pl,pr,by omega⟩
  have ex {aa bb gg dd k l : ℕ} (c : (small 1 k).card=gg ∧ (small 2 l).card=dd ∧
      (1+((2:ℚ)^aa)⁻¹)*(1+((3:ℚ)^bb)⁻¹)*(137/125*(∏p∈small 1 k,gain p)*∏p∈small 2 l,gain p)<2)
      (ak : aa≤a) (bk : bb≤b) (hk : 5≤k) (hl : 5≤l) (g : G≤gg) (d : D≤dd) : False :=
    caps h product ak bk hk hl c g d
  change 5≤a at a5
  change 2≤b at b2
  have g27 (d : D=0) : 27≤G := by by_contra! lt; exact ex bound_5_2_26_0 a5 b2 (by decide) (by decide) (by omega) (by omega)
  have g7 (d : D≤1) : 7≤G := by by_contra! lt; exact ex bound_5_2_6_1 a5 b2 (by decide) (by decide) (by omega) d
  constructor
  · intro bval
    refine ⟨by omega,?_,?_⟩
    · intro d
      have gl := g27 d
      by_contra! lt; exact ex bound_27_2_36_0 (by omega) b2 (by decide) (by decide) (by omega) (by omega)
    · intro d
      have gl := g7 (by omega)
      by_contra! lt; exact ex bound_7_2_8_1 (by omega) b2 (by decide) (by decide) (by omega) (by omega)
  · intro b4
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro d
      have gl := g27 d
      by_contra! lt; exact ex bound_27_4_109_0 (by omega) b4 (by decide) (by decide) (by omega) (by omega)
    · intro d
      have gl : 16≤G := by by_contra! lt; exact ex bound_5_4_15_1 a5 b4 (by decide) (by decide) (by omega) d
      by_contra! lt; exact ex bound_16_4_21_1 (by omega) b4 (by decide) (by decide) (by omega) d
    · intro d
      have g8 : 8≤G := by by_contra! lt; exact ex bound_5_4_7_2 a5 b4 (by decide) (by decide) (by omega) d
      have g10 : 10≤G := by by_contra! lt; exact ex bound_8_4_9_2 (by omega) b4 (by decide) (by decide) (by omega) d
      by_contra! lt; exact ex bound_10_4_10_2 (by omega) b4 (by decide) (by decide) (by omega) d
    · intro g
      have d13 : 13≤D := by by_contra! lt; exact ex bound_5_2_0_12 a5 b2 (by decide) (by decide) (by omega) (by omega)
      have d42 : 42≤D := by by_contra! lt; exact ex bound_13_14_0_41 (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      have ev : Even b := be
      obtain ⟨k,hk⟩ := ev
      exact ⟨d42,by omega⟩
    · intro g
      have d11 : 11≤D := by by_contra! lt; exact ex bound_5_4_1_10 a5 b4 (by decide) (by decide) g (by omega)
      by_contra! lt; exact ex bound_11_12_1_14 (by omega) (by omega) (by decide) (by decide) g (by omega)
    · intro g
      have d7 : 7≤D := by by_contra! lt; exact ex bound_5_4_2_6 a5 b4 (by decide) (by decide) g (by omega)
      by_contra! lt; exact ex bound_7_8_2_8 (by omega) (by omega) (by decide) (by decide) g (by omega)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    let S : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    let T := (n.primeFactors.erase 2).erase 3
    let G := (T.filter (fun p => n.factorization p=1 ∧ p%3=1)).card
    let D := (T.filter (fun p => n.factorization p=1 ∧ p%3=2)).card
    n.factorization 3=2 → D≤1 → (D=0 → 37≤G) → (D=1 → 9≤G) → padicValNat 2 n≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    let S : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    let T := (n.primeFactors.erase 2).erase 3
    let G := (T.filter (fun p => n.factorization p=1 ∧ p%3=1)).card
    let D := (T.filter (fun p => n.factorization p=1 ∧ p%3=2)).card
    4≤n.factorization 3 → (D=0 → 110≤G) → (D≤1 → 22≤G) → (D≤2 → 11≤G) →
    (G=0 → 42≤D ∧ 44≤n.factorization 3) → (G≤1 → 15≤D) → (G≤2 → 9≤D) → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1.H2 := by
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩
  refine ⟨max A₁ A₂,?_⟩
  intro n hn ns ha a5 sd nine be b2 res euler incl card lower S R weight demand
  have ⟨low,high⟩ := residue_counts hn ha a5 be b2 card euler
  by_cases eq : n.factorization 3=2
  · obtain ⟨d,g0,g1⟩:=low eq
    exact (h₁ n hn ns ha a5 sd nine be b2 res euler incl card lower weight demand eq d g0 g1).trans (le_max_left _ _)
  · have b4 : 4≤n.factorization 3 := by obtain ⟨v,hv⟩ := be; omega
    obtain ⟨g0,g1,g2,d0,d1,d2⟩:=high b4
    exact (h₂ n hn ns ha a5 sd nine be b2 res euler incl card lower weight demand b4 g0 g1 g2 d0 d1 d2).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1_H2_R2
