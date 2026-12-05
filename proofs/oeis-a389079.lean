import OMAStatements.S_oeis_a389079

-- A389079 conjectures: Antti Karttunen. Statement: Sudharsan Rajendiran.
-- Proof: Hermes for @my-other-github-account; prime-product route from the fast-solve scout.
namespace OMA.S_oeis_a389079
open Finset
private def wt (b : Bool) (n d : ℕ) := if (if b then d.Coprime (n/d) else Squarefree d) then d else 0
private def tot (b : Bool) (n : ℕ) := ∑ d ∈ n.divisors, wt b n d
private theorem wt_mul (b : Bool) {m n a c : ℕ} (h : m.Coprime n) (ha : a ∣ m) (hc : c ∣ n) (ha0 : a ≠ 0) (hc0 : c ≠ 0) :
    wt b (m*n) (a*c) = wt b m a * wt b n c := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hc
  have hac := h.coprime_dvd_left (Nat.dvd_mul_right a x) |>.coprime_dvd_right (Nat.dvd_mul_right c y)
  have hay := h.coprime_dvd_left (Nat.dvd_mul_right a x) |>.coprime_dvd_right (Nat.dvd_mul_left y c)
  have hcx := h.symm.coprime_dvd_left (Nat.dvd_mul_right c y) |>.coprime_dvd_right (Nat.dvd_mul_left x a)
  cases b <;> simp [wt, Nat.squarefree_mul_iff, hac, show a*x*(c*y) = a*c*(x*y) by ring, ha0, hc0, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, hay, hcx] <;> split_ifs <;> simp_all
private theorem tot_mul (b : Bool) {m n : ℕ} (h : m.Coprime n) : tot b (m*n) = tot b m * tot b n := by
  unfold tot
  rw [show (m*n).divisors = (m.divisors ×ˢ n.divisors).image (fun z => z.1*z.2) by rw [← Finset.mul_def, Nat.divisors_mul], Finset.sum_image h.mul_injOn_divisors, Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact wt_mul b h (Nat.dvd_of_mem_divisors hi) (Nat.dvd_of_mem_divisors hj) (Nat.pos_of_mem_divisors hi).ne' (Nat.pos_of_mem_divisors hj).ne'
private theorem tot_pow (b : Bool) {p e : ℕ} (hp : p.Prime) (he : 0 < e) : tot b (p^e) = 1 + p^(if b then e else 1) := by
  let t := if b then e else 1
  have ht : 0 < t ∧ t ≤ e := by cases b <;> simp_all [t] <;> omega
  unfold tot
  rw [Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (e+1), ((if i = 0 then 1 else 0) + (if i = t then p^t else 0)) := by
      apply sum_congr rfl
      intro i hi
      have hie : i ≤ e := by simpa using hi
      by_cases hi0 : i = 0
      · subst i; cases b <;> simp [wt,t,he.ne', Ne.symm he.ne']
      · cases b
        · simp [wt,t,Nat.squarefree_pow_iff hp.ne_one hi0,hp.squarefree,hi0]; split_ifs with h <;> simp_all
        · by_cases hie' : i = e
          · subst i; simp [wt,t,he.ne',Nat.div_self (pow_pos hp.pos e)]
          · have hs : 0 < e-i := by omega
            simp [wt,t,Nat.pow_div hie hp.pos,Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi0), Nat.coprime_pow_right_iff hs, hp.ne_one,hi0,hie']
    _ = _ := by rw [sum_add_distrib]; simp [ht.2, Nat.lt_succ_of_le ht.2,t]
private def u (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e
private theorem oddprodAux (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p ∧ p ≤ 2*m+1) :
    ∏ p ∈ s, u p 2 ≤ (4*(m:ℚ)+3)/(3*m+3) := by
  induction m generalizing s with
  | zero =>
    have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p h => by have := hs p h; omega)
    norm_num [this]
  | succ m ih =>
    let v := 2*(m+1)+1
    have small : ∀ p ∈ s.erase v, Odd p ∧ 3 ≤ p ∧ p ≤ 2*m+1 := by
      intro p hp
      obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨⟨i,hi⟩,h3,hl⟩ := hs p hp
      dsimp [v] at hne
      exact ⟨⟨i,hi⟩,h3,by omega⟩
    have hp := ih _ small
    have hv : (0:ℚ) < 2*((m:ℚ)+1)+1 := by positivity
    have step : u v 2 * ((4*(m:ℚ)+3)/(3*m+3)) ≤ (4*((m:ℚ)+1)+3)/(3*((m:ℚ)+1)+3) := by
      simp only [u,v,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      field_simp; nlinarith [sq_nonneg (m:ℚ), Nat.cast_nonneg (α := ℚ) m]
    push_cast
    apply le_trans _ step
    by_cases h : v ∈ s
    · rw [← Finset.mul_prod_erase s (u · 2) h]
      exact mul_le_mul_of_nonneg_left hp (by dsimp [u]; positivity)
    · rw [Finset.erase_eq_of_notMem h] at hp
      apply hp.trans
      exact le_mul_of_one_le_left (by positivity) (by dsimp [u]; linarith [show (0:ℚ) ≤ 1/(v:ℚ)^2 by positivity])
private def fac (b : Bool) (p e : ℕ) : ℚ := (1+(p:ℚ)^(if b then e else 1))/(p:ℚ)^e
private theorem normTot (b : Bool) {n : ℕ} (hn : n ≠ 0) :
    (tot b n : ℚ)/n = ∏ p ∈ n.primeFactors, fac b p (n.factorization p) := by
  have h1 : tot b 1 = 1 := by cases b <;> simp [tot,wt]
  have h := Nat.multiplicative_factorization (tot b) (fun _ _ => tot_mul b) h1 hn
  change tot b n = ∏ p ∈ n.primeFactors, tot b (p ^ n.factorization p) at h
  have hn' : (n:ℚ) = ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [h,Nat.cast_prod,hn',← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [tot_pow b (Nat.prime_of_mem_primeFactors hp) he]
  push_cast
  rfl
private theorem seqBound {n : ℕ} (hs : InSeq n) :
    2 ≤ (∏ p ∈ n.primeFactors, fac true p (n.factorization p)) + ∏ p ∈ n.primeFactors, fac false p (n.factorization p) := by
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := hs.1; omega
  rw [← normTot _ hn, ← normTot _ hn, ← add_div, le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  have h := hs.2.2
  unfold unitaryDivisors at h
  simp only [Finset.sum_filter] at h
  exact_mod_cast (show 2*n ≤ tot true n + tot false n by simpa [tot,wt] using h)
private theorem localBound (b : Bool) {p e q d : ℕ} (hq : 1 ≤ q) (hp : q ≤ p) (hd : 1 ≤ d) (he : d ≤ e) : fac b p e ≤ fac b q d := by
  have hq' : (1:ℚ) ≤ q := by exact_mod_cast hq
  have hp' : (q:ℚ) ≤ p := by exact_mod_cast hp
  have hpp : 0 < (p:ℚ) := by linarith
  have hqq : 0 < (q:ℚ) := by linarith
  have H (i j : ℕ) (h : i ≤ j) : (q:ℚ)^i ≤ (p:ℚ)^j := (pow_le_pow_left₀ hqq.le hp' _).trans (pow_le_pow_right₀ (hq'.trans hp') h)
  cases b
  · obtain ⟨k,rfl⟩ : ∃ k, e = k+1 := ⟨e-1,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, d = l+1 := ⟨d-1,by omega⟩
    have hk := H l k (by omega)
    have h1 : 1/(p:ℚ) ≤ 1/q := one_div_le_one_div_of_le hqq hp'
    have h2 : (1+1/(p:ℚ))/(p:ℚ)^k ≤ (1+1/(q:ℚ))/(q:ℚ)^l := div_le_div₀ (by positivity) (by linarith) (by positivity) hk
    simpa only [fac,Bool.false_eq_true,if_false,pow_one,pow_succ,pow_zero,one_mul] using (show (1+(p:ℚ))/((p:ℚ)^k*p) ≤ (1+(q:ℚ))/((q:ℚ)^l*q) by convert h2 using 1 <;> field_simp <;> ring)
  · have h1 := one_div_le_one_div_of_le (pow_pos hqq d) (H d e he)
    simp only [fac,if_true,add_div,div_self (pow_ne_zero _ hpp.ne'),div_self (pow_ne_zero _ hqq.ne')]; linarith
private theorem primeInfo {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : Odd p ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  have h := Nat.prime_of_mem_primeFactors hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  have oddp : Odd p := by obtain ⟨k,hk⟩ := hdiv; exact (Nat.odd_mul.mp (hk ▸ ho)).1
  exact ⟨oddp,by obtain ⟨i,hi⟩ := oddp; have := h.two_le; omega, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)⟩
private theorem few {n : ℕ} (hs : InSeq n) : 3 ≤ n.primeFactors.card := by
  by_contra! hc
  have hn : n ≠ 0 := by obtain ⟨j,h⟩ := hs.1; omega
  have H := hs.2.1
  rw [Nat.squarefree_iff_factorization_le_one hn] at H
  push_neg at H
  obtain ⟨p,he⟩ := H
  have hp : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
  let s := n.primeFactors.erase p
  have hc' : s.card ≤ 1 := by dsimp [s]; rw [card_erase_of_mem hp]; omega
  have hb (q r : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpq : q ≤ p) (hpr : ∀ j ∈ s, r ≤ j) (b : Bool) :
      (∏ j ∈ n.primeFactors, fac b j (n.factorization j)) ≤ fac b q 2 * fac b r 1 := by
    rw [← Finset.mul_prod_erase _ _ hp]
    apply mul_le_mul (localBound b hq hpq (by decide) he) _ (prod_nonneg (fun _ _ => by dsimp [fac]; positivity)) (by dsimp [fac]; positivity)
    calc
      _ ≤ ∏ _j ∈ s, fac b r 1 := Finset.prod_le_prod (fun _ _ => by dsimp [fac]; positivity) (fun j hj => localBound b hr (hpr j hj) (by decide) (primeInfo hs.1 (mem_of_mem_erase hj)).2.2)
      _ ≤ _ := by
        rw [prod_const]
        have h : 1 ≤ fac b r 1 := by cases b <;> simp [fac] <;> apply (le_div_iff₀ (by exact_mod_cast hr : (0:ℚ) < r)).mpr <;> linarith
        simpa using pow_le_pow_right₀ h hc'
  have h := seqBound hs
  obtain ⟨hpo,hp3,_⟩ := primeInfo hs.1 hp
  by_cases hp' : p = 3
  · have h5 (j) (hj : j ∈ s) : 5 ≤ j := by
      obtain ⟨⟨i,hi⟩,hj3,_⟩ := primeInfo hs.1 (mem_of_mem_erase hj)
      have := (mem_erase.mp hj).1; omega
    have h1 := hb 3 5 (by decide) (by decide) hp3 h5 true
    have h2 := hb 3 5 (by decide) (by decide) hp3 h5 false
    norm_num [fac] at h1 h2 h; linarith
  · have h5 : 5 ≤ p := by obtain ⟨i,hi⟩ := hpo; omega
    have h3 (j) (hj : j ∈ s) := (primeInfo hs.1 (mem_of_mem_erase hj)).2.1
    have h1 := hb 5 3 (by decide) (by decide) h5 h3 true
    have h2 := hb 5 3 (by decide) (by decide) h5 h3 false
    norm_num [fac] at h1 h2 h; linarith
private theorem noEuler {n : ℕ} (hs : InSeq n) : ¬ InA228058 n := by
  rintro ⟨_,p,j,r,pp,hmod,hr,hcop,hn⟩
  have hp5 : 5 ≤ p := by have := pp.two_le; omega
  have rn : r ≠ 0 := by omega
  have pa : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, by rw [hn]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _, by obtain ⟨i,hi⟩ := hs.1; omega⟩
  let s := n.primeFactors.erase p
  have hcard : 2 ≤ s.card := by dsimp [s]; rw [card_erase_of_mem pa]; have := few hs; omega
  have exp2 (q) (hq : q ∈ s) : 2 ≤ n.factorization q := by
    have H := (primeInfo hs.1 (mem_of_mem_erase hq)).2.2
    have ne := (mem_erase.mp hq).1
    rw [hn,Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ rn), Finsupp.add_apply, pp.factorization_pow, Finsupp.single_eq_of_ne ne, Nat.factorization_pow] at H ⊢ <;> simp_all <;> omega
  have smallU : (∏ q ∈ s, fac true q (n.factorization q)) ≤ 4/3 := by
    have h := oddprodAux s n (fun q hq => ⟨(primeInfo hs.1 (mem_of_mem_erase hq)).1,(primeInfo hs.1 (mem_of_mem_erase hq)).2.1,by have := Nat.le_of_mem_primeFactors (mem_of_mem_erase hq); omega⟩)
    apply le_trans _ (le_trans h (by apply (div_le_iff₀ (by positivity)).mpr; linarith))
    apply prod_le_prod (fun _ _ => by dsimp [fac]; positivity)
    intro q hq
    have hq3 := (primeInfo hs.1 (mem_of_mem_erase hq)).2.1
    have H := localBound true (by omega : 1 ≤ q) (le_refl q) (by decide) (exp2 q hq)
    apply H.trans; dsimp [fac,u]; field_simp; linarith
  have smallS : (∏ q ∈ s, fac false q (n.factorization q)) ≤ (4/9:ℚ)^2 := by
    calc
      _ ≤ ∏ _q ∈ s, (4/9:ℚ) := by
        apply prod_le_prod (fun _ _ => by dsimp [fac]; positivity)
        intro q hq
        have H := localBound false (by decide : 1 ≤ 3) (primeInfo hs.1 (mem_of_mem_erase hq)).2.1 (by decide) (exp2 q hq)
        exact H.trans (by norm_num [fac])
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hb (b : Bool) : fac b p (n.factorization p) ≤ 6/5 := by
    have H := localBound b (by decide : 1 ≤ 5) hp5 (by decide : 1 ≤ 1) (primeInfo hs.1 pa).2.2
    exact H.trans (by cases b <;> norm_num [fac])
  have h := seqBound hs
  rw [← mul_prod_erase _ _ pa, ← mul_prod_erase (f := fun q => fac false q (n.factorization q)) _ pa] at h
  have U := mul_le_mul (hb true) smallU (prod_nonneg (fun _ _ => by dsimp [fac]; positivity)) (by norm_num)
  have S := mul_le_mul (hb false) smallS (prod_nonneg (fun _ _ => by dsimp [fac]; positivity)) (by norm_num)
  dsimp [s] at U S
  linarith
end OMA.S_oeis_a389079

theorem OMA.solution : type_of% @OMA.S_oeis_a389079.main := fun _ h =>
  ⟨OMA.S_oeis_a389079.noEuler h, OMA.S_oeis_a389079.few h⟩
