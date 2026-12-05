import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Complementary unitary abundancy after removing complete prime-power blocks supported
on a Fermat number. The progression of the Fermat prime factors yields uniform harmonic
and inverse-square estimates. A rational denominator gap gives an explicit bound on
the Fermat index from the number of remaining primes. -/
-- Credit: @romius

open Finset
open scoped Classical
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2
theorem dyadic_harmonic (s : ℕ) :
    (∑ k∈Ico (1:ℕ) (2^s), (1:ℚ)/k) ≤ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have pos : 0<2^s := pow_pos (by decide) _
    have mono : 2^s ≤ 2^(s+1) := by rw [pow_succ]; omega
    have block : (∑ k∈Ico ((2:ℕ)^s) (2^(s+1)), (1:ℚ)/k) ≤ 1 := calc
      _ ≤ ∑ _k∈Ico ((2:ℕ)^s) (2^(s+1)), (1:ℚ)/(2^s:ℕ) := by
        apply sum_le_sum
        intro k hk
        exact one_div_le_one_div_of_le (by exact_mod_cast pos)
          (by exact_mod_cast (mem_Ico.mp hk).1)
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
        have diff : 2^(s+1)-2^s=2^s := by rw [pow_succ]; omega
        rw [diff]
        have nz : ((2^s:ℕ):ℚ)≠0 := by exact_mod_cast pos.ne'
        field_simp
    rw [← sum_Ico_consecutive (fun k : ℕ => (1:ℚ)/k) pos mono]
    push_cast
    linarith

theorem harmonic_sparse {W : Finset ℕ} {s : ℕ} (pos : ∀k∈W,0<k) (size : W.card≤2^s) :
    (∑k∈W,(1:ℚ)/k) ≤ s+1 := by
  classical
  let lo := W.filter fun k => k<2^s
  let hi := W.filter fun k => ¬k<2^s
  have sub : lo⊆Ico (1:ℕ) (2^s) := by
    intro k hk
    obtain ⟨kw,lt⟩ := mem_filter.mp hk
    exact mem_Ico.mpr ⟨pos k kw,lt⟩
  have first : (∑k∈lo,(1:ℚ)/k) ≤ s :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (dyadic_harmonic s)
  have powpos : 0<2^s := pow_pos (by decide) _
  have second : (∑k∈hi,(1:ℚ)/k) ≤ 1 := calc
    _ ≤ ∑_k∈hi,(1:ℚ)/(2^s:ℕ) := by
      apply sum_le_sum
      intro k hk
      have big := le_of_not_gt (mem_filter.mp hk).2
      exact one_div_le_one_div_of_le (by exact_mod_cast powpos) (by exact_mod_cast big)
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      apply (div_le_one (by exact_mod_cast powpos)).2
      exact_mod_cast (card_le_card (show hi⊆W from filter_subset ..)).trans size
  have split : (∑k∈lo,(1:ℚ)/k)+(∑k∈hi,(1:ℚ)/k)=∑k∈W,(1:ℚ)/k :=
    sum_filter_add_sum_filter_not W (fun k => k<2^s) _
  linarith

theorem square_interval (K : ℕ) : (∑k∈Ico 1 (K+1),(1:ℚ)/(k:ℚ)^2) ≤ 2-2/(K+1:ℕ) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega : 1≤k+1)]
    push_cast at ih ⊢
    have step : (1:ℚ)/((k:ℚ)+1)^2 ≤ 2/((k:ℚ)+1)-2/((k:ℚ)+1+1) := by
      have h : 0<(k:ℚ)+1 := by positivity
      have h' : 0<(k:ℚ)+1+1 := by positivity
      field_simp
      nlinarith [sq_nonneg (k:ℚ)]
    linarith

theorem square_sparse (W : Finset ℕ) (pos : ∀k∈W,0<k) :
    (∑k∈W,(1:ℚ)/(k:ℚ)^2) ≤ 2 := by
  let K := W.sup id
  have sub : W⊆Ico 1 (K+1) := by
    intro k hk
    exact mem_Ico.mpr ⟨pos k hk,Nat.lt_succ_of_le (le_sup (f:=id) hk)⟩
  have one := (sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (1:ℚ)/(k:ℚ)^2)
    sub (fun _ _ _ => by positivity)).trans (square_interval K)
  have nonneg : (0:ℚ) ≤ 2/(K+1:ℕ) := by positivity
  linarith

/-- The progression indices are distinct. Dyadic intervals control their reciprocals and a telescoping sum controls their inverse squares. -/
theorem fermat_sums (s : ℕ) (hs : 2 ≤ s) :
    let T := (Nat.fermatNumber s).primeFactors
    let m : ℕ := 2^(s+2)
    (∑p∈T,(m:ℚ)/p)  ≤  s+1 ∧ (∑p∈T,(m:ℚ)^2/(p:ℚ)^2)  ≤  2 := by
  classical
  intro T m
  have mpos : 0 < m := pow_pos (by decide) _
  have fp : ∀ p∈T,p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have size : T.card ≤ 2^s := by
    have lower : 2^T.card  ≤  ∏p∈T,p := calc
      _ = ∏_p∈T,2 := by simp
      _  ≤  _ := prod_le_prod' (fun p hp => (fp p hp).two_le)
    have upper := Nat.le_of_dvd (Nat.succ_pos (2^(2^s))) (Nat.prod_primeFactors_dvd (Nat.fermatNumber s))
    change (∏ p∈T,p)  ≤  2^(2^s)+1 at upper
    by_contra! large
    have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2^s+1 ≤ T.card by omega)
    rw [pow_succ] at exp
    have one : 1 < 2^(2^s) := Nat.one_lt_pow (by positivity) (by decide)
    omega
  let f (p : ℕ) := (p-1)/m
  have repr {p : ℕ} (hp : p∈T) : p=f p*m+1 := by
    obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt s p hs (fp p hp) (Nat.dvd_of_mem_primeFactors hp)
    change p=k*m+1 at hk
    simp [f,hk,Nat.mul_div_cancel _ mpos]
  have fpos {p : ℕ} (hp : p∈T) : 0 < f p := by
    by_contra! h
    have zero : f p=0 := by omega
    have eq := repr hp
    have pp := (fp p hp).two_le
    simp [zero] at eq
    omega
  have inj : Set.InjOn f T := by
    intro p hp q hq same
    exact (repr hp).trans (same ▸ (repr hq).symm)
  let W := T.image f
  have posW : ∀k∈W,0 < k := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact fpos hp
  have hw : W.card  ≤  2^s := (card_image_le.trans size)
  have term {p : ℕ} (hp : p∈T) : (m:ℚ)/p  ≤  1/(f p:ℚ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast (fp p hp).pos) (by exact_mod_cast fpos hp)).2
    have line : (p:ℚ)=(f p:ℚ)*m+1 := by exact_mod_cast repr hp
    nlinarith
  have h := harmonic_sparse posW hw
  have z := square_sparse W posW
  change (∑k∈T.image f,(1:ℚ)/k)  ≤  _ at h
  change (∑k∈T.image f,(1:ℚ)/(k:ℚ)^2)  ≤  _ at z
  rw [sum_image inj] at h z
  refine ⟨(sum_le_sum (fun p hp => term hp)).trans h,?_⟩
  apply le_trans (sum_le_sum ?_) z
  intro p hp
  have hh := pow_le_pow_left₀ (show (0:ℚ) ≤ (m:ℚ)/p by positivity) (term hp) 2
  simpa [div_pow] using hh

theorem product_sum_bound (T : Finset ℕ) (x : ℕ→ℚ) (pos : ∀i∈T,0≤x i) :
    (∏i∈T,(1+x i))-1 ≤ (∏i∈T,(1+x i))*(∑i∈T,x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T nk ih =>
    have point : ∀i∈T,0≤x i := fun i hi => pos i (mem_insert_of_mem hi)
    have kp := pos k (mem_insert_self ..)
    have one : (1:ℚ) ≤ ∏i∈T,(1+x i) := one_le_prod (fun i hi => by have := point i hi; linarith)
    have kfac : 1≤1+x k := by linarith
    have grow : 1≤(1+x k)*(∏i∈T,(1+x i)) := one_le_mul_of_one_le_of_one_le kfac one
    have first := mul_le_mul_of_nonneg_left (ih point) (show 0≤1+x k by linarith)
    have second := mul_le_mul_of_nonneg_right grow kp
    rw [prod_insert nk,sum_insert nk]
    nlinarith only [first,second]

theorem abundancy_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p))=2 := by
  obtain ⟨pos,hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at hs
  have num : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*(n:ℚ) := by exact_mod_cast hs
  have den : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=(n:ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  have point : ∀p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p)=
      (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  rw [prod_congr rfl point,prod_div_distrib,num,den]
  have nz : (n:ℚ)≠0 := by exact_mod_cast pos.ne'
  field_simp

theorem complement_gap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (sub : T⊆n.primeFactors) :
    let b (p : ℕ) := (p:ℚ)^n.factorization p
    let A := ∏p∈n.primeFactors\T,(1+1/b p)
    0≤2-A ∧ (∀p∈T,1≤b p*(2-A)) ∧ 2-A ≤ 2*(∑p∈T,1/b p) := by
  intro b A
  let J := ∏p∈T,(1+1/b p)
  have bal : A*J=2 := (prod_sdiff sub).trans (abundancy_eq_two hn)
  have A1 : 1≤A := one_le_prod (fun p _ => le_add_of_nonneg_right (by dsimp [b]; positivity))
  have J1 : 1≤J := one_le_prod (fun p _ => le_add_of_nonneg_right (by dsimp [b]; positivity))
  have nonneg : 0≤2-A := by nlinarith [mul_nonneg (by linarith : 0≤A) (sub_nonneg.mpr J1)]
  refine ⟨nonneg,?_,?_⟩
  · intro p hp
    have bp : 0<b p := pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hp)).pos) _
    have others : (1:ℚ) ≤ ∏q∈T.erase p,(1+1/b q) := one_le_prod (fun q _ => le_add_of_nonneg_right (by dsimp [b]; positivity))
    have fac : J=(1+1/b p)*(∏q∈T.erase p,(1+1/b q)) := (mul_prod_erase _ _ hp).symm
    have block : 1+1/b p ≤ J := by
      rw [fac]
      exact le_mul_of_one_le_right (by positivity) others
    have piece := mul_le_mul_of_nonneg_left block (by linarith : 0≤A)
    rw [bal] at piece
    have inv : 1/b p ≤ 2-A := by
      have h := mul_le_mul_of_nonneg_right A1 (show 0≤1/b p by positivity)
      nlinarith
    have ineq := (div_le_iff₀ bp).mp inv
    linarith [mul_comm (2-A) (b p)]
  · have x := product_sum_bound T (fun p => 1/b p) (fun p _ => by dsimp [b]; positivity)
    change J-1 ≤ J*(∑p∈T,1/b p) at x
    have h := mul_le_mul_of_nonneg_left x (show 0≤A by linarith)
    rw [← mul_assoc,bal,mul_sub,bal,mul_one] at h
    exact h

/-- The omitted Fermat block controls the shortfall of the complementary product from two. -/
theorem fermat_gap {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : 2 ≤ s)
    (div : Nat.fermatNumber s ∣ n) :
    let T := (Nat.fermatNumber s).primeFactors
    let m : ℕ := 2^(s+2)
    let b (p : ℕ) := (p:ℚ)^n.factorization p
    let g := 2-∏p∈n.primeFactors\T,(1+1/b p)
    0 ≤ g ∧ (∀p∈T,1 ≤ b p*g) ∧ (m:ℚ)*g ≤ 2*(s+1) ∧
      ∀M : ℕ, (∀p∈T,M*p^2 ≤ p^n.factorization p) → (m:ℚ)^2*M*g ≤ 4 := by
  intro T m b g
  have sub : T⊆n.primeFactors := Nat.primeFactors_mono div hn.2.ne'
  obtain ⟨gp,single,upper⟩ := complement_gap hn sub
  change 0 ≤ g at gp
  change ∀p∈T,1 ≤ b p*g at single
  change g ≤ 2*(∑p∈T,1/b p) at upper
  obtain ⟨harm,square⟩ := fermat_sums s hs
  change (∑p∈T,(m:ℚ)/p) ≤ s+1 at harm
  change (∑p∈T,(m:ℚ)^2/(p:ℚ)^2) ≤ 2 at square
  have qpos {p : ℕ} (hp : p∈T) : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have bpos {p : ℕ} (hp : p∈T) : 0<b p := pow_pos (qpos hp) _
  have m0 : (0:ℚ) ≤ m := by positivity
  refine ⟨gp,single,?_,?_⟩
  · have summ : (∑p∈T,(m:ℚ)*(1/b p)) ≤ s+1 := by
      apply le_trans (sum_le_sum ?_) harm
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (sub hp))
      have ppow : (p:ℚ) ≤ b p := by
        change (p:ℚ) ≤ (p:ℚ)^n.factorization p
        have nat := Nat.pow_le_pow_right pp.pos ep
        exact_mod_cast (show p ≤ p^n.factorization p by simpa using nat)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left m0 (qpos hp) ppow
    rw [← mul_sum] at summ
    nlinarith only [summ,mul_le_mul_of_nonneg_left upper m0]
  · intro M guard
    have mm : (0:ℚ) ≤ (m:ℚ)^2*M := by positivity
    have summ : (∑p∈T,((m:ℚ)^2*M)*(1/b p)) ≤ 2 := by
      apply le_trans (sum_le_sum ?_) square
      intro p hp
      have e : (M:ℚ)*(p:ℚ)^2 ≤ b p := by
        change (M:ℚ)*(p:ℚ)^2 ≤ (p:ℚ)^n.factorization p
        exact_mod_cast guard p hp
      have localBound : (M:ℚ)/b p ≤ 1/(p:ℚ)^2 := by
        apply (div_le_div_iff₀ (bpos hp) (pow_pos (qpos hp) _)).2
        simpa using e
      convert mul_le_mul_of_nonneg_left localBound (sq_nonneg (m:ℚ)) using 1 <;> ring
    rw [← mul_sum] at summ
    nlinarith only [summ,mul_le_mul_of_nonneg_left upper mm]

theorem seed_subset {n : ℕ} (pos : 0<padicValNat 2 n)
    (seed : 2^(padicValNat 2 n)+1∣n/2^(padicValNat 2 n)) :
    Nat.fermatNumber ((n.factorization 2).factorization 2)∣n := by
  rw [← Nat.factorization_def n Nat.prime_two] at pos seed
  exact (OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.fermat_dvd_seed pos).trans
    (seed.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)))

theorem square_below_pow {s : ℕ} (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith only [ih,hn,Nat.mul_le_mul_right n hn]

theorem denominator_gap (S : Finset ℕ) (d : ℕ→ℕ) (pos : ∀p∈S,0<d p)
    (small : (∏p∈S,(1+1/(d p:ℚ))) < 2) :
    1 ≤ ((∏p∈S,d p):ℕ)*(2-∏p∈S,(1+1/(d p:ℚ))) := by
  let P := ∏p∈S,d p
  let Q := ∏p∈S,(d p+1)
  let y := ∏p∈S,(1+1/(d p:ℚ))
  have ppos : 0<P := prod_pos pos
  have pposQ : (0:ℚ)<P := by exact_mod_cast ppos
  have ratio : y=(Q:ℚ)/P := by
    dsimp [y,Q,P]
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have q : (d p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  change y<2 at small
  rw [ratio] at small
  have gap : Q+1 ≤ 2*P := by
    have lt : Q<2*P := by exact_mod_cast (div_lt_iff₀ pposQ).mp small
    omega
  have g : (Q:ℚ)+1 ≤ 2*P := by exact_mod_cast gap
  have equal := (eq_div_iff pposQ.ne').mp ratio
  change 1 ≤ (P:ℚ)*(2-y)
  nlinarith only [g,equal]

theorem gap_constants (k : ℕ) :
    let B := 4^(k+1).factorial
    let C := 4^(k+2).factorial
    2*B ≤ C ∧ (4*B)^(k+1) ≤ C := by
  intro B C
  have fpos := Nat.factorial_pos (k+1)
  have kf := Nat.self_le_factorial (k+1)
  have a : (k+1).factorial+1 ≤ (k+2).factorial := by
    rw [Nat.factorial_succ (k+1)]
    nlinarith
  have b : ((k+1).factorial+1)*(k+1) ≤ (k+2).factorial := by
    rw [Nat.factorial_succ (k+1)]
    nlinarith
  have first := Nat.pow_le_pow_right (by decide : 0<4) a
  rw [pow_succ] at first
  change 2*4^(k+1).factorial ≤ 4^(k+2).factorial ∧ (4*4^(k+1).factorial)^(k+1) ≤ 4^(k+2).factorial
  refine ⟨by omega,?_⟩
  rw [mul_comm 4,←pow_succ,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) b

/-- With at most k denominator factors, every product strictly below two has a positive gap of at least the reciprocal of the displayed factorial power. -/
theorem few_factors_gap (k : ℕ) (S : Finset ℕ) (size : S.card ≤ k) (d : ℕ→ℕ)
    (pos : ∀p∈S,0<d p) (small : (∏p∈S,(1+1/(d p:ℚ))) < 2) :
    1 ≤ (4:ℚ)^(k+1).factorial*(2-∏p∈S,(1+1/(d p:ℚ))) := by
  induction k generalizing S with
  | zero =>
    have empty : S=∅ := card_eq_zero.mp (by omega)
    norm_num [empty]
  | succ k ih =>
    let B := 4^(k+1).factorial
    let C := 4^(k+2).factorial
    have bpos : 0<B := pow_pos (by decide) _
    obtain ⟨step,power⟩ := gap_constants k
    change 2*B ≤ C at step
    change (4*B)^(k+1) ≤ C at power
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp,largest⟩ := exists_max_image S d ne
      let Y := ∏q∈S.erase p,(1+1/(d q:ℚ))
      let X := ∏q∈S,(1+1/(d q:ℚ))
      have eq : X=(1+1/(d p:ℚ))*Y := (mul_prod_erase _ _ hp).symm
      change X < 2 at small
      have Ypos : 0 ≤ Y := prod_nonneg (fun _ _ => by positivity)
      have de : (0:ℚ)<d p := by exact_mod_cast pos p hp
      have yx : Y ≤ X := by rw [eq]; exact le_mul_of_one_le_left Ypos (by simp)
      have ysmall : Y<2 := lt_of_le_of_lt yx small
      have old := ih (S.erase p) (by rw [card_erase_of_mem hp]; omega)
        (fun q hq => pos q (mem_of_mem_erase hq)) ysmall
      change 1 ≤ (4:ℚ)^(k+1).factorial*(2-Y) at old
      have oldQ : 1 ≤ (B:ℚ)*(2-Y) := by simpa [B] using old
      have target : 1 ≤ (C:ℚ)*(2-X) := by
        by_cases large : 4*B ≤ d p
        · have boundary : 4*(B:ℚ) ≤ d p := by exact_mod_cast large
          have fourB : (0:ℚ) ≤ 2*B := by positivity
          have loss : (2*(B:ℚ)*Y)/(d p) ≤ 1 := by
            apply (div_le_one de).2
            nlinarith only [boundary,mul_le_mul_of_nonneg_left ysmall.le fourB]
          have loss' : 2*(B:ℚ)*(X-Y) ≤ 1 := by
            rw [eq]
            convert loss using 1
            ring
          have intermediate : 1 ≤ (2*(B:ℚ))*(2-X) := by nlinarith only [oldQ,loss']
          exact intermediate.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast step) (sub_nonneg.mpr small.le))
        · have all : ∀q∈S,d q ≤ 4*B := fun q hq => (largest q hq).trans (le_of_not_ge large)
          have limit : (∏q∈S,d q) ≤ C := calc
            _ ≤ ∏_q∈S,4*B := prod_le_prod' all
            _ = (4*B)^S.card := by simp
            _ ≤ (4*B)^(k+1) := Nat.pow_le_pow_right (by positivity) size
            _ ≤ C := power
          have raw := denominator_gap S d pos small
          exact raw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast limit) (sub_nonneg.mpr small.le))
      simpa [C,X] using target
    · have empty := not_nonempty_iff_eq_empty.mp ne
      rw [empty,prod_empty,show (2:ℚ)-1=1 by norm_num,mul_one]
      exact one_le_pow₀ (by norm_num)

/-- The Fermat index is bounded by the number of prime factors outside that Fermat number.
The bound holds regardless of the multiplicities in the Fermat number. -/
theorem exterior_count_bound {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : 2 ≤ s)
    (div : Nat.fermatNumber s ∣ n) :
    let k := (n.primeFactors\(Nat.fermatNumber s).primeFactors).card
    2^(s+1) ≤ (s+1)*4^(k+1).factorial ∧ s ≤ 4*(k+1).factorial := by
  classical
  intro k
  let T := (Nat.fermatNumber s).primeFactors
  let S := n.primeFactors\T
  let d (p : ℕ) := p^n.factorization p
  let g := 2-∏p∈S,(1+1/(p:ℚ)^n.factorization p)
  have extpos : ∀p∈S,0<d p := by
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
  obtain ⟨_,single,upper,_⟩ := fermat_gap hn hs div
  change ((2^(s+2):ℕ):ℚ)*g ≤ 2*(s+1) at upper
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1<Nat.fermatNumber s by have := Nat.two_lt_fermatNumber s; omega)
  have one := single p hp
  change 1 ≤ (p:ℚ)^n.factorization p*g at one
  have posg : 0<g := by
    by_contra! bad
    have zero := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ (p:ℚ)^n.factorization p by positivity) bad
    linarith
  have strict : (∏p∈S,(1+1/(d p:ℚ)))<2 := by simpa [g,d] using (sub_pos.mp posg)
  have gap := few_factors_gap k S le_rfl d extpos strict
  change 1 ≤ (4:ℚ)^(k+1).factorial*(2-∏p∈S,(1+1/(d p:ℚ))) at gap
  have lower : 1 ≤ ((4^(k+1).factorial:ℕ):ℚ)*g := by simpa [g,d] using gap
  have lo := mul_le_mul_of_nonneg_left lower (show (0:ℚ) ≤ (2^(s+2):ℕ) by positivity)
  have hi := mul_le_mul_of_nonneg_left upper (show (0:ℚ) ≤ (4^(k+1).factorial:ℕ) by positivity)
  have eq : ((2^(s+2):ℕ):ℚ) ≤ 2*((s+1)*(4^(k+1).factorial:ℕ)) := by
    push_cast at lo hi ⊢
    nlinarith only [lo,hi]
  have nat : 2^(s+2) ≤ 2*((s+1)*4^(k+1).factorial) := by exact_mod_cast eq
  rw [pow_succ 2 (s+1)] at nat
  have first : 2^(s+1) ≤ (s+1)*4^(k+1).factorial := by omega
  refine ⟨first,?_⟩
  have cap : s+1 ≤ 2^(s/2+1) := by
    have := Nat.lt_two_pow_self (n:=s/2)
    rw [pow_succ]
    omega
  have line := first.trans (Nat.mul_le_mul_right _ cap)
  rw [show 4^(k+1).factorial=2^(2*(k+1).factorial) by rw [pow_mul]; rfl,←pow_add] at line
  have ex : s+1 ≤ (s/2+1)+2*(k+1).factorial := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 line
  omega

/-- Only the outside prime-power blocks below the indicated threshold are needed in the index bound. -/
theorem small_exterior_count_bound {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : 2 ≤ s)
    (div : Nat.fermatNumber s ∣ n) :
    let m : ℕ := 2^(s+2)
    let T := (Nat.fermatNumber s).primeFactors
    let X := (n.primeFactors\T).filter fun p => p^n.factorization p  <  n.primeFactors.card*m
    2^(s+1) ≤ (s+2)*4^(X.card+1).factorial ∧ s ≤ 4*(X.card+1).factorial := by
  classical
  intro m T X
  let S := n.primeFactors\T
  let Y := S\X
  let d (p : ℕ) := p^n.factorization p
  let v (p : ℕ) := 1+1/(d p:ℚ)
  let A := ∏p∈S,v p
  let B := ∏p∈X,v p
  let J := ∏p∈Y,v p
  have XS : X⊆S := filter_subset ..
  have YN : Y⊆n.primeFactors := (sdiff_subset (t:=X)).trans (sdiff_subset (t:=T))
  have TN : T⊆n.primeFactors := Nat.primeFactors_mono div hn.2.ne'
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1  <  Nat.fermatNumber s by have := Nat.two_lt_fermatNumber s; omega)
  have cpos : 0 < n.primeFactors.card := card_pos.mpr ⟨p,TN hp⟩
  have mpos : 0 < m := pow_pos (by decide) _
  have dp {q : ℕ} (hq : q∈n.primeFactors) : 0 < d q := pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have cost : (m:ℚ)*(∑q∈Y,1/(d q:ℚ)) ≤ 1 := by
    rw [mul_sum]
    calc
      _ ≤ ∑_q∈Y,1/(n.primeFactors.card:ℚ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨qs,nx⟩ := mem_sdiff.mp hq
        have lo : n.primeFactors.card*m ≤ d q := le_of_not_gt (fun lt => nx (mem_filter.mpr ⟨qs,lt⟩))
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by exact_mod_cast dp (YN hq)) (by exact_mod_cast cpos)).2
        rw [one_mul,mul_comm]
        exact_mod_cast lo
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,mul_one_div]
        exact (div_le_one (by exact_mod_cast cpos)).2 (by exact_mod_cast card_le_card YN)
  obtain ⟨gp,single,linear,_⟩ := fermat_gap hn hs div
  have gapA : 0 ≤ 2-A := by simpa [A,v,d,S,T] using gp
  have smallA : A < 2 := by
    have z := single p hp
    have z' : 1 ≤ (d p:ℚ)*(2-A) := by simpa [A,v,d,S,T] using z
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ d p by positivity) (sub_nonpos.mpr bad)
    linarith
  have base : (m:ℚ)*(2-A) ≤ 2*(s+1) := by simpa [A,v,d,S,T,m] using linear
  have B0 : 0 ≤ B := prod_nonneg (fun _ _ => by dsimp [v]; positivity)
  have J1 : 1 ≤ J := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have eq : J*B=A := prod_sdiff XS
  have smallB : B < 2 := lt_of_le_of_lt (eq ▸ le_mul_of_one_le_left B0 J1) smallA
  have tail := product_sum_bound Y (fun q => 1/(d q:ℚ)) (fun _ _ => by positivity)
  change J-1 ≤ J*(∑q∈Y,1/(d q:ℚ)) at tail
  have lin := mul_le_mul_of_nonneg_right tail B0
  have loss : A-B ≤ 2*(∑q∈Y,1/(d q:ℚ)) := by
    have S0 : (0:ℚ) ≤ ∑q∈Y,1/(d q:ℚ) := sum_nonneg (fun _ _ => by positivity)
    have right := mul_le_mul_of_nonneg_right smallA.le S0
    rw [sub_mul,eq,one_mul,mul_right_comm J,eq] at lin
    exact lin.trans right
  have m0 : (0:ℚ) ≤ m := by positivity
  have bound : (m:ℚ)*(2-B) ≤ 2*(s+2) := by
    nlinarith only [base,cost,mul_le_mul_of_nonneg_left loss m0]
  have fgap := few_factors_gap X.card X le_rfl d (fun q hq => dp ((mem_sdiff.mp (XS hq)).1)) smallB
  change 1 ≤ (4:ℚ)^(X.card+1).factorial*(2-B) at fgap
  let F := (X.card+1).factorial
  have lo := mul_le_mul_of_nonneg_left fgap m0
  have hi := mul_le_mul_of_nonneg_left bound (show (0:ℚ) ≤ 4^F by positivity)
  have numeric : (m:ℚ) ≤ 2*((s:ℚ)+2)*4^F := by
    change (m:ℚ)*1 ≤ (m:ℚ)*(4^F*(2-B)) at lo
    nlinarith only [lo,hi]
  have nat : m ≤ 2*(s+2)*4^F := by exact_mod_cast numeric
  change 2^(s+2) ≤ _ at nat
  rw [pow_succ 2 (s+1)] at nat
  have first : 2^(s+1) ≤ (s+2)*4^F := by nlinarith only [nat]
  refine ⟨first,?_⟩
  change s ≤ 4*F
  by_cases high : 4 ≤ s
  · have grow (t : ℕ) (ht : 2 ≤ t) : t+2 ≤ 2^t := by
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [pow_succ]; omega
    have cap : s+2 ≤ 2^(s/2+1) := by
      have := grow (s/2) (by omega)
      rw [pow_succ]
      omega
    have line := first.trans (Nat.mul_le_mul_right _ cap)
    rw [show 4^F=2^(2*F) by rw [pow_mul]; rfl,←pow_add] at line
    have ex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 line
    omega
  · have fpos : 0 < F := Nat.factorial_pos _
    omega

/-- A positive lower bound for the complementary gap when a Fermat prime occurs simply in n. -/
def H1 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2^(padicValNat 2 n)+1 ∣ n/2^(padicValNat 2 n) →
    let s := (n.factorization 2).factorization 2
    let T := (Nat.fermatNumber s).primeFactors
    let g := 2-∏p∈n.primeFactors\T,(1+1/(p:ℚ)^n.factorization p)
    4 ≤ (n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)).card →
    ¬Squarefree (Nat.fermatNumber s) → 2 ≤ s →
    (∃p∈T,n.factorization p=1) → 1 ≤ (D:ℚ)*g

/-- A lower bound allowing the gap to shrink with the excess prime powers on an entirely repeated block. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2^(padicValNat 2 n)+1 ∣ n/2^(padicValNat 2 n) →
    let s := (n.factorization 2).factorization 2
    let T := (Nat.fermatNumber s).primeFactors
    let g := 2-∏p∈n.primeFactors\T,(1+1/(p:ℚ)^n.factorization p)
    4 ≤ (n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)).card →
    ¬Squarefree (Nat.fermatNumber s) → 2 ≤ s →
    (∀p∈T,2 ≤ n.factorization p) → ∀p∈T,1 ≤ (D:ℚ)*(p:ℚ)^(n.factorization p-2)*g

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨D₁,uniform₁⟩ ⟨D₂,uniform₂⟩
  refine ⟨max 4 (max (2*D₁+2) (4*D₂)),?_⟩
  intro n hn pos seed a s F card nonsq
  by_cases low : s<4
  · omega
  have high : 2 ≤ s := by omega
  let T := (Nat.fermatNumber s).primeFactors
  let m : ℕ := 2^(s+2)
  let b (p : ℕ) := (p:ℚ)^n.factorization p
  let g := 2-∏p∈n.primeFactors\T,(1+1/b p)
  have div : Nat.fermatNumber s ∣ n := seed_subset pos seed
  obtain ⟨gp,_,linear,quadratic⟩ := fermat_gap hn high div
  change (m:ℚ)*g ≤ 2*(s+1) at linear
  change ∀M : ℕ,(∀p∈T,M*p^2 ≤ p^n.factorization p) → (m:ℚ)^2*M*g ≤ 4 at quadratic
  have m0 : (0:ℚ) ≤ m := by positivity
  have stride : 2^s ≤ m := Nat.pow_le_pow_right (by decide) (show s ≤ s+2 by omega)
  by_cases simple : ∃p∈T,n.factorization p=1
  · have h : 1 ≤ (D₁:ℚ)*g := uniform₁ n hn pos seed card nonsq high simple
    have lower := mul_le_mul_of_nonneg_left h m0
    have upper := mul_le_mul_of_nonneg_left linear (show (0:ℚ) ≤ D₁ by positivity)
    have numeric : (m:ℚ) ≤ 2*D₁*(s+1) := by nlinarith only [lower,upper]
    have nat : m ≤ 2*D₁*(s+1) := by exact_mod_cast numeric
    have sq := square_below_pow (show 4 ≤ s by omega)
    by_contra! too
    have margin : 2*D₁+2 ≤ s := by omega
    have t := Nat.mul_le_mul_right (s+1) margin
    nlinarith
  · have sub : T⊆n.primeFactors := Nat.primeFactors_mono div hn.2.ne'
    have repeated : ∀p∈T,2 ≤ n.factorization p := by
      intro p hp
      have ep := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (sub hp))
      have notone : n.factorization p≠1 := fun e => simple ⟨p,hp,e⟩
      omega
    let f (p : ℕ) := p^(n.factorization p-2)
    have existsT : T.Nonempty := Nat.nonempty_primeFactors.mpr (by have := Nat.two_lt_fermatNumber s; omega)
    obtain ⟨p,hp,minimal⟩ := exists_min_image T f existsT
    have bot := uniform₂ n hn pos seed card nonsq high repeated p hp
    change 1 ≤ (D₂:ℚ)*(p:ℚ)^(n.factorization p-2)*g at bot
    have lower : 1 ≤ (D₂:ℚ)*(f p:ℚ)*g := by simpa [f] using bot
    have upper := quadratic (f p) (by
      intro q hq
      calc
        _ ≤ f q*q^2 := Nat.mul_le_mul_right _ (minimal q hq)
        _ = _ := by dsimp [f]; rw [←pow_add,Nat.sub_add_cancel (repeated q hq)])
    have lo := mul_le_mul_of_nonneg_left lower (sq_nonneg (m:ℚ))
    have hi := mul_le_mul_of_nonneg_left upper (show (0:ℚ) ≤ D₂ by positivity)
    have numeric : (m:ℚ)^2 ≤ 4*D₂ := by nlinarith only [lo,hi]
    have nat : m^2 ≤ 4*D₂ := by exact_mod_cast numeric
    have ssmall := Nat.lt_two_pow_self (n:=s)
    have msmall : m ≤ m^2 := by simpa [pow_two] using Nat.le_mul_self m
    omega

/-- In the reverse direction the bounded index gives the explicit choices F_K and F_K squared. -/
theorem gaps_of_bound (given : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2) : H1 ∧ H2 := by
  obtain ⟨K,bound⟩ := given
  constructor
  · refine ⟨Nat.fermatNumber K,?_⟩
    intro n hn pos seed s T g card nonsq high simple
    obtain ⟨p,hp,ep⟩ := simple
    have div : Nat.fermatNumber s ∣ n := seed_subset pos seed
    obtain ⟨gp,point,_,_⟩ := fermat_gap hn high div
    change 0 ≤ g at gp
    have pp := point p hp
    change 1 ≤ (p:ℚ)^n.factorization p*g at pp
    rw [ep,pow_one] at pp
    have sK := bound n hn pos seed card nonsq
    have pF := Nat.le_of_dvd (show 0 < Nat.fermatNumber s by have := Nat.two_lt_fermatNumber s; omega)
      (Nat.dvd_of_mem_primeFactors hp)
    have pK : p ≤ Nat.fermatNumber K := pF.trans (Nat.fermatNumber_mono sK)
    exact pp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast pK) gp)
  · refine ⟨(Nat.fermatNumber K)^2,?_⟩
    intro n hn pos seed s T g card nonsq high repeated p hp
    have div : Nat.fermatNumber s ∣ n := seed_subset pos seed
    obtain ⟨gp,point,_,_⟩ := fermat_gap hn high div
    change 0 ≤ g at gp
    have pp := point p hp
    change 1 ≤ (p:ℚ)^n.factorization p*g at pp
    have sK := bound n hn pos seed card nonsq
    have pF := Nat.le_of_dvd (show 0 < Nat.fermatNumber s by have := Nat.two_lt_fermatNumber s; omega)
      (Nat.dvd_of_mem_primeFactors hp)
    have pK : p ≤ Nat.fermatNumber K := pF.trans (Nat.fermatNumber_mono sK)
    have e := repeated p hp
    have eq : n.factorization p=2+(n.factorization p-2) := by omega
    conv_rhs at pp => lhs; rw [eq,pow_add]
    apply pp.trans
    gcongr
    exact_mod_cast Nat.pow_le_pow_left pK 2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2
