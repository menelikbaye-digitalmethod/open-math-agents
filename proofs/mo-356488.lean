import OMAStatements.S_mo_356488

/-!
The divisor-sum parity observation is due to Servaes and mathlove, in
Mathematics Stack Exchange answers 3590706 and 3595917. The two square
thresholds lead to partial sums on the same blocks of the silver ratio.
-/

namespace RemainderSigns

open Finset OMA.S_mo_356488

private noncomputable def α : ℝ := Real.sqrt 2 - 1

private lemma alpha_bounds : 0 < α ∧ α < 1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have z := Real.sqrt_nonneg (2:ℝ)
  dsimp [α]
  constructor <;> nlinarith

private lemma reciprocal : (2+α)*α=1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  dsimp [α]
  nlinarith

private noncomputable def f (n : ℕ) : ℕ := ⌊α * n⌋₊
private noncomputable def B (n : ℕ) : ℕ := 2*n+f n

private lemma floor_bounds (n : ℕ) : (f n : ℝ) ≤ α*n ∧ α*n < f n+1 :=
  ⟨Nat.floor_le (mul_nonneg alpha_bounds.1.le (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩

private lemma floor_strict {n : ℕ} (hn : 0<n) : (f n : ℝ) < α*n := by
  have irr : Irrational α := by simpa [α] using irrational_sqrt_two.sub_natCast 1
  exact (floor_bounds n).1.lt_of_ne ((irr.mul_natCast hn.ne').ne_nat (f n)).symm

private lemma fzero : f 0 = 0 := by simp [f]
private lemma bzero : B 0 = 0 := by simp [B,fzero]

private lemma fsmaller {n : ℕ} (hn : 0<n) : f n < n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have := (floor_bounds n).1
  have h := mul_lt_mul_of_pos_right (show α<1 by linarith [alpha_bounds.2]) hn'
  exact_mod_cast (show (f n:ℝ)<n by linarith)

private lemma fstep (n : ℕ) : f (n+1) = f n ∨ f (n+1) = f n+1 := by
  have a := floor_bounds n
  have b := floor_bounds (n+1)
  push_cast at b
  have x : (f n:ℝ) < f (n+1)+1 := by linarith [alpha_bounds.1]
  have y : (f (n+1):ℝ) < f n+2 := by linarith [alpha_bounds.2]
  have x' : f n < f (n+1)+1 := by exact_mod_cast x
  have y' : f (n+1) < f n+2 := by exact_mod_cast y
  omega

private lemma Binv {k n : ℕ} (hk : 0<k) : k ≤ f n ↔ B k < n := by
  by_cases hz : n=0
  · simp [hz,fzero,Nat.not_le_of_gt hk]
  have npos : 0<n := Nat.pos_of_ne_zero hz
  have bk : (B k:ℝ) ≤ (2+α)*k ∧ (2+α)*k < B k+1 := by
    dsimp only [B]
    push_cast
    constructor <;> linarith [floor_bounds k]
  have pos : 0<2+α := by linarith [alpha_bounds.1]
  have cancel (x : ℝ) : (2+α)*(α*x)=x := by rw [←mul_assoc,reciprocal,one_mul]
  constructor
  · intro h
    have lt : (k:ℝ) < α*n := lt_of_le_of_lt (by exact_mod_cast h) (floor_strict npos)
    have z := mul_lt_mul_of_pos_left lt pos
    rw [cancel] at z
    exact_mod_cast lt_of_le_of_lt bk.1 z
  · intro h
    have h' : (B k:ℝ)+1 ≤ n := by exact_mod_cast h
    have z : (2+α)*(k:ℝ) < (2+α)*(α*n) := by rw [cancel]; linarith [bk.2]
    have z' := (mul_lt_mul_iff_right₀ pos).mp z
    apply Nat.le_floor
    exact z'.le

private def sign (n : ℕ) : ℤ := if n%2=0 then 1 else -1

private lemma sign_succ (n : ℕ) : sign (n+1) = -sign n := by
  unfold sign
  split_ifs <;> omega

private lemma sign_B (n : ℕ) : sign (B n) = sign (f n) := by
  simp [B,sign]

private noncomputable def F : ℕ → ℤ
  | 0 => 0
  | n+1 => F n + sign (f (n+1))

private lemma in_block {n t : ℕ} (lo : B t < n) (hi : n ≤ B (t+1)) : f n = t := by
  have upper := mt (Binv (k:=t+1) (n:=n) (by omega)).mp (Nat.not_lt.mpr hi)
  by_cases h : 0<t
  · have lower := (Binv h).mpr lo
    omega
  · omega

private lemma current_block {n : ℕ} (hn : 0<n) : B (f n)<n ∧ n≤B (f n+1) := by
  constructor
  · by_cases h : f n = 0
    · simpa [h,bzero] using hn
    · exact (Binv (Nat.pos_of_ne_zero h)).mp le_rfl
  · exact Nat.le_of_not_gt (mt (Binv (k:=f n+1) (n:=n) (by omega)).mpr (by omega))

private lemma block_partial (t d : ℕ) (hd : B t+d ≤ B (t+1)) :
    F (B t+d) = F (B t)+(d:ℤ)*sign t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show B t+(d+1)=B t+d+1 by omega, F, ih (by omega),
      in_block (show B t<B t+d+1 by omega) (by simpa [Nat.add_assoc] using hd)]
    push_cast
    ring

private lemma crossed {m : ℕ} (h : f (m+1)=f m+1) : B (f (m+1))=m := by
  have pos : 0<f (m+1) := by omega
  have low := (Binv (n:=m+1) pos).mp le_rfl
  have high := mt (Binv (n:=m) pos).mpr (show ¬f (m+1) ≤ f m by omega)
  omega

private lemma block_closed (m : ℕ) : F (B m)=1-sign m+F (f m) := by
  induction m with
  | zero => simp [bzero,fzero,F,sign]
  | succ m ih =>
    rcases fstep m with same|inc
    · have b : B (m+1)=B m+2 := by unfold B; omega
      rw [b, block_partial m 2 (by omega), ih, same, sign_succ]
      ring
    · have b : B (m+1)=B m+3 := by unfold B; omega
      have eqn : sign m=sign (f (f (m+1))) := by
        rw [← sign_B (f (m+1)), crossed inc]
      rw [b, block_partial m 3 (by omega), ih, sign_succ, inc, F]
      rw [inc] at eqn
      rw [←eqn]
      push_cast
      ring
private lemma f_le (n : ℕ) : f n ≤ n := by
  by_cases h : n=0
  · simp [h,fzero]
  · exact (fsmaller (Nat.pos_of_ne_zero h)).le

private lemma F_even {n : ℕ} (hn : 0<n) (he : f n%2=0) :
    F n = F (f (f n)) + ((n-B (f n):ℕ):ℤ) := by
  obtain ⟨lo,hi⟩ := current_block hn
  have e := block_partial (f n) (n-B (f n)) (by omega)
  rw [show B (f n)+(n-B (f n))=n by omega,block_closed] at e
  simpa [sign,he] using e

private lemma F_odd {n : ℕ} (hn : 0<n) (ho : f n%2≠0) :
    F n = F (f (f n+1)) + ((B (f n+1)-n:ℕ):ℤ) := by
  let t := f n
  obtain ⟨lo,hi⟩ : B t<n ∧ n≤B (t+1) := current_block hn
  have a := block_partial t (n-B t) (by omega)
  have b := block_partial t (B (t+1)-B t) (by omega)
  rw [show B t+(n-B t)=n by omega] at a
  rw [show B t+(B (t+1)-B t)=B (t+1) by omega,block_closed (t+1),sign_succ] at b
  have hs : sign t = -1 := if_neg ho
  rw [hs] at a b
  have d : (B (t+1)-B t) = (n-B t)+(B (t+1)-n) := by omega
  rw [d, Nat.cast_add] at b
  change F n = F (f (t+1)) + _
  linarith only [a,b]

private lemma F_nonneg (n : ℕ) : 0 ≤ F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,F]
    have pos := Nat.pos_of_ne_zero hn
    have small := fsmaller pos
    by_cases he : f n%2=0
    · rw [F_even pos he]
      exact add_nonneg (ih _ (lt_of_le_of_lt (f_le _) small)) (Int.natCast_nonneg _)
    · rw [F_odd pos he]
      exact add_nonneg (ih _ (lt_of_lt_of_le (fsmaller (Nat.succ_pos _)) (by omega)))
        (Int.natCast_nonneg _)

private lemma F_even_pos {n : ℕ} (hn : 0<n) (he : f n%2=0) : 0<F n := by
  rw [F_even hn he]
  have lo := (current_block hn).1
  exact add_pos_of_nonneg_of_pos (F_nonneg _) (by exact_mod_cast (show 0<n-B (f n) by omega))

private lemma zero_block {n : ℕ} (hn : 0<n) (h0 : F n=0) :
    ∃ u : ℕ, 0<u ∧ n=B (2*u) ∧ F (f (2*u))=0 ∧ f (2*u)<n := by
  have odd : f n%2≠0 := fun e => (F_even_pos hn e).ne' h0
  have e := F_odd hn odd
  have a := F_nonneg (f (f n+1))
  have d : ((B (f n+1)-n:ℕ):ℤ)=0 := by omega
  have zero : F (f (f n+1))=0 := by omega
  have hi := (current_block hn).2
  have nb : n=B (f n+1) := by omega
  let u := (f n+1)/2
  have hu : 2*u=f n+1 := by dsimp [u]; omega
  refine ⟨u,by dsimp [u]; omega,by simpa [hu] using nb,by simpa [hu] using zero,?_⟩
  rw [hu]
  have h := fsmaller hn
  exact lt_of_lt_of_le (fsmaller (Nat.succ_pos _)) (by omega)

private lemma zero_four (n : ℕ) (h : F n=0) : n%4=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simp [hz]
    obtain ⟨u,_,eqn,z,lt⟩ := zero_block (Nat.pos_of_ne_zero hz) h
    have prev := ih _ lt z
    unfold B at eqn
    omega

private lemma positive_pair {A D : ℕ} (pos : 0<A)
    (lo : (1+α)*(A:ℝ) < D+1) (hi : (D:ℝ) < (1+α)*(A+1)) :
    0 < F A + F D := by
  have p := F_nonneg A
  have q := F_nonneg D
  by_contra! fail
  have za : F A=0 := by omega
  have zd : F D=0 := by omega
  obtain ⟨u,hu,eqn,zh,_⟩ := zero_block pos za
  let h := f (2*u)
  let e : ℝ := α*(2*u)-(h:ℝ)
  have he : 0<e := by
    have g := floor_strict (show 0<2*u by omega)
    push_cast at g
    exact sub_pos.mpr g
  have he' : e<1 := by
    have g := (floor_bounds (2*u)).2
    push_cast at g
    dsimp [e,h]
    linarith
  have eprod : α*e<1 := by
    have g:=mul_lt_mul_of_pos_left he' alpha_bounds.1
    linarith [alpha_bounds.2]
  have epos := mul_pos alpha_bounds.1 he
  have ca : (A:ℝ)=(2+α)*(2*u)-e := by
    rw [eqn]
    unfold B
    dsimp only [e,h]
    push_cast
    ring
  have ca' : α*(A:ℝ) = 2*u-α*e := by
    rw [ca]
    linear_combination (2*(u:ℝ))*reciprocal
  have vlow : (A:ℝ)+2*u < D+2 := by linarith only [lo,ca',eprod]
  have vhigh : (D:ℝ) < A+2*u+2 := by linarith [hi,ca',epos,alpha_bounds.2]
  have a1 : A+2*u < D+2 := by exact_mod_cast vlow
  have a2 : D<A+2*u+2 := by exact_mod_cast vhigh
  have zA := zero_four A za
  have zD := zero_four D zd
  have zH : h%4=0 := zero_four h zh
  have middle : D=A+2*u := by omega
  have mix : α*(D:ℝ)=(2*u+h)+(1-α)*e := by
    rw [middle]
    push_cast
    have eh : α*(2*u)= (h:ℝ)+e := by dsimp [e]; ring
    linarith only [ca',eh]
  have small : (1-α)*e<1 := by nlinarith only [he',epos]
  have nonneg : 0≤(1-α)*e := mul_nonneg (by linarith [alpha_bounds.2]) he.le
  have digit : f D=2*u+h := by
    unfold f
    apply (Nat.floor_eq_iff (mul_nonneg alpha_bounds.1.le (Nat.cast_nonneg _))).mpr
    push_cast
    constructor <;> linarith only [mix,nonneg,small]
  have dp : 0<D := by omega
  exact (F_even_pos dp (by rw [digit]; omega)).ne' zd

private lemma F_gain (k : ℕ) : ∃ n, F n=F k+2 := by
  have hstep : B k+2≤B (k+1) := by
    have step:=fstep k
    unfold B
    omega
  obtain ⟨t,lo,hi,odd⟩ : ∃ t, B k<t ∧ t≤B (k+1) ∧ t%2≠0 := by
    by_cases h : (B k+1)%2=0
    · exact ⟨B k+2,by omega,hstep,by omega⟩
    · exact ⟨B k+1,by omega,by omega,h⟩
  have e := in_block lo hi
  refine ⟨B t,?_⟩
  rw [block_closed,e,show sign t = -1 from if_neg odd]
  ring

private lemma F_large (j : ℕ) : ∃ n : ℕ, (j:ℤ)≤F n := by
  induction j with
  | zero => exact ⟨0,by simp [F]⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn⟩ := F_gain k
    exact ⟨n,by push_cast; omega⟩

private lemma sqrt_double (k : ℕ) : (2*k^2).sqrt = k+f k := by
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  push_cast
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg k)]
  rw [show Real.sqrt 2*(k:ℝ)=α*k+k by dsimp [α]; ring]
  rw [Nat.floor_add_natCast (mul_nonneg alpha_bounds.1.le (Nat.cast_nonneg _))]
  exact Nat.add_comm _ _

private lemma square_ne_double {k : ℕ} (hk : 0<k) (q : ℕ) : q^2 ≠ 2*k^2 := by
  intro eqn
  have a : (q:ℝ)^2 = 2*(k:ℝ)^2 := by exact_mod_cast eqn
  have b : (Real.sqrt 2*(k:ℝ))^2 = 2*(k:ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have pos : 0≤Real.sqrt 2*(k:ℝ) := by positivity
  have e : Real.sqrt 2*(k:ℝ) = q := by
    exact le_antisymm ((sq_le_sq₀ pos (Nat.cast_nonneg _)).mp (by linarith))
      ((sq_le_sq₀ (Nat.cast_nonneg _) pos).mp (by linarith))
  exact (irrational_sqrt_two.mul_natCast hk.ne').ne_nat q e

private lemma root_cut (n d k : ℕ) (hd : 0<d) :
    k≤(n/d).sqrt ↔ d*k^2≤n := by
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le hd,mul_comm]

private lemma root_step (m d : ℕ) (hd : 0<d) :
    ((m+1)/d).sqrt=(m/d).sqrt ∨
    (((m+1)/d).sqrt=(m/d).sqrt+1 ∧ m+1=d*((m/d).sqrt+1)^2) := by
  let r:=(m/d).sqrt
  let u:=((m+1)/d).sqrt
  have mon : r≤u := Nat.sqrt_le_sqrt (Nat.div_le_div_right (by omega))
  by_cases same : u=r
  · exact Or.inl same
  have h : r+1≤u := by omega
  have hi := (root_cut (m+1) d (r+1) hd).mp h
  have low := mt (root_cut m d (r+1) hd).mpr (show ¬r+1≤(m/d).sqrt by change ¬r+1≤r; omega)
  have eqn : m+1=d*(r+1)^2 := by omega
  have eqr : u=r+1 := by
    dsimp only [u]
    rw [eqn,Nat.mul_div_cancel_left _ hd,Nat.sqrt_eq']
  exact Or.inr ⟨eqr,eqn⟩

private def W (m : ℕ) : ℤ :=
  if m%8=1 ∨ m%8=7 then -1 else if m%8=3 ∨ m%8=5 then 1 else 0

private lemma W_small (m : ℕ) : -1≤W m ∧ W m≤1 := by
  unfold W
  split_ifs <;> omega

private lemma W_odd_square {m k : ℕ} (hm : m+1=(2*k+1)^2) : W m=0 := by
  have mod8 : (2*k+1)%8=1 ∨ (2*k+1)%8=3 ∨ (2*k+1)%8=5 ∨ (2*k+1)%8=7 := by omega
  have x : (m+1)%8=1 := by
    rw [hm,Nat.pow_mod]
    rcases mod8 with a|a|a|a <;> norm_num [a]
  have z : m%8=0 := by omega
  simp [W,z]

private lemma W_four_square {m k : ℕ} (hm : m+1=(2*k)^2) : W m= -sign k := by
  have h : m+1=4*(k*k) := by rw [hm]; ring
  have parity : (k*k)%2=k%2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;> norm_num [e]
  unfold W sign
  split_ifs <;> omega

private lemma W_two_square {m k : ℕ} (hm : m+1=2*k^2) : W m= -1 := by
  have hn : k^2%4=0 ∨ k^2%4=1 := by
    rw [Nat.pow_mod]
    have b := Nat.mod_lt k (by decide : 0<4)
    interval_cases e : k%4 <;> norm_num
  unfold W
  split_ifs <;> omega

private lemma square_gain (m : ℕ) :
    2*(F ((m+1).sqrt/2)-F (m.sqrt/2) + (F (((m+1)/2).sqrt)-F ((m/2).sqrt))) =
      (sign (m.sqrt+(m/2).sqrt)-sign ((m+1).sqrt+((m+1)/2).sqrt))*W m := by
  have first : (m+1).sqrt=m.sqrt ∨ ((m+1).sqrt=m.sqrt+1 ∧ m+1=(m.sqrt+1)^2) := by
    simpa using root_step m 1 (by decide)
  have second := root_step m 2 (by decide)
  rcases first with fixed|⟨rise,sq⟩
  · rcases second with same|⟨up,twice⟩
    · simp [fixed,same]
    · let k:=(m/2).sqrt+1
      have sq2 : m+1=2*k^2 := twice
      have rk : m.sqrt=k+f k := by rw [←fixed,sq2,sqrt_double]
      have e : sign (m.sqrt+(m/2).sqrt) = -sign (f k) := by
        dsimp only [k] at rk ⊢
        unfold sign
        split_ifs <;> omega
      have flip : sign ((m+1).sqrt+((m+1)/2).sqrt) = -sign (m.sqrt+(m/2).sqrt) := by
        rw [fixed,up,←Nat.add_assoc,sign_succ]
      rw [up, fixed, sub_self, zero_add, F, W_two_square sq2]
      dsimp only [k] at e
      rw [←Nat.add_assoc, sign_succ,e]
      ring
  · have same : ((m+1)/2).sqrt=(m/2).sqrt := by
      rcases second with h|⟨_,twice⟩
      · exact h
      · exact False.elim ((square_ne_double (Nat.succ_pos _) _) (sq.symm.trans twice))
    rcases Nat.mod_two_eq_zero_or_one (m.sqrt+1) with even|odd
    · let k:=(m.sqrt+1)/2
      have twice : m.sqrt+1=2*k := by dsimp [k]; omega
      have event : m+1=(2*k)^2 := by simpa [←twice] using sq
      have dk : (m/2).sqrt=k+f k := by
        rw [←same, event, show (2*k)^2/2=2*k^2 by
          rw [show (2*k)^2=2*(2*k^2) by ring,Nat.mul_div_cancel_left _ (by decide)], sqrt_double]
      have ka : m.sqrt/2+1=k := by omega
      have before : sign (m.sqrt+(m/2).sqrt)*W m=sign (f k) := by
        rw [W_four_square event]
        unfold sign
        split_ifs <;> omega
      have flip : sign ((m+1).sqrt+((m+1)/2).sqrt) = -sign (m.sqrt+(m/2).sqrt) := by
        rw [rise,same,show m.sqrt+1+(m/2).sqrt=(m.sqrt+(m/2).sqrt)+1 by omega,sign_succ]
      rw [flip,same,sub_self,add_zero,rise,show (m.sqrt+1)/2=m.sqrt/2+1 by omega,F]
      rw [ka]
      linarith only [before]
    · let k:=m.sqrt/2
      have next : m.sqrt+1=2*k+1 := by dsimp [k]; omega
      have event : m+1=(2*k+1)^2 := by simpa [←next] using sq
      rw [W_odd_square event,rise,same,show (m.sqrt+1)/2=m.sqrt/2 by omega]
      ring

private def oddPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1%2=1 ∧ p.1*p.2≤n

private lemma mem_pairs {n x y : ℕ} :
    (x,y) ∈ oddPairs n ↔ 0<x ∧ 0<y ∧ x%2=1 ∧ x*y≤n := by
  simp only [oddPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,hy,_⟩,h1,h2⟩
    exact ⟨hx,hy,h1,h2⟩
  · rintro ⟨hx,hy,h1,h2⟩
    have tx : x≤x*y := Nat.le_mul_of_pos_right _ hy
    have ty : y≤x*y := Nat.le_mul_of_pos_left _ hx
    exact ⟨⟨⟨hx,tx.trans h2⟩,hy,ty.trans h2⟩,h1,h2⟩

private def bothOdd (n : ℕ) : Finset (ℕ × ℕ) := (oddPairs n).filter fun p => p.2%2=1
private def secondEven (n : ℕ) : Finset (ℕ × ℕ) := (oddPairs n).filter fun p => ¬p.2%2=1

private lemma even_pairs (n : ℕ) : (secondEven n).card = (oddPairs (n/2)).card := by
  apply card_nbij' (fun p => (p.1,p.2/2)) (fun p => (p.1,2*p.2))
  · rintro ⟨x,y⟩ h
    simp [secondEven,mem_pairs] at h
    change (x,y/2) ∈ oddPairs (n/2)
    rw [mem_pairs]
    have even : y=2*(y/2) := by omega
    have bound : 2*(x*(y/2)) ≤ n := by calc
      _ = x*(2*(y/2)) := by ring
      _ = x*y := by rw [←even]
      _ ≤ n := h.1.2.2.2
    exact ⟨h.1.1,by omega,h.1.2.2.1,by omega⟩
  · rintro ⟨x,y⟩ h
    change (x,y) ∈ oddPairs (n/2) at h
    rw [mem_pairs] at h
    change (x,2*y) ∈ secondEven n
    simp only [secondEven,mem_filter,mem_pairs, Nat.mul_mod_right, Nat.zero_ne_one, not_false_eq_true,and_true]
    have bound : 2*(x*y)≤n := by omega
    exact ⟨h.1,by omega,h.2.2.1,by nlinarith only [bound]⟩
  · rintro ⟨x,y⟩ h
    change (x,y) ∈ secondEven n at h
    simp [secondEven,mem_pairs] at h
    change (x,2*(y/2))=(x,y)
    congr 1
    omega
  · rintro ⟨x,y⟩ _
    simp

private lemma odd_card (n : ℕ) :
    (bothOdd n).card % 2 = ((n.sqrt+1)/2)%2 := by
  let s := bothOdd n
  let off := s.filter fun p => p.1 ≠ p.2
  let diag := s.filter fun p => ¬p.1 ≠ p.2
  let below := off.filter fun p => p.1<p.2
  let above := off.filter fun p => ¬p.1<p.2
  have first : off.card+diag.card=s.card := card_filter_add_card_filter_not ..
  have second : below.card+above.card=off.card := card_filter_add_card_filter_not ..
  have flip : below.card=above.card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ below at h
      change (y,x) ∈ above
      simp only [below,above,off,s,bothOdd,mem_filter,mem_pairs] at h ⊢
      grind [Nat.mul_comm]
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ above at h
      change (y,x) ∈ below
      simp only [below,above,off,s,bothOdd,mem_filter,mem_pairs] at h ⊢
      grind [Nat.mul_comm]
    · intro p _; exact Prod.swap_swap _
    · intro p _; exact Prod.swap_swap _
  have diag_eq : diag.card=(range ((n.sqrt+1)/2)).card := by
    apply card_nbij' (fun p => p.1/2) (fun k => (2*k+1,2*k+1))
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ diag at h
      simp only [diag,s,bothOdd,mem_filter,mem_pairs,not_not] at h
      change x/2 ∈ range _
      rw [mem_range]
      have xy : x=y := h.2
      have sq : x*x≤n := by simpa [←xy] using h.1.1.2.2.2
      have := Nat.le_sqrt.mpr sq
      omega
    · intro k hk
      change k ∈ range _ at hk
      rw [mem_range] at hk
      change (2*k+1,2*k+1) ∈ diag
      simp only [diag,s,bothOdd,mem_filter,mem_pairs,not_not]
      have sq := Nat.le_sqrt.mp (show 2*k+1 ≤ n.sqrt by omega)
      exact ⟨⟨⟨by omega,by omega,by omega,sq⟩,by omega⟩,trivial⟩
    · rintro ⟨x,y⟩ h
      change (x,y) ∈ diag at h
      simp only [diag,s,bothOdd,mem_filter,mem_pairs,not_not] at h
      change (2*(x/2)+1,2*(x/2)+1)=(x,y)
      congr 1 <;> omega
    · intro k _
      change (2*k+1)/2=k
      omega
  rw [card_range] at diag_eq
  change s.card%2=_
  omega

private lemma sqrt_quarter (n : ℕ) : (n/2/2).sqrt = n.sqrt/2 := by
  apply Nat.le_antisymm
  · have p:=Nat.sqrt_le (n/2/2)
    have p' : (2*(n/2/2).sqrt)*(2*(n/2/2).sqrt) ≤ n := by
      have q : 4*((n/2/2).sqrt*(n/2/2).sqrt) ≤ n := by omega
      nlinarith only [q]
    have := Nat.le_sqrt.mpr p'
    omega
  · apply Nat.le_sqrt.mpr
    have p := Nat.sqrt_le n
    have h : 2*(n.sqrt/2) ≤ n.sqrt := by omega
    have z := Nat.mul_le_mul h h
    have h' : 4*((n.sqrt/2)*(n.sqrt/2))≤n := by nlinarith only [p,z]
    omega

private lemma pairs_parity (n : ℕ) :
    (oddPairs n).card%2 = (n.sqrt + (n/2).sqrt)%2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; decide
    have small : n/2<n := by omega
    have part : (bothOdd n).card+(secondEven n).card=(oddPairs n).card :=
      card_filter_add_card_filter_not ..
    rw [even_pairs] at part
    have smaller := ih _ small
    rw [sqrt_quarter] at smaller
    have odd := odd_card n
    omega

private lemma pairs_sum (n : ℕ) :
    (oddPairs n).card = ∑ i ∈ Icc 1 n, if i%2=1 then n/i else 0 := by
  unfold oddPairs
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_boole]
  by_cases h : i%2=1
  · rw [if_pos h]
    have pos := (mem_Icc.mp hi).1
    have seteq : (Icc 1 n).filter (fun j => i%2=1 ∧ i*j≤n) = Icc 1 (n/i) := by
      ext j
      simp only [mem_filter,mem_Icc,h,true_and]
      constructor
      · rintro ⟨⟨a,_⟩,b⟩
        exact ⟨a,(Nat.le_div_iff_mul_le pos).mpr (by simpa [mul_comm] using b)⟩
      · rintro ⟨a,b⟩
        exact ⟨⟨a,b.trans (Nat.div_le_self ..)⟩,by simpa [mul_comm] using (Nat.le_div_iff_mul_le pos).mp b⟩
    simp [seteq,Nat.card_Icc]
  · simp [h]

private lemma quotient_parity (n : ℕ) :
    (∑ k ∈ Icc 1 n, k*(n/k))%2=(n.sqrt+(n/2).sqrt)%2 := by
  have eqn : (∑ k ∈ Icc 1 n, k*(n/k)) ≡
      (∑ k ∈ Icc 1 n, if k%2=1 then n/k else 0) [MOD 2] := by
    apply Nat.ModEq.sum
    intro k _
    change _%2=_%2
    by_cases h : k%2=1
    · simp [Nat.mul_mod, h]
    · have e : k%2=0 := by omega
      simp [Nat.mul_mod,e]
  change (∑ k ∈ Icc 1 n, k*(n/k))%2 = (∑ k ∈ Icc 1 n, if k%2=1 then n/k else 0)%2 at eqn
  rw [←pairs_sum] at eqn
  exact eqn.trans (pairs_parity n)

private def tail (n : ℕ) : ℕ := ∑ k ∈ range (n-n/2), k

private lemma half_sum (n : ℕ) :
    remainderSum n = ∑ k ∈ Icc 1 (n/2), n%k := by
  unfold remainderSum
  apply sum_subset
  · intro k h
    simp only [mem_Icc] at h ⊢
    omega
  · intro k h hn
    simp only [mem_Icc,not_and] at h hn
    have e : n=2*k := by omega
    simp [e]

private lemma tail_sum (n : ℕ) :
    ∑ k ∈ Icc (n/2+1) n, n%k = tail n := by
  unfold tail
  apply sum_nbij' (fun k => n-k) (fun k => n-k)
  · intro k h
    simp only [mem_Icc] at h
    simp only [mem_range]
    omega
  · intro k h
    simp only [mem_range] at h
    simp only [mem_Icc]
    omega
  · intro k h
    simp only [mem_Icc] at h
    omega
  · intro k h
    simp only [mem_range] at h
    omega
  · intro k h
    simp only [mem_Icc] at h
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private lemma total_split (n : ℕ) :
    remainderSum n + tail n + (∑ k ∈ Icc 1 n, k*(n/k)) = n*n := by
  have disj : Disjoint (Icc 1 (n/2)) (Icc (n/2+1) n) := by
    rw [disjoint_left]
    intro k a b
    simp only [mem_Icc] at a b
    omega
  have un : Icc 1 (n/2) ∪ Icc (n/2+1) n = Icc 1 n := by
    ext k
    simp only [mem_union,mem_Icc]
    omega
  rw [half_sum,←tail_sum,←sum_union disj,un,←sum_add_distrib]
  calc
    _ = ∑ _k ∈ Icc 1 n, n := sum_congr rfl (fun k _ => Nat.mod_add_div n k)
    _ = _ := by simp [Nat.card_Icc]

private def wexp (n : ℕ) : ℕ := if n%8=1 ∨ n%8=4 ∨ n%8=6 ∨ n%8=7 then 1 else 0

private lemma tail_eight (n : ℕ) : tail (n+8)=tail n+4*(n-n/2)+6 := by
  unfold tail
  rw [show n+8-(n+8)/2=(n-n/2)+4 by omega]
  simp only [sum_range_succ]
  omega

private lemma tail_parity (n : ℕ) : (n*n)%2=(tail n+wexp n)%2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
    have e:=ih k (by omega)
    rw [tail_eight,show wexp (k+8)=wexp k by simp [wexp]]
    rw [show (k+8)*(k+8)=k*k+16*k+64 by ring]
    omega

private lemma remainder_parity (n : ℕ) :
    remainderSum n%2=(wexp n+n.sqrt+(n/2).sqrt)%2 := by
  have a:=quotient_parity n
  have b:=total_split n
  have c:=tail_parity n
  omega

private lemma sign_power (n : ℕ) : (-1:ℤ)^n=sign n := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [sign,e]

private lemma sign_add (a b : ℕ) : sign (a+b)=sign a*sign b := by
  unfold sign
  split_ifs <;> omega

private lemma remainder_sign (n : ℕ) :
    (-1:ℤ)^remainderSum n=sign (n.sqrt+(n/2).sqrt)*sign (wexp n) := by
  rw [sign_power,←sign_add]
  unfold sign
  have eqn:=remainder_parity n
  have e : remainderSum n%2=(n.sqrt+(n/2).sqrt+wexp n)%2 := by omega
  rw [e]

private lemma W_step (m : ℕ) : W (m+1)=W m+sign (wexp (m+1)) := by
  have h := Nat.mod_lt m (by decide : 0<8)
  interval_cases e : m%8 <;> norm_num [W,sign,wexp,Nat.add_mod,e]

private theorem signed_formula (m : ℕ) :
    signedSum m = sign (m.sqrt+(m/2).sqrt)*W m + 2*(F (m.sqrt/2)+F ((m/2).sqrt)) := by
  induction m with
  | zero => simp [signedSum,F,sign,W]
  | succ m ih =>
    have grow : signedSum (m+1) = signedSum m + (-1 : ℤ) ^ remainderSum (m+1) := by
      simp only [signedSum, sum_range_succ]
    rw [grow,ih,remainder_sign,W_step]
    linarith only [square_gain m]

private lemma phase_lower (n : ℕ) : -1 ≤ sign (n.sqrt+(n/2).sqrt)*W n := by
  have h:=W_small n
  unfold sign
  split_ifs <;> linarith

private lemma half_root_bounds (n : ℕ) :
    4*(n.sqrt/2)^2 ≤ n ∧ n < 4*(n.sqrt/2+1)^2 := by
  have hlo:=Nat.sqrt_le' n
  have hhi:=Nat.lt_succ_sqrt' n
  have a : 2*(n.sqrt/2)≤n.sqrt := by omega
  have b : n.sqrt+1≤2*(n.sqrt/2+1) := by omega
  have low:=Nat.mul_le_mul a a
  have high:=Nat.mul_le_mul b b
  constructor
  · nlinarith only [low,hlo]
  · nlinarith only [high,hhi]

private lemma positive_sum (n : ℕ) (hn : 0<n) : 0<signedSum n := by
  by_cases small : n<4
  · interval_cases n <;> first | omega | decide
  let A:=n.sqrt/2
  let D:=(n/2).sqrt
  have apos : 0<A := by
    have : 2≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
    dsimp [A]
    omega
  obtain ⟨al,ah⟩ : 4*A^2≤n ∧ n<4*(A+1)^2 := half_root_bounds n
  have dl : 2*D^2≤n := (root_cut n 2 D (by decide)).mp le_rfl
  have dh : n<2*(D+1)^2 := Nat.lt_of_not_ge <| mt
    (root_cut n 2 (D+1) (by decide)).mpr (show ¬ D+1≤(n/2).sqrt by change ¬D+1≤D; omega)
  have a : 2*A^2<(D+1)^2 := by omega
  have b : D^2<2*(A+1)^2 := by omega
  have sq2 : (1+α)^2=2 := by nlinarith only [reciprocal]
  have pos : 0≤1+α := by linarith [alpha_bounds.1]
  have lo : (1+α)*(A:ℝ)<D+1 := by
    apply (sq_lt_sq₀ (mul_nonneg pos (Nat.cast_nonneg _)) (by positivity)).mp
    rw [mul_pow,sq2]
    exact_mod_cast a
  have hi : (D:ℝ)<(1+α)*(A+1) := by
    apply (sq_lt_sq₀ (Nat.cast_nonneg _) (mul_nonneg pos (by positivity))).mp
    rw [mul_pow,sq2]
    exact_mod_cast b
  have v:=positive_pair apos lo hi
  rw [signed_formula]
  change 0<sign (n.sqrt+D)*W n+2*(F A+F D)
  have h : -1 ≤ sign (n.sqrt+D)*W n := phase_lower n
  omega

private theorem unbounded_sum (c : ℤ) : ∃ m, c<signedSum m := by
  obtain ⟨n,h⟩ := F_large (c.toNat+2)
  let m:=4*n^2
  have root : m.sqrt/2=n := by
    dsimp only [m]
    rw [show 4*n^2=(2*n)^2 by ring,Nat.sqrt_eq']
    omega
  refine ⟨m,?_⟩
  rw [signed_formula,root]
  have z:=F_nonneg ((m/2).sqrt)
  have p:=phase_lower m
  omega

theorem result : type_of% @OMA.S_mo_356488.main := ⟨positive_sum,unbounded_sum⟩

end RemainderSigns

theorem OMA.solution : type_of% @OMA.S_mo_356488.main := RemainderSigns.result
