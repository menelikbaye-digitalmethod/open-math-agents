import OMAStatements.S_oeis_a072105
-- Credit: @minimumnz
/-!
The paired update has sixteen residue states. Its phase-averaged occupancy
probabilities and normalized first moments predict the exact rational mean
184887/40256. H1 and H2 ask for these two kinds of statistics at fixed seeds.
The finite phase-dependent Poisson certificate and its weaker reset-digit
criterion are given in the accompanying paper. The upper bound for seed 3
is unconditional.
-/
namespace OMA.R_oeis_a072105_R1
open OMA.S_oeis_a072105 Filter Finset
open scoped Topology

/-- Occupancy of each parity of the even-time value at the odd observation
times. The weight (n-1)/n tends to one. -/
def H1 : Prop := ∀ x : ℕ, (x=3 ∨ x=5 ∨ 6<x) →
  let Z (n : ℕ) := if n=1 then 2*(x:ℤ) else cSeq x (2*(n/2))
  ∀ e : Bool, Tendsto (fun N : ℕ => (1/(N:ℝ))*∑ n ∈ Icc 1 N,
    if n%2=1 ∧ decide (Z n%2=0)=e then ((n:ℝ)-1)/n else 0) atTop
    (𝓝 ((if e then (39:ℝ)/74 else 35/74)/2))

/-- Normalized first moments split by parity. Z(n)/n asymptotically
samples half the slope X(k)/k, and either sampling parity has density 1/2. -/
def H2 : Prop := ∀ x : ℕ, (x=3 ∨ x=5 ∨ 6<x) →
  let Z (n : ℕ) := if n=1 then 2*(x:ℤ) else cSeq x (2*(n/2))
  ∀ b e : Bool, Tendsto (fun N : ℕ => (1/(N:ℝ))*∑ n ∈ Icc 1 N,
    if decide (n%2=0)=b ∧ decide (Z n%2=0)=e then (Z n:ℝ)/n else 0) atTop
    (𝓝 ((if e then (22359:ℝ)/5032 else 3433/888)/4))


theorem next_step (x : ℤ) (n : ℕ) (hn : 0<n) :
    cSeq x (n+1) = if cSeq x n % 2 = 0 then cSeq x n / 2+n else 2*cSeq x n-n := by
  cases n with
  | zero => omega
  | succ n => simp [cSeq,Int.even_iff,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 5000000 in
theorem three_upper (n : ℕ) (hn : 0<n) : 3*cSeq 3 n ≤ 46*(n:ℤ) := by
  let cap (t r : ℤ) : ℤ :=
    if t=0 then (if r=0 then 244 else if r=1 then 496 else if r=2 then 244 else 784)
    else if t=1 then (if r=0 then 832 else if r=1 then 340 else if r=2 then 544 else 205)
    else if t=2 then (if r=0 then 352 else if r=1 then 352 else if r=2 then 352 else 640)
    else (if r=0 then 400 else if r=1 then 448 else if r=2 then 688 else 232)

  let jump (k z : ℤ) : ℤ :=
    if z%4=0 then z/4+3*k+1 else if z%4=2 then z+2*k-1 else z+k+1

  have pair_step (x : ℤ) (k : ℕ) (hk : 0<k) :
      cSeq x (2*(k+1)) = jump k (cSeq x (2*k)) := by
    rw [show 2*(k+1)=(2*k+1)+1 by omega,next_step _ _ (by omega),next_step _ _ (by omega)]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,jump]
    split_ifs <;> omega

  have cap_step (k z e : ℤ) (hk : 0≤k) (he : 0≤e)
      (h : 48*z≤cap (k%4) (z%4)*k+e) :
      48*jump k z ≤ cap ((k+1)%4) (jump k z%4)*(k+1)+e := by
    have ht0 : 0≤k%4 := Int.emod_nonneg _ (by decide)
    have ht4 : k%4<4 := Int.emod_lt_of_pos _ (by decide)
    have hr0 : 0≤z%4 := Int.emod_nonneg _ (by decide)
    have hr4 : z%4<4 := Int.emod_lt_of_pos _ (by decide)
    have tk := (Int.mod_modEq k 4).symm
    have zr := (Int.mod_modEq z 4).symm
    have tnext : (k+1)%4=(k%4+1)%4 := tk.add (Int.ModEq.refl 1)
    have rOdd : (z+k+1)%4=(z%4+k%4+1)%4 := (zr.add tk).add (Int.ModEq.refl 1)
    have rTwo : (z+2*k-1)%4=(z%4+2*(k%4)-1)%4 :=
      (zr.add ((Int.ModEq.refl 2).mul tk)).sub (Int.ModEq.refl 1)
    rw [tnext]
    generalize ht : k%4=t at h ht0 ht4 rOdd rTwo ⊢
    generalize hr : z%4=r at h hr0 hr4 rOdd rTwo
    interval_cases t <;> interval_cases r <;>
      simp only [cap,jump,hr,Int.reduceAdd,Int.reduceMul,Int.reduceSub,Int.reduceMod,Int.reduceEq,
        if_true,if_false] at h rOdd rTwo ⊢ <;>
      simp (config := { failIfUnchanged := false }) only [rOdd,rTwo,Int.reduceEq,if_true,if_false] <;>
      first | omega | split_ifs <;> omega

  have cap_iter (x : ℤ) (e : ℤ) (he : 0≤e)
      (h : 48*cSeq x 2 ≤cap 1 ((cSeq x 2)%4)+e) (k : ℕ) (hk : 0<k) :
      48*cSeq x (2*k) ≤cap ((k:ℤ)%4) ((cSeq x (2*k))%4)*k+e := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k=0
      · subst k; simpa using h
      · have kp : 0<k := by omega
        rw [pair_step x k kp]
        push_cast
        exact cap_step k _ e (by positivity) he (ih kp)

  have start : 48*cSeq 3 2 ≤ cap 1 ((cSeq 3 2)%4)+0 := by decide
  let k := n/2
  by_cases hk : k=0
  · have : n=1 := by dsimp [k] at hk; omega
    subst n; decide
  have kp : 0<k := by omega
  have h := cap_iter 3 0 (by decide) start k kp
  have ht0 : 0≤(k:ℤ)%4 := Int.emod_nonneg _ (by decide)
  have ht4 : (k:ℤ)%4<4 := Int.emod_lt_of_pos _ (by decide)
  have hr0 : 0≤cSeq 3 (2*k)%4 := Int.emod_nonneg _ (by decide)
  have hr4 : cSeq 3 (2*k)%4<4 := Int.emod_lt_of_pos _ (by decide)
  by_cases evenN : n=2*k
  · rw [evenN]; push_cast
    unfold cap at h
    split_ifs at h <;> omega
  · have oddN : n=2*k+1 := by dsimp [k] at *; omega
    rw [oddN,next_step _ _ (by omega)]
    push_cast
    unfold cap at h
    split_ifs at * <;> omega



theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072105.main := by
  intro h1 h2
  refine ⟨184887/40256,by norm_num,by norm_num,?_⟩
  intro x hx
  let Z (n : ℕ) := if n=1 then 2*(x:ℤ) else cSeq x (2*(n/2))
  let O (e : Bool) (n : ℕ) : ℝ :=
    if n%2=1 ∧ decide (Z n%2=0)=e then ((n:ℝ)-1)/n else 0
  let M (b e : Bool) (n : ℕ) : ℝ :=
    if decide (n%2=0)=b ∧ decide (Z n%2=0)=e then (Z n:ℝ)/n else 0
  let avg (f : ℕ → ℝ) (N : ℕ) := (1/(N:ℝ))*∑ n ∈ Icc 1 N, f n
  have ho (e : Bool) : Tendsto (avg (O e)) atTop (𝓝 ((if e then (39:ℝ)/74 else 35/74)/2)) :=
    h1 x hx e
  have hm (b e : Bool) : Tendsto (avg (M b e)) atTop (𝓝 ((if e then (22359:ℝ)/5032 else 3433/888)/4)) :=
    h2 x hx b e
  have h := (((((hm true true).add (hm true false)).add ((hm false true).div_const 2)).add
    ((hm false false).const_mul 2)).add (ho true)).sub (ho false)
  change Tendsto _ atTop (𝓝 ((22359/5032/4+3433/888/4+22359/5032/4/2+
    2*(3433/888/4)+39/74/2-35/74/2:ℝ))) at h
  rw [show (22359/5032/4+3433/888/4+22359/5032/4/2+2*(3433/888/4)+39/74/2-35/74/2:ℝ)
    =184887/40256 by norm_num] at h
  apply h.congr
  intro N
  change avg (M true true) N + avg (M true false) N + avg (M false true) N / 2 +
    2*avg (M false false) N + avg (O true) N - avg (O false) N = _
  have decomp (n : ℕ) (hn : 0<n) :
      M true true n + M true false n + M false true n/2 + 2*M false false n +
      O true n - O false n = (cSeq x n:ℝ)/n := by
    by_cases one : n=1
    · subst n
      simp [M,O,Z,cSeq,Int.mul_emod]
    by_cases p : n%2=0
    · have hn' : 2*(n/2)=n := by omega
      have p1 : n%2≠1 := by omega
      have zz : Z n=cSeq x n := by simp [Z,one,hn']
      by_cases e : Z n%2=0
      · have ed : 2∣Z n := by omega
        have en : Z n%2≠1 := by omega
        simp [M,O,p,p1,e,ed,en]; exact congrArg (fun u:ℤ => (u:ℝ)/n) zz
      · have ed : ¬2∣Z n := by omega
        have en : Z n%2=1 := by omega
        simp [M,O,p,p1,e,ed,en]; exact congrArg (fun u:ℤ => (u:ℝ)/n) zz
    · have p1 : n%2=1 := by omega
      have kp : 0<2*(n/2) := by omega
      have idx : n=2*(n/2)+1 := by omega
      have step := next_step (x:ℤ) (2*(n/2)) kp
      rw [←idx] at step
      have zz : Z n=cSeq x (2*(n/2)) := by simp [Z,one]
      rw [←zz] at step
      have den : (n:ℝ) ≠ 0 := by positivity
      by_cases e : Z n%2=0
      · have ed : 2∣Z n := by omega
        have en : Z n%2≠1 := by omega
        simp [M,O,p,p1,e,ed,en] at step ⊢
        have divz : Z n=2*(Z n/2) := by omega
        have zn : (Z n:ℝ)=2*((Z n/2:ℤ):ℝ) := by exact_mod_cast divz
        have kn : (n:ℝ)=2*(n/2:ℕ)+1 := by exact_mod_cast idx
        rw [step]; simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
        have kZ : ((n:ℤ)/2:ℤ)=((n/2:ℕ):ℤ) := by omega
        field_simp
        have integral : (n:ℤ) = 2*((n:ℤ)/2)+1 := by omega
        have kr : (n:ℝ)=2*((((n:ℤ)/2):ℤ):ℝ)+1 := by exact_mod_cast integral
        linarith
      · have ed : ¬2∣Z n := by omega
        have en : Z n%2=1 := by omega
        simp [M,O,p,p1,e,ed,en] at step ⊢
        have kn : (n:ℝ)=2*(n/2:ℕ)+1 := by exact_mod_cast idx
        rw [step]; simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
        have kZ : ((n:ℤ)/2:ℤ)=((n/2:ℕ):ℤ) := by omega
        field_simp
        have integral : (n:ℤ) = 2*((n:ℤ)/2)+1 := by omega
        have kr : (n:ℝ)=2*((((n:ℤ)/2):ℤ):ℝ)+1 := by exact_mod_cast integral
        linarith
  rw [show (∑ n ∈ Icc 1 N, (cSeq x n:ℝ)/n) =
    ∑ n ∈ Icc 1 N, (M true true n + M true false n + M false true n/2 +
    2*M false false n + O true n-O false n) from
      sum_congr rfl (fun n hn => (decomp n (mem_Icc.mp hn).1).symm)]
  simp only [avg,sum_add_distrib,sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum]
  ring

end OMA.R_oeis_a072105_R1
