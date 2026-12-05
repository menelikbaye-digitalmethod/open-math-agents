import OMAReductions.R_oeis_a399308_R1

/-!
# Short orbits of the Lucas–Collatz map
A bounded exact census is combined with the Farey-neighbor obstruction.
The kernel checks that every small input reaches a smaller positive input
or one of the two specified cycles. Integer intervals accelerate the Lucas
shift and fall back to the exact square root when they straddle an integer.
Credit @Oceanswave
-/
namespace LucasBasin
open Real
open scoped goldenRatio
private def expand (k : ℕ) := (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
private def pivot (k : ℕ) := (Nat.sqrt (5*k^2)-k)/2
private def fastExpand (k : ℕ) :=
  let v := 1618033988749*k+447213595499
  let z := v/1000000000000
  if (v+k+1)/1000000000000=z then z else expand k
private def fastPivot (k : ℕ) :=
  let v := 618033988749*k
  let z := v/1000000000000
  if (v+k)/1000000000000=z then z else pivot k
private def jump (k : ℕ) :=
  let j := fastPivot k
  if fastExpand j=k then j else if fastExpand (j+1)=k then j+1 else 2*k

private theorem radical (k : ℕ) : √((5*k^2 : ℕ):ℝ)=√5*(k:ℝ) := by
  push_cast;rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (Nat.cast_nonneg _)]

private theorem expand_eq (k : ℕ) : ⌊φ*(k:ℝ)+1/√5⌋₊=expand k := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have inv : 1/(√5:ℝ)=√5/5 := by apply (div_eq_iff (by positivity)).mpr;nlinarith
  have e : φ*(k:ℝ)+1/√5 = (√((5*(5*k+2)^2 : ℕ):ℝ)+((5*k:ℕ):ℝ))/(10:ℕ) := by
    rw [radical,inv,Real.goldenRatio];push_cast;ring
  rw [e,Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity),Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

private theorem pivot_eq (k : ℕ) : ⌊(k:ℝ)/φ⌋₊=pivot k := by
  have e : (k:ℝ)/φ = (√((5*k^2:ℕ):ℝ)-(k:ℝ))/(2:ℕ) := by
    rw [radical,div_eq_mul_inv,inv_goldenRatio,Real.goldenConj];push_cast;ring
  rw [e,Nat.floor_div_natCast,Nat.floor_sub_natCast,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

private theorem slope_bounds :
    (2236067977499789/10^15:ℝ)≤√5 ∧ √5≤(2236067977499790/10^15:ℝ) := by
  have := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have := Real.sqrt_nonneg 5
  constructor <;> nlinarith [sq_nonneg (√5-(2236067977499789/10^15:ℝ)),
    sq_nonneg (√5-(2236067977499790/10^15:ℝ))]

private theorem common_floor {x : ℝ} {v w q : ℕ} (lo : (v:ℝ)/q≤x)
    (hi : x≤(w:ℝ)/q) (eq : w/q=v/q) : v/q=⌊x⌋₊ := by
  have a := Nat.floor_le_floor lo
  have b := Nat.floor_le_floor hi
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at a b
  omega

private theorem fast_expand (k : ℕ) : fastExpand k=expand k := by
  unfold fastExpand
  dsimp only
  split
  next eq =>
    rw [←expand_eq]
    apply common_floor (q:=1000000000000) _ _ eq
    all_goals push_cast
    all_goals rw [Real.goldenRatio,show (1:ℝ)/√5=√5/5 by
      apply (div_eq_iff (by positivity)).mpr;nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]]
    · nlinarith [slope_bounds.1,mul_le_mul_of_nonneg_right slope_bounds.1 (Nat.cast_nonneg k : (0:ℝ)≤k)]
    · nlinarith [slope_bounds.2,mul_le_mul_of_nonneg_right slope_bounds.2 (Nat.cast_nonneg k : (0:ℝ)≤k)]
  next => rfl

private theorem fast_pivot (k : ℕ) : fastPivot k=pivot k := by
  unfold fastPivot
  dsimp only
  split
  next eq =>
    rw [←pivot_eq]
    apply common_floor (q:=1000000000000) _ _ eq
    all_goals push_cast;rw [div_eq_mul_inv (a:=(k:ℝ)),inv_goldenRatio,Real.goldenConj]
    · nlinarith [mul_le_mul_of_nonneg_right slope_bounds.1 (Nat.cast_nonneg k : (0:ℝ)≤k)]
    · nlinarith [mul_le_mul_of_nonneg_right slope_bounds.2 (Nat.cast_nonneg k : (0:ℝ)≤k)]
  next => rfl

private theorem exact_jump : jump = fun k => let j:=pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k := by
  funext k;simp only [jump,fast_pivot,fast_expand]

private theorem moves (k : ℕ) : jump k=2*k ∨ ⌊φ*(jump k:ℝ)+1/√5⌋₊=k := by
  rw [exact_jump]
  dsimp only
  split
  next e => exact Or.inr ((expand_eq _).trans e)
  split
  next e => exact Or.inr ((expand_eq _).trans e)
  next => exact Or.inl rfl

private def drops (k : ℕ) : ℕ → ℕ → Bool
  | 0,x => x<k || x==1 || x==14
  | n+1,x => x<k || x==1 || x==14 || drops k n (jump x)

private def block (j : ℕ) :=
  (List.range 4096).all (fun t => let k := 4096*j+t+1; drops k 640 k)



private theorem ratio_low : (2:ℝ)^470 < ((2351:ℝ)/1453)^677 := by
  rw [div_pow,lt_div_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : 2^470 * 1453^677 < (2351:ℕ)^677)

private theorem ratio_high : ((3427:ℝ)/2118)^278 < (2:ℝ)^193 := by
  rw [div_pow,div_lt_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (3427:ℕ)^278 < 2^193 * 2118^278)

private theorem ratio_round {x y : ℕ} (hy : 262144≤y)
    (step : ⌊φ*(y:ℝ)+1/√5⌋₊=x) :
    (2351/1453:ℝ)*y≤x ∧ (x:ℝ)≤(3427/2118:ℝ)*y := by
  have sy : (262144:ℝ)≤y := by exact_mod_cast hy
  have sp := Real.sqrt_nonneg 5
  have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have lo : (2236067977499789/10^15:ℝ)≤√5 := by
    nlinarith [sq_nonneg (√5-(2236067977499789/10^15:ℝ))]
  have hi : √5≤(2236067977499790/10^15:ℝ) := by
    nlinarith [sq_nonneg (√5-(2236067977499790/10^15:ℝ))]
  have off : (1:ℝ)/√5=√5/5 := by
    apply (div_eq_iff (by positivity)).mpr;nlinarith
  have b := (Nat.floor_eq_iff (show 0≤φ*(y:ℝ)+1/√5 by unfold Real.goldenRatio;positivity)).mp step
  rw [off] at b
  unfold Real.goldenRatio at b
  constructor
  · have f : (2351/1453:ℝ)+((1-(2236067977499789/10^15)/5)/262144) ≤
        (1+(2236067977499789/10^15))/2 := by norm_num
    have g := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg y : (0:ℝ)≤y)
    nlinarith [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg y : (0:ℝ)≤y),b.2]
  · have f : (1+(2236067977499790/10^15))/2+((2236067977499790/10^15)/5)/262144 ≤
        (3427/2118:ℝ) := by norm_num
    have g := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg y : (0:ℝ)≤y)
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg y : (0:ℝ)≤y),b.1]

/-- Every nonempty return of the scaled Lucas–Collatz map whose vertices are all
at least 262144 takes at least 1618 elementary moves. -/
theorem tall_cycle {n : ℕ} (orbit : ℕ → ℕ) (positive : 0<n)
    (back : orbit n=orbit 0) (large : ∀ i≤n,262144≤orbit i)
    (steps : ∀ i<n, orbit (i+1)=2*orbit i ∨ ⌊φ*(orbit (i+1):ℝ)+1/√5⌋₊=orbit i) :
    1618≤n := by
  let L : ℝ := 2351/1453
  let H : ℝ := 3427/2118
  have lp : 0<L := by norm_num [L]
  have hp : 0<H := by norm_num [H]
  have paths (i : ℕ) (hi : i≤n) : ∃ d b : ℕ,d+b=i ∧
      L^d*orbit i≤(2:ℝ)^b*orbit 0 ∧ (2:ℝ)^b*orbit 0≤H^d*orbit i := by
    induction i with
    | zero => exact ⟨0,0,rfl,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨d,b,eq,low,high⟩ := ih (by omega)
      rcases steps i (by omega) with times|cut
      · refine ⟨d,b+1,by omega,?_⟩
        rw [times,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
        constructor <;> linarith
      · obtain ⟨l,r⟩ := ratio_round (large _ hi) cut
        change L*orbit (i+1)≤orbit i at l
        change (orbit i:ℝ)≤H*orbit (i+1) at r
        refine ⟨d+1,b,by omega,?_⟩
        rw [pow_succ,pow_succ]
        constructor
        · linarith [mul_le_mul_of_nonneg_left l (pow_nonneg lp.le d)]
        · linarith [mul_le_mul_of_nonneg_left r (pow_nonneg hp.le d)]
  obtain ⟨d,b,total,low,high⟩ := paths n le_rfl
  rw [back] at low high
  have a0 : (0:ℝ)<orbit 0 := by exact_mod_cast (show 0<orbit 0 by have := large 0 (Nat.zero_le _);omega)
  have low := (mul_le_mul_iff_left₀ a0).mp low
  have high := (mul_le_mul_iff_left₀ a0).mp high
  have dp : d≠0 := by
    rintro rfl
    have t := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : b≠0)
    simp at high
    linarith
  have lq : 470*d < 677*b := by
    have l := pow_lt_pow_left₀ ratio_low (by positivity : 0≤(2:ℝ)^470) dp
    have r := pow_le_pow_left₀ (pow_nonneg lp.le d) low 677
    change ((2:ℝ)^470)^d < (L^677)^d at l
    rw [←pow_mul,←pow_mul] at l r
    rw [Nat.mul_comm 677 d] at l
    by_contra! bad
    have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show b*677≤470*d by omega)
    linarith
  have uq : 278*b < 193*d := by
    have r := pow_lt_pow_left₀ ratio_high (by positivity : 0≤H^278) dp
    have l := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^b) high 278
    change (H^278)^d < ((2:ℝ)^193)^d at r
    rw [←pow_mul,←pow_mul] at l r
    rw [Nat.mul_comm 278 d] at r
    by_contra! bad
    have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 193*d≤b*278 by omega)
    linarith
  -- 193·677 − 470·278 = 1. Each positive cross product contributes
  -- at least one copy of the corresponding denominator and numerator.
  omega


private theorem jump_positive {x : ℕ} (pos : 0<x) : 0<jump x := by
  by_contra! zero
  have eq := Nat.eq_zero_of_le_zero zero
  rcases moves x with h|h
  · omega
  · rw [eq,expand_eq] at h
    norm_num [expand] at h
    omega

private theorem iterate_positive {x : ℕ} (pos : 0<x) (n : ℕ) : 0<jump^[n] x := by
  induction n with
  | zero => exact pos
  | succ n ih => rw [Function.iterate_succ_apply']; exact jump_positive ih

private theorem descent {k f x : ℕ} (data : drops k f x=true) :
    ∃ i : ℕ,jump^[i] x<k ∨ jump^[i] x=1 ∨ jump^[i] x=14 := by
  induction f generalizing x with
  | zero =>
    refine ⟨0,?_⟩
    simpa [drops,or_assoc] using data
  | succ f ih =>
    by_cases small : x<k
    · exact ⟨0,Or.inl small⟩
    by_cases one : x=1
    · exact ⟨0,Or.inr (Or.inl one)⟩
    by_cases large : x=14
    · exact ⟨0,Or.inr (Or.inr large)⟩
    have sub : drops k f (jump x)=true := by simpa [drops,small,one,large] using data
    obtain ⟨i,h⟩ := ih sub
    exact ⟨i+1,by rwa [Function.iterate_succ_apply]⟩

private theorem part0 : block 0=true := by decide +kernel
private theorem part1 : block 1=true := by decide +kernel
private theorem part2 : block 2=true := by decide +kernel
private theorem part3 : block 3=true := by decide +kernel
private theorem part4 : block 4=true := by decide +kernel
private theorem part5 : block 5=true := by decide +kernel
private theorem part6 : block 6=true := by decide +kernel
private theorem part7 : block 7=true := by decide +kernel
private theorem part8 : block 8=true := by decide +kernel
private theorem part9 : block 9=true := by decide +kernel
private theorem part10 : block 10=true := by decide +kernel
private theorem part11 : block 11=true := by decide +kernel
private theorem part12 : block 12=true := by decide +kernel
private theorem part13 : block 13=true := by decide +kernel
private theorem part14 : block 14=true := by decide +kernel
private theorem part15 : block 15=true := by decide +kernel
private theorem part16 : block 16=true := by decide +kernel
private theorem part17 : block 17=true := by decide +kernel
private theorem part18 : block 18=true := by decide +kernel
private theorem part19 : block 19=true := by decide +kernel
private theorem part20 : block 20=true := by decide +kernel
private theorem part21 : block 21=true := by decide +kernel
private theorem part22 : block 22=true := by decide +kernel
private theorem part23 : block 23=true := by decide +kernel
private theorem part24 : block 24=true := by decide +kernel
private theorem part25 : block 25=true := by decide +kernel
private theorem part26 : block 26=true := by decide +kernel
private theorem part27 : block 27=true := by decide +kernel
private theorem part28 : block 28=true := by decide +kernel
private theorem part29 : block 29=true := by decide +kernel
private theorem part30 : block 30=true := by decide +kernel
private theorem part31 : block 31=true := by decide +kernel
private theorem part32 : block 32=true := by decide +kernel
private theorem part33 : block 33=true := by decide +kernel
private theorem part34 : block 34=true := by decide +kernel
private theorem part35 : block 35=true := by decide +kernel
private theorem part36 : block 36=true := by decide +kernel
private theorem part37 : block 37=true := by decide +kernel
private theorem part38 : block 38=true := by decide +kernel
private theorem part39 : block 39=true := by decide +kernel
private theorem part40 : block 40=true := by decide +kernel
private theorem part41 : block 41=true := by decide +kernel
private theorem part42 : block 42=true := by decide +kernel
private theorem part43 : block 43=true := by decide +kernel
private theorem part44 : block 44=true := by decide +kernel
private theorem part45 : block 45=true := by decide +kernel
private theorem part46 : block 46=true := by decide +kernel
private theorem part47 : block 47=true := by decide +kernel
private theorem part48 : block 48=true := by decide +kernel
private theorem part49 : block 49=true := by decide +kernel
private theorem part50 : block 50=true := by decide +kernel
private theorem part51 : block 51=true := by decide +kernel
private theorem part52 : block 52=true := by decide +kernel
private theorem part53 : block 53=true := by decide +kernel
private theorem part54 : block 54=true := by decide +kernel
private theorem part55 : block 55=true := by decide +kernel
private theorem part56 : block 56=true := by decide +kernel
private theorem part57 : block 57=true := by decide +kernel
private theorem part58 : block 58=true := by decide +kernel
private theorem part59 : block 59=true := by decide +kernel
private theorem part60 : block 60=true := by decide +kernel
private theorem part61 : block 61=true := by decide +kernel
private theorem part62 : block 62=true := by decide +kernel
private theorem part63 : block 63=true := by decide +kernel

private theorem data {k : ℕ} (hk : 0<k) (cap : k≤262144) : drops k 640 k=true := by
  let j := k-1
  have eq : 4096*(j/4096)+j%4096+1=k := by dsimp [j]; omega
  have le : j/4096<64 := by dsimp [j];omega
  have good : block (j/4096)=true := by
    interval_cases j/4096
    · exact part0
    · exact part1
    · exact part2
    · exact part3
    · exact part4
    · exact part5
    · exact part6
    · exact part7
    · exact part8
    · exact part9
    · exact part10
    · exact part11
    · exact part12
    · exact part13
    · exact part14
    · exact part15
    · exact part16
    · exact part17
    · exact part18
    · exact part19
    · exact part20
    · exact part21
    · exact part22
    · exact part23
    · exact part24
    · exact part25
    · exact part26
    · exact part27
    · exact part28
    · exact part29
    · exact part30
    · exact part31
    · exact part32
    · exact part33
    · exact part34
    · exact part35
    · exact part36
    · exact part37
    · exact part38
    · exact part39
    · exact part40
    · exact part41
    · exact part42
    · exact part43
    · exact part44
    · exact part45
    · exact part46
    · exact part47
    · exact part48
    · exact part49
    · exact part50
    · exact part51
    · exact part52
    · exact part53
    · exact part54
    · exact part55
    · exact part56
    · exact part57
    · exact part58
    · exact part59
    · exact part60
    · exact part61
    · exact part62
    · exact part63

  have entry := List.all_eq_true.mp good (j%4096)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<4096)))
  simpa only [eq] using entry

private theorem below (k : ℕ) (hk : 0<k) (cap : k≤262144) :
    ∃ i : ℕ,jump^[i] k=1 ∨ jump^[i] k=14 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨i,less|one|fourteen⟩ := descent (data hk cap)
    · obtain ⟨j,hj⟩ := ih _ less (iterate_positive hk i) (by omega)
      exact ⟨j+i,by rwa [Function.iterate_add_apply]⟩
    · exact ⟨i,Or.inl one⟩
    · exact ⟨i,Or.inr fourteen⟩

theorem basin (k : ℕ) (hk : 0<k)
    (casesToCheck : k≤262144 ∨ ∃ p : ℕ,0<p ∧ p<1618 ∧ jump^[p] k=k) :
    ∃ i : ℕ,jump^[i] k=1 ∨ jump^[i] k=14 := by
  rcases casesToCheck with small|⟨p,pp,short,back⟩
  · exact below k hk small
  by_cases hit : ∃ j : ℕ,jump^[j] k≤262144
  · obtain ⟨j,reach⟩ := hit
    obtain ⟨i,dest⟩ := below _ (iterate_positive hk j) reach
    exact ⟨i+j,by rwa [Function.iterate_add_apply]⟩
  · have high (i : ℕ) : 262144≤jump^[i] k := by
      by_contra! small;exact hit ⟨i,small.le⟩
    have h := tall_cycle (fun i => jump^[i] k) pp back (fun i _ => high i) (by
      intro i _;rw [Function.iterate_succ_apply'];exact moves _)
    omega

end LucasBasin

theorem OMA.solution : OMA.R_oeis_a399308_R1.H4 := by
  let F (k : ℕ) := let j := LucasBasin.pivot k
    if LucasBasin.expand j=k then j else if LucasBasin.expand (j+1)=k then j+1 else 2*k
  change ∀ k : ℕ, 0<k → (k≤262144 ∨ ∃ n : ℕ,0<n ∧ n<1618 ∧ F^[n] k=k) →
    ∃ i : ℕ, F^[i] k=1 ∨ F^[i] k=14
  have e : F=LucasBasin.jump := LucasBasin.exact_jump.symm
  rw [e]
  exact LucasBasin.basin
