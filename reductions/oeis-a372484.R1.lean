import OMAStatements.S_oeis_a372484

-- Reduction oeis-a372484.R1 of A372484: Positions of local maxima of the probability that the procedure described in A372422 successfully ends with the selection of a sin
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a372484_R1

open OMA.S_oeis_a372484 Filter
open scoped Topology

/-
DONE: Written proof of both extrema conjectures A372484 and A372485 (part 1, exact law and dyadic limiting shape). Give each player an infinite independent fair-coin string and let its lifetime be the number of initial heads. The game reaches one survivor iff the maximum lifetime is unique. Thus for n>=1, p(n)=(n/2) sum_{k>=0} 2^(-k)(1-2^(-k))^(n-1), with the usual 0^0 convention. Conditioning on the first toss yields exactly the catalogue's binomial self-loop recurrence. Binomial expansion gives p(n)=sum_{j=1}^n (-1)^(j-1)*j*choose(n,j)*2^(j-1)/(2^j-1). Modulo 2 in the odd-denominator rationals this equals n, since j=1 is the only surviving term. In particular no adjacent probabilities tie (also proved directly from the recurrence).
For real or complex z with Re z>1 extend p(z) using the same sum, omitting k=0. Let T=2^m and s range over a compact subset of Re s>0. Then p(Ts) converges to F(s)=(s/2) sum_{l in Z} 2^(-l) exp(-s*2^(-l)), with error O(1/T) locally uniformly, also for its first two s-derivatives by Cauchy's estimates. Proof: set y=2^(-l), l=k-m, so y/T<=1/2. On compacts Re s>=a>0, the difference between (1-y/T)^(Ts-1) and exp(-s*y) is <=(C/T)(y+y^2)exp(-a*y). Indeed delta=log(1-y/T)+y/T lies between -C(y/T)^2 and 0, so |exp(Ts*delta)-1|<=T|s||delta|; also (1-y/T)^(-1)=1+O(y/T). The dyadic sum of y times this majorant is O(1/T); omitted y>=T have exponentially small total. This also proves local holomorphy. F(2s)=F(s).
The log-periodic success probability itself is known; see Bruss and O'Cinneide, 'On the maximum and its uniqueness for geometric random samples', J. Appl. Probab. 27 (1990). The differentiated error estimates, single-extremum argument, and arithmetic criterion for strict discrete extrema are used below to obtain their locations.
DONE: Full proof part 2 (locations). Write f(x)=F(2^x), a smooth function of period 1. Termwise integration over [0,1] and substitution y=2^(x-l) give its kth Fourier coefficient A_k=Gamma(1-2*pi*i*k/log 2)/(2 log 2). The standard identity |Gamma(1+iu)|^2=pi*u/sinh(pi*u), from Euler reflection, yields |A_k/A_1|<=sqrt(k)*exp(-(k-1)*pi^2/log 2) for k>=1. Thus sum_{k>=2} k^2|A_k|/|A_1|<0.01; for example pi^2/log 2>9 and k^(5/2)<=4^(k-1)*2 for k>=2. The Fourier series and its first two derivatives converge absolutely. Use the phase angle theta=2*pi*x+arg(A_1) and divide the oscillatory terms by 2|A_1|. The leading term is cos theta, and the derivative and second derivative of its remainder have sup norms <0.01. Outside the pi/6 neighborhoods of 0 and pi, the derivative has the sign of -sin theta. In the two neighborhoods the second derivative has the sign of -cos theta. Hence there is exactly one maximum and one minimum per period, both nondegenerate. By an Arb evaluation of F'(s), in 1<=s<2 the minimizing phase is between 1.28440833838 and 1.28440833840, and the maximizing phase between 1.81642717415 and 1.81642717418 (the proof does not require these decimals).
Choose consecutive endpoints s0 and 2*s0 away from these critical phases, and let sigma be the scale of the desired extremum inside. The C^2 error O(1/T) from part 1 implies exactly one continuous extremum of each type on [T*s0,2T*s0] for large T=2^m: away from fixed neighborhoods the first derivative has fixed nonzero sign, and inside each neighborhood the second derivative has fixed sign bounded away from zero. The distance of the extremal s-coordinate to sigma is O(1/T) by the mean value theorem; in original coordinates its location is T*sigma+O(1). Between the two neighboring strict continuous extrema the interpolation is strictly monotone. Thus each continuous extremum gives exactly one strict discrete extremum within one integer, since adjacent integer values cannot tie; every sufficiently large discrete extremum arises this way. Consecutive dyadic periods therefore give consecutive indices up to a fixed additive shift. Both sequences of locations satisfy a(k)=C*2^k+O(1), for a positive constant C depending on the chosen kind of extremum, and hence a(k+1)/a(k)->2.

-/

/-- The exact geometric-sample representation of the catalogue probabilities. -/
def H1 : Prop := ∀ n : ℕ, (p n:ℝ) = ∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1)

/-- The limiting dyadic profile locates consecutive strict maxima to bounded error. -/
def H2 : Prop := ∀ f : ℕ → ℝ, (∀ n, f n=∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1)) →
  (∀ n : ℕ, f n ≠ f (n+1)) →
  let loc := fun n : ℕ => 1≤n ∧ f (n-1) < f n ∧ f (n+1) < f n
  ∃ (b : ℕ → ℕ) (c D : ℝ), 0<c ∧ StrictMono b ∧
    (∀ k, loc (b k)) ∧ (∀ k j, b k < j → j < b (k+1) → ¬loc j) ∧
    (∀ k : ℕ, |(b k:ℝ)-c*2^k| ≤ D)



lemma length_ptab (n : ℕ) : (ptab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ptab,ih]

lemma p_eq_next (n : ℕ) : p n = OMA.S_oeis_a372484.next (ptab n) := by
  unfold p
  rw [ptab,List.getD_append_right _ _ _ _ (by rw [length_ptab]),length_ptab,Nat.sub_self]
  rfl

lemma ptab_get (m k : ℕ) (h : k < m) : (ptab m).getD k 0=p k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : k=m
    · subst k; rfl
    rw [ptab,List.getD_append _ _ _ _ (by rw [length_ptab]; omega)]
    exact ih (by omega)

lemma p_recurrence (n : ℕ) (hn : 2≤n) :
    ((2:ℚ)^n-1)*p n=∑ k ∈ Finset.range n,(n.choose k:ℚ)*p k := by
  rw [p_eq_next]
  simp only [OMA.S_oeis_a372484.next,length_ptab,if_neg (by omega : n≠0),if_neg (by omega : n≠1)]
  have eq : (∑ k ∈ Finset.range n,(n.choose k:ℚ)*(ptab n).getD k 0/2^n) =
      (∑ k ∈ Finset.range n,(n.choose k:ℚ)*p k)/2^n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k hk => by rw [ptab_get _ _ (Finset.mem_range.mp hk)])
  rw [eq]
  have gt : 1 < (2:ℚ)^n := one_lt_pow₀ (by norm_num) (by omega)
  rw [show 1-1/(2:ℚ)^n=((2:ℚ)^n-1)/2^n by field_simp]
  field_simp [sub_ne_zero.mpr gt.ne']

/-- The rational success probabilities alternate between the two residue classes modulo 2. -/
lemma p_neighbors_distinct (n : ℕ) : p n ≠ p (n+1) := by
  let K : AddSubgroup ℚ := {
    carrier := {x : ℚ | ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=2*(a:ℚ)}
    zero_mem' := ⟨0,1,by decide,by norm_num⟩
    neg_mem' := by
      rintro x ⟨a,b,h,e⟩
      exact ⟨-a,b,h,by push_cast; linear_combination -e⟩
    add_mem' := by
      rintro x y ⟨a,b,h,e⟩ ⟨c,d,j,f⟩
      refine ⟨a*d+c*b,b*d,h.mul j,?_⟩
      push_cast
      linear_combination (d:ℚ)*e+(b:ℚ)*f }
  have resid (m : ℕ) : p m-(m:ℚ) ∈ K := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m<2
      · interval_cases m
        · simpa only [show p 0=0 by decide,Nat.cast_zero,sub_zero] using K.zero_mem
        · simpa only [show p 1=1 by decide,Nat.cast_one,sub_self] using K.zero_mem
      obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
      let m := j+2
      change p m-(m:ℚ) ∈ K
      have sh : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(p k-(k:ℚ))) ∈ K := by
        apply K.sum_mem
        intro k hk
        simpa only [nsmul_eq_mul] using K.nsmul_mem (ih k (Finset.mem_range.mp hk)) (m.choose k)
      have full : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(k:ℚ)) + m = (m:ℚ)*2^(m-1) := by
        have s := Nat.sum_range_mul_choose m
        rw [Finset.sum_range_succ,Nat.choose_self,mul_one] at s
        conv_lhs => enter [1,2,k]; rw [mul_comm]
        exact (show (∑ k ∈ Finset.range m,(k:ℚ)*(m.choose k:ℚ)) + m = (m:ℚ)*2^(m-1) by exact_mod_cast s)
      have corr : -(m:ℚ)*2^(m-1) ∈ K := by
        refine ⟨-(m:ℤ)*2^j,1,by decide,?_⟩
        dsimp [m]; push_cast; rw [pow_succ]; ring
      have z := K.add_mem sh corr
      have id : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(p k-(k:ℚ)))+(-(m:ℚ)*2^(m-1)) =
        ((2:ℚ)^m-1)*(p m-(m:ℚ)) := by
        simp_rw [mul_sub,Finset.sum_sub_distrib]
        have H := p_recurrence m (by dsimp [m]; omega)
        have hpow : (2:ℚ)^m=2^(m-1)*2 := by
          dsimp [m]; rw [pow_succ (2:ℚ) (j+1)]
        rw [←H]
        linear_combination -full+(m:ℚ)*hpow
      rw [id] at z
      obtain ⟨a,b,od,he⟩ := z
      refine ⟨a,((2:ℤ)^m-1)*b,?_,?_⟩
      · apply Odd.mul _ od
        refine ⟨2^(m-1)-1,?_⟩
        dsimp [m]
        rw [pow_succ (2:ℤ) (j+1)]
        ring
      · push_cast
        linear_combination he
  intro eq
  have d := K.sub_mem (resid n) (resid (n+1))
  rw [←eq,Nat.cast_add,Nat.cast_one,show p n-(n:ℚ)-(p n-((n:ℚ)+1))=1 by ring] at d
  obtain ⟨a,b,⟨k,hk⟩,eq'⟩ := d
  rw [one_mul] at eq'
  have eveneq : b=2*a := by exact_mod_cast eq'
  omega

/-- Consecutive occurrences in a predicate have consecutive counting indices. -/
lemma count_progression (P : ℕ → Prop) [DecidablePred P] (b : ℕ → ℕ)
    (inc : StrictMono b) (hit : ∀ k, P (b k))
    (gap : ∀ k j, b k < j → j < b (k+1) → ¬P j) :
    ∀ k, Nat.nth P (k+Nat.count P (b 0))=b k := by
  have cnt (k : ℕ) : Nat.count P (b k)=k+Nat.count P (b 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have u := inc (Nat.lt_succ_self k)
      have seg (j : ℕ) (lo : b k+1 ≤ j) (hi : j ≤ b (k+1)) :
          Nat.count P j=Nat.count P (b k)+1 := by
        induction j,lo using Nat.le_induction with
        | base => exact Nat.count_succ_eq_succ_count (hit k)
        | succ j hj hij =>
          rw [Nat.count_succ_eq_count (gap k j (by omega) (by omega)),hij (by omega)]
      rw [seg (b (k+1)) u (by omega),ih]
      omega
  intro k
  rw [←cnt,Nat.nth_count (hit k)]

lemma ratio_bounded_error (b : ℕ → ℕ) {c D : ℝ} (hc : 0<c)
    (bound : ∀ k : ℕ, |(b k:ℝ)-c*2^k| ≤ D) :
    Tendsto (fun k : ℕ => (b (k+1):ℝ)/b k) atTop (𝓝 2) := by
  have denom : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have err : Tendsto (fun k : ℕ => ((b k:ℝ)-c*2^k)/2^k) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => ?_) ((tendsto_const_nhds (x:=D)).div_atTop denom)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
    exact div_le_div_of_nonneg_right (bound k) (by positivity)
  have norm : Tendsto (fun k : ℕ => (b k:ℝ)/2^k) atTop (𝓝 c) := by
    have t := err.add (tendsto_const_nhds (x:=c))
    rw [zero_add] at t
    exact t.congr (fun k => by field_simp <;> ring)
  have t := ((norm.comp (tendsto_add_atTop_nat 1)).div norm hc.ne').mul (tendsto_const_nhds (x:=(2:ℝ)))
  rw [div_self hc.ne',one_mul] at t
  apply t.congr
  intro k
  change ((b (k+1):ℝ)/2^(k+1))/((b k:ℝ)/2^k)*2=_
  rw [pow_succ]
  by_cases z : (b k:ℝ)=0
  · simp [z]
  field_simp

lemma weighted_binomial (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n+1),(n.choose k:ℝ)*k*x^(k-1)=(n:ℝ)*(x+1)^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have eq : ((n:ℝ)+1)*(n.choose k:ℝ)=((n+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [one_pow,mul_one]
    linear_combination -x^k*eq

lemma success_law (n : ℕ) :
    (p n:ℝ) = ∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1) := by
  let f := fun (k j : ℕ) => (k:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(k-1)
  let B := fun k => ∑' j, f k j
  have sm (k : ℕ) : Summable (f k) := by
    have geom := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left ((k:ℝ)/2)
    apply Summable.of_nonneg_of_le _ _ geom
    · intro j
      dsimp [f]
      have y : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a : 0≤1-(1/2:ℝ)^j := by linarith
      positivity
    · intro j
      dsimp [f]
      have b : 0≤1-(1/2:ℝ)^j := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ b (sub_le_self _ (by positivity)))
  have step (k j : ℕ) (hk : 1≤k) :
      (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j)=(2:ℝ)^k*f k (j+1) := by
    let y := (1/2:ℝ)^j
    have ew := weighted_binomial k (1-y)
    have L : (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j) =
        (y/2)*(∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*i*(1-y)^(i-1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i _
      dsimp [f,y]; ring
    rw [L,ew]
    change _ = 2^k*((k:ℝ)/2*(1/2:ℝ)^(j+1)*(1-(1/2:ℝ)^(j+1))^(k-1))
    rw [pow_succ (1/2:ℝ) j]
    change _ = 2^k*((k:ℝ)/2*(y*(1/2))*(1-y*(1/2))^(k-1))
    rw [show 1-y+1=2*(1-y*(1/2)) by ring,mul_pow]
    have hpow : (2:ℝ)^k=2^(k-1)*2 := by
      conv_lhs => rw [←Nat.sub_add_cancel hk,pow_succ]
    rw [hpow]; ring
  have Brec (k : ℕ) (hk : 2≤k) : ((2:ℝ)^k-1)*B k=∑ i ∈ Finset.range k,(k.choose i:ℝ)*B i := by
    have zm : f k 0=0 := by simp [f,zero_pow (by omega : k-1≠0)]
    have tail := (sm k).tsum_eq_zero_add
    rw [zm,zero_add] at tail
    have S : (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*B i)=(2:ℝ)^k*B k := by
      calc _ = ∑' j, ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j := by
              dsimp [B]
              simp_rw [←tsum_mul_left]
              exact (Summable.tsum_finsetSum (fun i _ => (sm i).mul_left (k.choose i:ℝ))).symm
           _ = ∑' j, (2:ℝ)^k*f k (j+1) := tsum_congr (fun j => step k j (by omega))
           _ = _ := by rw [tsum_mul_left,←tail]
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at S
    linear_combination -S
  change (p n:ℝ)=B n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<2
    · interval_cases n
      · simp [B,f,show p 0=0 by decide]
      · have one : (p 1:ℝ)=1 := by exact_mod_cast (show p 1=1 by decide)
        rw [one]
        dsimp only [B,f]
        simp only [Nat.cast_one,Nat.sub_self,pow_zero,mul_one,tsum_mul_left]
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    have H : ((2:ℝ)^n-1)*(p n:ℝ)=∑ k ∈ Finset.range n,(n.choose k:ℝ)*(p k:ℝ) := by
      exact_mod_cast p_recurrence n (by omega)
    have eq := Finset.sum_congr (s₁:=Finset.range n) rfl (fun k hk => congrArg ((n.choose k:ℝ)*·) (ih k (Finset.mem_range.mp hk)))
    rw [eq,←Brec n (by omega)] at H
    exact mul_left_cancel₀ (sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : 1<(2:ℝ)) (by omega)).ne') H


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372484.main := by
  classical
  intro _ hloc
  obtain ⟨b,c,D,hc,inc,hits,gaps,bnd⟩ := hloc (fun n => (p n:ℝ)) success_law
    (fun n h => p_neighbors_distinct n (by exact_mod_cast h))
  have hit (k : ℕ) : IsLoc (b k) := by
    unfold IsLoc
    exact_mod_cast hits k
  have gap (k j : ℕ) (h : b k < j) (h' : j < b (k+1)) : ¬IsLoc j := by
    intro v
    apply gaps k j h h'
    unfold IsLoc at v
    exact_mod_cast v
  let d := Nat.count IsLoc (b 0)
  have en := count_progression IsLoc b inc hit gap
  have eq (k : ℕ) : a (k+(d+1))=b k := by
    unfold a
    rw [show k+(d+1)-1=k+d by omega]
    exact en k
  apply (tendsto_add_atTop_iff_nat (d+1)).mp
  apply (ratio_bounded_error b hc bnd).congr
  intro k
  change (b (k+1):ℝ)/b k=(a (k+(d+1)+1):ℝ)/a (k+(d+1))
  rw [show k+(d+1)+1=(k+1)+(d+1) by omega,eq,eq]

end OMA.R_oeis_a372484_R1
