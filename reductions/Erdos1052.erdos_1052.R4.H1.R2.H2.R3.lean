import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2
/-!
# Prime intervals for unitary perfect numbers

Credit: @OortCloudd

For every k there is a d > 0 such that only finitely many unitary perfect
numbers have all their prime divisors covered by k intervals [x,x^(1+1/d)].
The integer formulation uses p^d ≤ x^(d+1). Interval endpoints may vary
with the number. In particular, a bound on the number of occupied dyadic
intervals suffices for the full finiteness conjecture. This reduces the
uniform exponent bound to counts of intervals occupied by simple and by
repeated primes. Whether these counts admit uniform bounds remains open.

The only solutions whose odd prime divisors of exponent one occupy at most
two dyadic bands are 6, 60, and 90. This allows an arbitrary collection of
repeated primes. With three bands and binary exponent at least eight,
every simple odd prime divisor is below 2^74. The odd-prime abundance
bound and exact local divisibility also give a classification by square
class. In the 1,024 square classes whose squarefree representatives have
no prime factor above 29, the only solutions are 6, 60, 90, and 87360.

For a solution with a prime of exponent one above 29, either one such
prime is one modulo three, or 3^10 divides the solution and at least four
such primes lie below 20000 times the exponent of three. This latter branch
also has reciprocal sum above 1/25 using denominators p+1. These bounds
classify square classes with arbitrarily many variable large prime bases
two modulo three whenever their reciprocal sum is at most 1/25.

Write n = 2^a (2^a+1) u. The solutions for which u has at most two
distinct prime factors are exactly 6, 60, 90, and 87360, so the optimal
bound on a in this family is six. The prime factors of u and their
multiplicities may vary. In general, if a is at least eight then u has
at least two distinct prime factors below 128(a+1). As a tends to
infinity along hypothetical solutions, the proportion of the valuation
of the odd shifted components supplied by primes outside 2^a+1 tends
to one. A uniform bound on their contribution would imply finiteness.

Group the odd prime bases by the multiplicative order of 2 modulo each
prime. For each fixed k only finitely many solutions use at most k orders.
For k = 4 the exact list is 6, 60, 90, and 87360. At binary exponent a ≥ 9,
five distinct orders already occur on prime powers with p^e+1 ≤ 1540(a+1).
Seed prime orders have the form 2a/c for an odd divisor c of a.

For 4 dividing a, the part of each shifted seed component contributed to
odd primes outside 2^a+1 is one modulo 2^(v₂(a)+1). This applies to the
individual contributions in the global cut of @sarrazola (PR 65732).
It forces paired outside factors three modulo four in each row where
one occurs to odd multiplicity. If all outside primes are simple and
three modulo four, the largest shares its supplying seed component with
a second outside prime. At every even a the outside contribution of a
seed component is three modulo four exactly when the base is five modulo
eight and the exponent is odd. For even a ≥ 4, if the total outside input
is three modulo four then a seed prime five modulo eight occurs to odd
multiplicity in u. At the largest known solution the input is 457919,
which exceeds its binary component 262144. An eventual exponential saving
in the size of that input is still missing.

We use the bounded-prime-count finiteness theorem of Subbarao and Warren
through the parent library and the unitary divisor-sum product formula.
-/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3

/-- A uniform bound on the number of dyadic intervals containing a prime
whose exponent in the unitary perfect number is one. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2).card≤K

/-- A uniform bound on the number of dyadic intervals containing a prime
whose exponent in the unitary perfect number is greater than one. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p => n.factorization p≠1)).image Nat.log2).card≤K

section


/-- A product with a bounded number of integer weights cannot approach 1/2
strictly from above. The weights and their underlying primes may vary. -/
private lemma gap_above_half (k : ℕ) : ∃ δ : ℚ, 0<δ ∧ ∀ (S : Finset ℕ) (w : ℕ → ℕ),
    S.card≤k → (∀ p∈S,0<w p) →
    1/2 < ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) →
    1/2+δ ≤ ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction k with
  | zero =>
    refine ⟨1/2,by norm_num,?_⟩
    intro S w small _ _
    rw [Finset.card_eq_zero.mp (by omega : S.card=0)]
    norm_num
  | succ k ih =>
    obtain ⟨δ,dp,ind⟩ := ih
    obtain ⟨R,rb⟩ := exists_nat_gt (2/δ)
    have rpos : (0:ℚ)<(R:ℚ) := lt_trans (by positivity : (0:ℚ)<2/δ) rb
    let M := (R+1)^(k+1)
    have mp : (0:ℚ)<M := by dsimp [M]; positivity
    refine ⟨min (δ/2) (1/(2*M)),lt_min (by positivity) (by positivity),?_⟩
    intro S w card pos low
    let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
    change 1/2<∏ p∈S,f p at low
    have le1 (p : ℕ) : f p≤1 := (div_le_one (by positivity)).mpr (by linarith)
    by_cases large : ∃ p∈S, R<w p
    · obtain ⟨p,hp,wp⟩ := large
      let T := S.erase p
      let V := ∏ q∈T,f q
      have split : (∏ q∈S,f q)=f p*V := (Finset.mul_prod_erase _ _ hp).symm
      have vpos : 0≤V := Finset.prod_nonneg (fun q _ => by dsimp [f]; positivity)
      have vmax : V≤1 := Finset.prod_le_one (fun q _ => by dsimp [f]; positivity) (fun q _ => le1 q)
      have fmax := mul_le_mul_of_nonneg_right (le1 p) vpos
      rw [one_mul] at fmax
      rw [split] at low
      have tc : T.card≤k := by have z := Finset.card_erase_add_one hp; change (S.erase p).card≤k; omega
      have vb := ind T w tc (fun q hq => pos q (Finset.mem_erase.mp hq).2) (low.trans_le fmax)
      change 1/2+δ≤V at vb
      have rwp : (R:ℚ) < w p := by exact_mod_cast wp
      have loss : 1/((w p:ℚ)+1) ≤ δ/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have z := (div_lt_iff₀ dp).mp rb
        nlinarith [mul_le_mul_of_nonneg_right rwp.le dp.le]
      have fm : f p=1-1/((w p:ℚ)+1) := by dsimp [f]; field_simp; ring
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [split,fm]
      have lossV := mul_le_mul_of_nonneg_left vmax (by positivity : 0≤1/((w p:ℚ)+1))
      nlinarith only [vb,loss,lossV,min_le_left (δ/2) (1/(2*(M:ℚ)))]
    · push Not at large
      let A := ∏p∈S,w p
      let B := ∏p∈S,(w p+1)
      have bp : 0<B := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
      have bound : B≤M := calc
        _ ≤ ∏ _p∈S,(R+1) := Finset.prod_le_prod' (fun p hp => Nat.succ_le_succ (large p hp))
        _ = (R+1)^S.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) card
      have rat : (∏p∈S,f p)=(A:ℚ)/B := by simp [f,A,B,Finset.prod_div_distrib]
      rw [rat] at low
      have bpq : (0:ℚ)<B := by exact_mod_cast bp
      have gt := (lt_div_iff₀ bpq).mp low
      have integer : B<2*A := by exact_mod_cast (show (B:ℚ)<2*A by linarith)
      have unit : (B:ℚ)+1≤2*A := by exact_mod_cast integer
      have scale : 1/(2*(M:ℚ))≤1/(2*(B:ℚ)) := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 bound)
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [rat]
      apply (add_le_add le_rfl ((min_le_right _ _).trans scale)).trans
      apply (le_div_iff₀ bpq).mpr
      have cancel : (1/(2*(B:ℚ)))*(B:ℚ)=1/2 := by field_simp
      nlinarith only [unit,cancel]

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1-(∑ p∈S,1/((w p:ℚ)+1)) ≤ ∏ p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np,Finset.prod_insert np]
    let s := ∑q∈S,1/((w q:ℚ)+1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w p:ℚ)/((w p:ℚ)+1))
    have r : (w p:ℚ)/((w p:ℚ)+1)=1-1/((w p:ℚ)+1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1-(1/((w p:ℚ)+1)+s)≤_
    nlinarith [mul_nonneg nn (by positivity : 0≤1/((w p:ℚ)+1))]

private lemma reciprocal_mass_of_remaining (k : ℕ) :
    ∃ δ : ℚ, 0<δ ∧ ∀ (S T : Finset ℕ) (w : ℕ → ℕ), S.card≤k → T.Nonempty →
    (∀ p∈S∪T,0<w p) →
    (∏ p∈S,(w p:ℚ)/((w p:ℚ)+1))*(∏ p∈T,(w p:ℚ)/((w p:ℚ)+1))=1/2 →
    δ≤∑p∈T,1/((w p:ℚ)+1) := by
  classical
  obtain ⟨δ,dp,gap⟩ := gap_above_half k
  refine ⟨δ,dp,?_⟩
  intro S T w sc ne pos bal
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏p∈S,f p
  let Y := ∏p∈T,f p
  change V*Y=1/2 at bal
  have fp (p : ℕ) (hp : p∈S∪T) : 0<f p := div_pos (by exact_mod_cast pos p hp) (by positivity)
  have fl (p : ℕ) : f p<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have vp : 0<V := Finset.prod_pos (fun p hp => fp p (Finset.mem_union_left _ hp))
  have vm : V≤1 := Finset.prod_le_one (fun p hp => (fp p (Finset.mem_union_left _ hp)).le) (fun p _ => (fl p).le)
  have y1 : Y<1 := by
    have z := Finset.prod_lt_prod_of_nonempty (s:=T) (f:=f) (g:=fun _ => (1:ℚ))
      (fun p hp => fp p (Finset.mem_union_right _ hp)) (fun p _ => fl p) ne
    simpa [Y] using z
  have vhalf : 1/2<V := by nlinarith only [bal,mul_pos vp (sub_pos.mpr y1)]
  have vb := gap S w sc (fun p hp => pos p (Finset.mem_union_left _ hp)) vhalf
  change 1/2+δ≤V at vb
  let m := ∑p∈T,1/((w p:ℚ)+1)
  have mn : 0 ≤ m := Finset.sum_nonneg (fun _ _ => by positivity)
  have loss : 1-m≤Y := inverse_product_loss T w
  nlinarith only [vb,bal,mul_le_mul_of_nonneg_left loss vp.le,mul_le_mul_of_nonneg_right vm mn]

/-- The reciprocal mass of any collection of primes in one dyadic band.
This uses the elementary primorial bound from the central binomial coefficient. -/
theorem prime_reciprocal_dyadic_band (S : Finset ℕ) {j : ℕ} (hj : 0<j)
    (hp : ∀ p ∈ S, p.Prime) (band : ∀ p ∈ S, 2^j≤p ∧ p<2^(j+1)) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 4/(j:ℚ) := by
  classical
  let X := 2^(j+1)
  have sub : S ⊆ (Finset.range (X+1)).filter Nat.Prime := by
    intro p sp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (band p sp).2),hp p sp⟩
  have bound : 2^(j*S.card) ≤ 2^(4*2^j) := calc
    _ = ∏ p ∈ S, 2^j := by simp [pow_mul]
    _ ≤ ∏ p ∈ S,p := Finset.prod_le_prod' (fun p sp => (band p sp).1)
    _ ≤ primorial X := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p h _ => (Finset.mem_filter.mp h).2.one_lt.le)
    _ ≤ 4^X := primorial_le_four_pow X
    _ = _ := by dsimp [X]; rw [show (4:ℕ)=2^2 by decide,←pow_mul,pow_succ]; congr 1; ring
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  calc
    _ ≤ ∑ _p ∈ S, (1:ℚ)/(2:ℚ)^j := Finset.sum_le_sum (fun p sp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band p sp).1))
    _ = (S.card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hj)).mpr
      rw [mul_comm (S.card:ℚ)]
      exact_mod_cast c

/-- A logarithmically short shell has uniformly small reciprocal prime mass. -/
theorem prime_reciprocal_short_shell (S : Finset ℕ) {b d : ℕ} (hd : 0<d) (hdb : d≤b)
    (hp : ∀ p ∈ S, p.Prime) (band : ∀ p ∈ S, 2^b≤p ∧ p<2^(b+3+b/d)) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 16/(d:ℚ) := by
  classical
  let I := Finset.Ico b (b+3+b/d)
  have map (p : ℕ) (sp : p∈S) : p.log2 ∈ I := by
    have nonzero := (hp p sp).ne_zero
    have ⟨lo,hi⟩ := band p sp
    have lt : p.log2 < b+3+b/d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (((Nat.le_log2 nonzero).mp (le_refl p.log2)).trans_lt hi)
    exact Finset.mem_Ico.mpr ⟨(Nat.le_log2 nonzero).mpr lo,lt⟩
  have slice (j : ℕ) (ji : j ∈ I) :
      (∑ p ∈ S.filter (fun p => p.log2=j),(1:ℚ)/p) ≤ 4/(b:ℚ) := by
    have lo := (Finset.mem_Ico.mp ji).1
    apply (prime_reciprocal_dyadic_band _ (by omega : 0<j)
      (fun p sp => hp p (Finset.mem_filter.mp sp).1) ?_).trans
    · exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<b by omega)) (by exact_mod_cast lo)
    · intro p sp
      obtain ⟨sp,e⟩ := Finset.mem_filter.mp sp
      rw [←e]
      exact ⟨(Nat.le_log2 (hp p sp).ne_zero).mp (le_refl _),Nat.lt_log2_self⟩
  have summ := Finset.sum_le_sum slice
  rw [Finset.sum_fiberwise_of_maps_to map] at summ
  have card : I.card=3+b/d := by dsimp [I]; rw [Nat.card_Ico, Nat.add_assoc, Nat.add_sub_cancel_left]
  have total : (∑ _ ∈ I, (4:ℚ)/b) = ((3+b/d:ℕ):ℚ)*4/b := by
    simp [card,mul_div_assoc]
  rw [total] at summ
  apply summ.trans
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0<b by omega)) (by exact_mod_cast hd)).mpr
  have div := Nat.div_mul_le_self b d
  have arithmetic : (3+b/d)*4*d ≤ 16*b := by nlinarith
  exact_mod_cast arithmetic


private lemma bounded_when_prime_bases_small (L : ℕ) : ∃ U : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → (∀ p∈n.primeFactors, p≤L) → n≤U := by
  classical
  have finite := OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (L+1)
  obtain ⟨U,ub⟩ := finite.bddAbove
  refine ⟨U,?_⟩
  intro n h cap
  have sub : n.primeFactors ⊆ Finset.range (L+1) := fun p hp => Finset.mem_range.mpr (by have := cap p hp; omega)
  have card := Finset.card_le_card sub
  rw [Finset.card_range] at card
  exact ub ⟨h,card⟩

private lemma inverse_weight_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p∈n.primeFactors, ((p^(n.factorization p):ℕ):ℚ)/(((p^(n.factorization p):ℕ):ℚ)+1))=1/2 := by
  have num := Nat.prod_primeFactors_pow_factorization h.2.ne'
  have den := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have den' : (∏ p∈n.primeFactors,(p^(n.factorization p)+1))=2*n := by simpa only [Nat.add_comm] using den
  rw [Finset.prod_div_distrib]
  have eq1 := congrArg (Nat.cast : ℕ → ℚ) num
  have eq2 := congrArg (Nat.cast : ℕ → ℚ) den'
  push_cast at eq1 eq2
  push_cast
  rw [←eq1,eq2]
  have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
  field_simp

private lemma bounded_of_low_mass_cover (C : ℕ → Prop) (I : ℕ → ℕ → ℕ → Prop) (top : ℕ → ℕ)
    (nest : ∀ d e b p, 0<d → d≤e → I e b p → I d b p)
    (upper : ∀ d b p, 0<d → I d b p → p≤top b)
    (light : ∀ η : ℚ, 0<η → ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S, I d b p) →
      (∑ p∈S,(1:ℚ)/p)≤η)
    (k L : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ A : Finset ℕ, A.card≤k → (∀ p∈n.primeFactors, p≤L ∨ ∃ b∈A,I d b p) → n≤U := by
  classical
  induction k generalizing L with
  | zero =>
    obtain ⟨U,cap⟩ := bounded_when_prime_bases_small L
    refine ⟨1,U,by decide,?_⟩
    intro n _ h A ac cov
    have empty := Finset.card_eq_zero.mp (by omega : A.card=0)
    apply cap h
    intro p hp
    simpa [empty] using cov p hp
  | succ k ih =>
    obtain ⟨δ,dp,gap⟩ := reciprocal_mass_of_remaining (L+1)
    let η : ℚ := δ/(k+2)
    have ηp : 0<η := div_pos dp (by positivity)
    obtain ⟨D,dpD,small⟩ := light η ηp
    let L' := max L ((Finset.range D).sup top)
    obtain ⟨d,V,pd,ind⟩ := ih L'
    obtain ⟨V₀,smallbases⟩ := bounded_when_prime_bases_small L
    let e := max d D
    refine ⟨e,max V V₀,pd.trans_le (le_max_left ..),?_⟩
    intro n hc h A ac cov
    by_cases base : ∃ b∈A,b<D
    · obtain ⟨b,hb,low⟩ := base
      apply le_trans _ (le_max_left ..)
      apply ind hc h (A.erase b)
      · have := Finset.card_erase_add_one hb
        omega
      · intro p hp
        rcases cov p hp with pl | ⟨c,cm,cp⟩
        · exact Or.inl (pl.trans (le_max_left ..))
        by_cases eq : c=b
        · subst c
          have ub := upper e b p (dpD.trans_le (le_max_right ..)) cp
          exact Or.inl (ub.trans ((Finset.le_sup (f:=top) (Finset.mem_range.mpr low)).trans (le_max_right ..)))
        · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨eq,cm⟩,nest d e c p pd (le_max_left ..) cp⟩
    · push Not at base
      by_cases allsmall : ∀ p∈n.primeFactors,p≤L
      · exact (smallbases h allsmall).trans (le_max_right ..)
      push Not at allsmall
      let S := n.primeFactors.filter (fun p => p≤L)
      let T := n.primeFactors.filter (fun p => ¬p≤L)
      let w := fun p : ℕ => p^(n.factorization p)
      have sc : S.card≤L+1 := by
        have sub : S⊆Finset.range (L+1) := fun _ hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        simpa using Finset.card_le_card sub
      obtain ⟨p,pm,large⟩ := allsmall
      have ne : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨pm,by omega⟩⟩
      have pos (q : ℕ) (qm : q∈S∪T) : 0<w q := by
        have qn : q∈n.primeFactors := (Finset.mem_union.mp qm).elim (fun z => (Finset.mem_filter.mp z).1) (fun z => (Finset.mem_filter.mp z).1)
        exact pow_pos (Nat.prime_of_mem_primeFactors qn).pos _
      have balance := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p≤L) (fun p => (w p:ℚ)/((w p:ℚ)+1))
      have lower := gap S T w sc ne pos (balance.trans (inverse_weight_balance h))
      have assign (q : ℕ) (hq : q∈T) : ∃ b∈A, I e b q :=
        (cov q (Finset.mem_filter.mp hq).1).resolve_left (Finset.mem_filter.mp hq).2
      choose! B memB fits using assign
      have row (b : ℕ) (hb : b∈A) : (∑ q∈T.filter (fun q => B q=b),(1:ℚ)/q)≤η := by
        apply small hc h e b (le_max_right ..) (base b hb) _
          (fun _ hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨tm,eq⟩ := Finset.mem_filter.mp hq
        exact eq ▸ fits q tm
      have total := Finset.sum_le_sum row
      rw [Finset.sum_fiberwise_of_maps_to memB] at total
      have upperT : (∑q∈T,1/((w q:ℚ)+1))≤∑q∈T,(1:ℚ)/q := by
        apply Finset.sum_le_sum
        intro q hq
        have qm := (Finset.mem_filter.mp hq).1
        have pp := Nat.prime_of_mem_primeFactors qm
        have ep := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qm)
        have qw : q≤w q := by simpa [w] using Nat.pow_le_pow_right pp.pos (show 1≤n.factorization q from ep)
        apply one_div_le_one_div_of_le (by exact_mod_cast pp.pos)
        exact_mod_cast (show q≤w q+1 by omega)
      have low := lower.trans (upperT.trans total)
      simp only [Finset.sum_const,nsmul_eq_mul] at low
      have cq : (A.card:ℚ)≤(k:ℚ)+1 := by exact_mod_cast ac
      have high := mul_le_mul_of_nonneg_right cq ηp.le
      have product : ((k:ℚ)+2)*η=δ := by dsimp [η]; field_simp
      exfalso
      nlinarith only [low,high,product,ηp]

/-- A common positive relative width in dyadic exponents suffices for
finiteness when only a bounded number of intervals are occupied. -/
theorem bounded_of_dyadic_shell_cover (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → ∀ A : Finset ℕ, A.card≤k →
    (∀ p∈n.primeFactors, ∃ b∈A, 2^b≤p ∧ p<2^(b+3+b/d)) → n≤U := by
  classical
  let I := fun (d b p : ℕ) => 2^b≤p ∧ p<2^(b+3+b/d)
  let top := fun b : ℕ => 2^(b+3+b)
  have nest (d e b p : ℕ) (_ : 0<d) (de : d≤e) (hp : I e b p) : I d b p := by
    exact ⟨hp.1,hp.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_le_div_left de (by omega)) _))⟩
  have upper (d b p : ℕ) (_ : 0<d) (hp : I d b p) : p≤top b := by
    exact hp.2.le.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_le_self ..) _))
  have light (η : ℚ) (ηp : 0<η) : ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, True → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S,I d b p) → (∑p∈S,(1:ℚ)/p)≤η := by
    obtain ⟨D,hi⟩ := exists_nat_gt (16/η)
    have dp : (0:ℚ)<D := (by positivity : (0:ℚ)<16/η).trans hi
    have dn : 0<D := by exact_mod_cast dp
    refine ⟨D,dn,?_⟩
    intro n _ _ d b dd db S sub cap
    apply (prime_reciprocal_short_shell S dn db (fun p hp => Nat.prime_of_mem_primeFactors (sub hp))
      (fun p hp => nest D d b p dn dd (cap p hp))).trans
    exact (div_le_iff₀ dp).mpr (by have := (div_lt_iff₀ ηp).mp hi; linarith)
  obtain ⟨d,U,dp,bound⟩ := bounded_of_low_mass_cover (fun _=>True) I top nest upper light k 0
  refine ⟨d,U,dp,?_⟩
  intro n h A ac cov
  exact bound trivial h A ac (fun p hp => Or.inr (cov p hp))

/-- Allow each of at most k moving intervals to extend from x to
x^(1+1/d). For some positive d depending only on k, only finitely many unitary
perfect numbers have their prime divisors covered this way. -/
theorem bounded_of_prime_power_intervals (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → ∀ A : Finset ℕ, A.card≤k →
    (∀ p∈n.primeFactors, ∃ x∈A, x≤p ∧ p^d≤x^(d+1)) → n≤U := by
  obtain ⟨d,U,dp,bound⟩ := bounded_of_dyadic_shell_cover k
  refine ⟨d,U,dp,?_⟩
  intro n h A ac cov
  apply bound h (A.image Nat.log2) (Finset.card_image_le.trans ac)
  intro p hp
  obtain ⟨x,hx,xp,px⟩ := cov p hp
  have xn : x≠0 := by
    intro eq
    rw [eq,zero_pow (by omega)] at px
    have := pow_pos (Nat.prime_of_mem_primeFactors hp).pos d
    omega
  have lo := ((Nat.le_log2 xn).mp (le_refl x.log2)).trans xp
  have topx := Nat.lt_log2_self (n:=x)
  have lower : 2^(p.log2*d)≤p^d := by
    rw [pow_mul]; exact Nat.pow_le_pow_left ((Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mp (le_refl _)) _
  have upp : x^(d+1)<2^((x.log2+1)*(d+1)) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left topx (by omega)
  have idx := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lower.trans_lt (px.trans_lt upp))
  have mul : p.log2*d < (x.log2+3+x.log2/d)*d := by
    have v := Nat.mod_add_div x.log2 d
    have rem := Nat.mod_lt x.log2 dp
    nlinarith only [idx,v,rem,dp]
  have cut := (Nat.lt_of_mul_lt_mul_right mul)
  exact ⟨x.log2,Finset.mem_image.mpr ⟨x,hx,rfl⟩,lo,(Nat.lt_log2_self (n:=p)).trans_le
    (Nat.pow_le_pow_right (by decide) (show p.log2+1≤x.log2+3+x.log2/d by omega))⟩

private lemma count_supported_successors (N S : Finset ℕ) (j : ℕ)
    (odd : ∀ p ∈ S, Odd p) (cut : ∀ p ∈ S, p ≤ 2^(j+1))
    (supp : ∀ p ∈ S, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ N) :
    S.card ≤ (j+1)^(N.card+1) := by
  classical
  let T := insert 2 N
  let half := fun p : ℕ => (p+1)/2
  let code := fun p : ℕ => fun q : T =>
    (⟨(half p).factorization q % (j+1), Nat.mod_lt _ (by omega)⟩ : Fin (j+1))
  have twice (p : ℕ) (hp : p ∈ S) : 2*half p=p+1 := by
    obtain ⟨u,hu⟩ := odd p hp
    dsimp [half]
    omega
  have bound (p q : ℕ) (hp : p ∈ S) : (half p).factorization q < j+1 := by
    by_cases qp : q.Prime
    · have dy := cut p hp
      have e := twice p hp
      rw [pow_succ] at dy
      have pow_le : q^((half p).factorization q) ≤ half p :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (half p) q)
      have exp : 2^((half p).factorization q) ≤ 2^j :=
        ((Nat.pow_le_pow_left qp.two_le _).trans pow_le).trans (by omega)
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
  have zero (p q : ℕ) (hp : p ∈ S) (hq : q ∉ T) : (half p).factorization q=0 := by
    by_contra e
    have mem : q ∈ (half p).primeFactors := Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr e
    have q2 : q ≠ 2 := fun h => hq (h ▸ Finset.mem_insert_self _ _)
    apply hq
    apply Finset.mem_insert_of_mem
    apply supp p hp q (Nat.prime_of_mem_primeFactors mem) q2
    rw [←twice p hp]
    exact (Nat.dvd_of_mem_primeFactors mem).mul_left _
  have inj : Set.InjOn code (S : Set ℕ) := by
    intro p hp r hr heq
    have t := twice p hp
    have u := twice r hr
    have eq : half p = half r := by
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ T
      · have eq := congrArg Fin.val (congrFun heq ⟨q,hq⟩)
        simpa only [code,Nat.mod_eq_of_lt (bound p q hp),Nat.mod_eq_of_lt (bound r q hr)] using eq
      · rw [zero p q hp hq,zero r q hr hq]
    omega
  have card := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) code
    (fun p _ => Finset.mem_univ _) inj
  have ct : T.card ≤ N.card+1 := Finset.card_insert_le _ _
  exact (show S.card ≤ (j+1)^T.card by simpa [Fintype.card_fun] using card).trans
    (Nat.pow_le_pow_right (by omega) ct)

private lemma successor_band_count_of_terminal_count (P L : Finset ℕ) (g : ℕ → ℕ)
    (pos : ∀ p ∈ P, 2<p) (j bound : ℕ)
    (terminal_bound : ∀ U : Finset ℕ, U ⊆ L → (∀ p ∈ U, p≤2^(j+1)) → U.card ≤ bound)
    (child : ∀ p ∈ P\L, g p ∈ P ∧ 2*(g p-1) ≤ p-1)
    (unique : Set.InjOn g (↑(P\L) : Set ℕ)) :
    (P.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ bound := by
  classical
  let A := P.filter (fun p => p ≤ 2^(j+1))
  let R := P.filter (fun p => p ≤ 2^j)
  let B := P.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let U := A.filter (fun p => p ∈ L)
  let V := A.filter (fun p => p ∉ L)
  have splitL : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p∈L)
  have a : A.filter (fun p => p≤2^j) = R := by
    ext p
    have d : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [A,R,Finset.mem_filter]
    constructor <;> rintro ⟨h,t⟩
    · exact ⟨h.1,t⟩
    · exact ⟨⟨h,t.trans d⟩,t⟩
  have b : A.filter (fun p => ¬p≤2^j) = B := by
    ext p
    simp [A,B,and_assoc,and_comm]
  have splitB := Finset.card_filter_add_card_filter_not (s:=A) (fun p => p≤2^j)
  rw [a,b] at splitB
  have lo := terminal_bound U
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have sub (p : ℕ) (hp : p ∈ V) : p ∈ P\L := by
    obtain ⟨ha,nl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1,nl⟩
  have map (p : ℕ) (hp : p ∈ V) : g p ∈ R := by
    obtain ⟨gp,l⟩ := child p (sub p hp)
    have cut := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have gpPos := pos _ gp
    have pPos := pos _ (Finset.mem_sdiff.mp (sub p hp)).1
    rw [pow_succ] at cut
    exact Finset.mem_filter.mpr ⟨gp,by omega⟩
  have card := Finset.card_le_card_of_injOn (s:=V) (t:=R) g map
    (fun x hx y hy e => unique (sub x hx) (sub y hy) e)
  change B.card ≤ _
  omega

/-- The successor forest of simple odd prime factors has at most
(j+1)^(k+1) vertices in a dyadic band if all repeated odd primes belong
to a set of size k. The balance equation forces every chosen child to
divide n and prevents two distinct parents from choosing the same child. -/
theorem ordinary_primes_per_band_of_repeated_set {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (N : Finset ℕ)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ N → n.factorization p = 1) (j : ℕ) :
    (((n.primeFactors.erase 2).filter (fun p => p ∉ N)).filter
      (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤ (j+1)^(N.card+1) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉N)
  let F := fun p : ℕ => 1+p^n.factorization p
  let C := fun p : ℕ => ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∉N ∧ q∣p+1
  let g := fun p : ℕ => if t : C p then t.choose else 1
  let L := P.filter (fun p => ¬C p)
  have data (p : ℕ) (pm : p ∈ P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ F p=p+1 := by
    obtain ⟨ez,nN⟩ := Finset.mem_filter.mp pm
    obtain ⟨p2,pf⟩ := Finset.mem_erase.mp ez
    exact ⟨pf,Nat.prime_of_mem_primeFactors pf,p2,by simp [F,simple p pf p2 nN,add_comm]⟩
  have pos (p : ℕ) (pm : p∈P) : 2<p := by
    obtain ⟨_,pp,p2,_⟩ := data p pm
    have := pp.two_le
    omega
  have edge (p : ℕ) (pm : p∈P\L) : (g p).Prime ∧ g p≠2 ∧ g p∉N ∧ g p∣p+1 := by
    obtain ⟨m,nl⟩ := Finset.mem_sdiff.mp pm
    have c : C p := by by_contra nc; exact nl (Finset.mem_filter.mpr ⟨m,nc⟩)
    simpa only [g,dif_pos c] using c.choose_spec
  have bal : (∏p∈n.primeFactors,F p)=2*n := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have belongs (p : ℕ) (pm : p∈P\L) : g p∈P := by
    obtain ⟨pp,p2,nN,dvd⟩ := edge p pm
    obtain ⟨pf,_,_,form⟩ := data p (Finset.mem_sdiff.mp pm).1
    rw [←form] at dvd
    have total := dvd.trans (Finset.dvd_prod_of_mem F pf)
    rw [bal] at total
    have dn := (pp.dvd_mul.mp total).resolve_left
      (fun dt => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dt))
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pp,dn,h.2.ne'⟩⟩,nN⟩
  apply successor_band_count_of_terminal_count P L g pos j
  · intro U sub cut
    refine count_supported_successors N U j ?_ cut ?_
    · intro p hp
      obtain ⟨_,pp,p2,_⟩ := data p (Finset.mem_filter.mp (sub hp)).1
      exact pp.odd_of_ne_two p2
    · intro p hp q qp q2 dvd
      by_contra nN
      exact (Finset.mem_filter.mp (sub hp)).2 ⟨q,qp,q2,nN,dvd⟩
  · intro p pm
    refine ⟨belongs p pm,?_⟩
    obtain ⟨cp,c2,_,cd⟩ := edge p pm
    obtain ⟨_,pp,p2,_⟩ := data p (Finset.mem_sdiff.mp pm).1
    have two : 2∣p+1 := by obtain ⟨i,hi⟩ := pp.odd_of_ne_two p2; omega
    have cop := (Nat.coprime_primes Nat.prime_two cp).mpr c2.symm
    have lo := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd two cd)
    have := cp.two_le
    omega
  · intro x hx y hy same
    by_contra ne
    obtain ⟨cp,c2,cN,dx⟩ := edge x hx
    obtain ⟨_,_,_,dy⟩ := edge y hy
    obtain ⟨xf,_,_,fx⟩ := data x (Finset.mem_sdiff.mp hx).1
    obtain ⟨yf,_,_,fy⟩ := data y (Finset.mem_sdiff.mp hy).1
    rw [←fx] at dx
    rw [←fy,←same] at dy
    have subset : ({x,y}:Finset ℕ) ⊆ n.primeFactors := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact xf
      · exact yf
    have pair := Finset.prod_dvd_prod_of_subset _ _ F subset
    rw [Finset.prod_pair ne,bal] at pair
    have sq : (g x)^2 ∣ 2*n := by simpa only [pow_two] using (mul_dvd_mul dx dy).trans pair
    have nz : 2*n≠0 := mul_ne_zero (by decide) h.2.ne'
    have exp := (cp.pow_dvd_iff_le_factorization nz).mp sq
    have n2 : ¬g x∣2 := fun dv => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dv)
    rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd n2,zero_add] at exp
    have one := simple (g x) (data _ (belongs x hx)).1 c2 cN
    omega

/-- A uniform bound including the repeated primes and 2 itself. -/
theorem all_primes_per_band_of_repeated_set {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (N : Finset ℕ) (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ N → n.factorization p = 1)
    {k : ℕ} (cap : N.card≤k) (j : ℕ) :
    (n.primeFactors.filter (fun p => 2^j<p ∧ p≤2^(j+1))).card ≤
      (k+2)*(j+1)^(k+1) := by
  classical
  let A := n.primeFactors.filter (fun p => 2^j<p ∧ p≤2^(j+1))
  let B := ((n.primeFactors.erase 2).filter (fun p => p ∉ N)).filter
      (fun p => 2^j<p ∧ p≤2^(j+1))
  have sub : A ⊆ B ∪ insert 2 N := by
    intro p hp
    obtain ⟨pf,band⟩ := Finset.mem_filter.mp hp
    by_cases t : p ∈ insert 2 N
    · exact Finset.mem_union_right _ t
    · apply Finset.mem_union_left
      simp only [Finset.mem_insert,not_or] at t
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨t.1,pf⟩,t.2⟩,band⟩
  have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have r := Finset.card_insert_le 2 N
  have t := (ordinary_primes_per_band_of_repeated_set h N simple j).trans
    (Nat.pow_le_pow_right (by omega) (show N.card+1≤k+1 by omega))
  have one : 1 ≤ (j+1)^(k+1) := Nat.one_le_pow _ _ (by omega)
  change B.card ≤ _ at t
  change A.card ≤ _
  nlinarith [Nat.mul_le_mul_left (k+1) one]

/-- The total reciprocal mass above a cutoff tends uniformly to zero over
unitary perfect numbers with a bounded number of repeated odd primes.
Their values and their multiplicities may vary freely. -/
theorem uniform_prime_reciprocal_tail_of_bounded_repeated (k : ℕ) {ε : ℝ} (εpos : 0<ε) :
    ∃ H : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n → ∀ N : Finset ℕ, N.card≤k →
      (∀ p ∈ n.primeFactors, p≠2 → p∉N → n.factorization p=1) →
      (∑ p ∈ n.primeFactors.filter (fun p => H<p), (1:ℝ)/p) < ε := by
  classical
  let f := fun i : ℕ => (i:ℝ)^(k+1)*(1/2:ℝ)^i*(2*(k+2))
  have summ : Summable f :=
    (summable_pow_mul_geometric_of_norm_lt_one (k+1) (r:=(1/2:ℝ)) (by norm_num)).mul_right _
  obtain ⟨F,vanish⟩ := summable_iff_vanishing_norm.mp summ ε εpos
  let t := F.sup id+1
  refine ⟨2^t,?_⟩
  intro n h N cap simple
  let S := n.primeFactors.filter (fun p => 2^t<p)
  let b := fun p : ℕ => (p-1).log2+1
  let I := S.image b
  have band (p : ℕ) (hp : p ∈ S) :
      2^((p-1).log2)<p ∧ p≤2^((p-1).log2+1) := by
    have pp := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have lo := (Nat.le_log2 (by omega : p-1≠0)).mp (le_refl (p-1).log2)
    have hi := Nat.lt_log2_self (n:=p-1)
    omega
  have dis : Disjoint I F := Finset.disjoint_left.mpr (by
    intro i hi fi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have gt := (Finset.mem_filter.mp hp).2
    have le := (band p hp).2
    have low : t < b p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (show 2^t<2^(b p) from gt.trans_le le)
    have := Finset.le_sup (f:=id) fi
    dsimp [t] at low
    change b p ≤ F.sup id at this
    omega)
  have bound (i : ℕ) (hi : i ∈ I) :
      (∑ p ∈ S.filter (fun p => b p=i), (1:ℝ)/p) ≤ f i := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    let j := (p-1).log2
    let A := S.filter (fun r => b r=b p)
    have j_eq (r : ℕ) (hr : r ∈ A) : (r-1).log2=j :=
      Nat.add_right_cancel (Finset.mem_filter.mp hr).2
    have sub : A ⊆ n.primeFactors.filter (fun r => 2^j<r ∧ r≤2^(j+1)) := by
      intro r hr
      obtain ⟨sr,_⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp sr).1, j_eq r hr ▸ band r sr⟩
    have count := (Finset.card_le_card sub).trans (all_primes_per_band_of_repeated_set h N simple cap j)
    have term (r : ℕ) (hr : r∈A) : (1:ℝ)/r ≤ (1/2:ℝ)^j := by
      rw [div_pow,one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Finset.mem_filter.mp (sub hr)).2.1.le
    calc
      _ ≤ ∑ r ∈ A, (1/2:ℝ)^j := Finset.sum_le_sum term
      _ = A.card*(1/2:ℝ)^j := by simp
      _ ≤ ((k:ℝ)+2)*((j:ℝ)+1)^(k+1)*(1/2:ℝ)^j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast count
      _ = f (b p) := by dsimp [f,b,j]; push_cast; rw [pow_succ]; ring
  have sm := Finset.sum_le_sum bound
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem b hp)] at sm
  have nonneg : 0≤∑ i ∈ I,f i := Finset.sum_nonneg (by intro i _; dsimp [f]; positivity)
  exact sm.trans_lt (by simpa [Real.norm_eq_abs,abs_of_nonneg nonneg] using vanish I dis)

theorem uniform_prime_tail_of_repeated_count (k : ℕ) {ε : ℝ} (εpos : 0<ε) :
    ∃ H : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)).card ≤ k →
      (∑ p ∈ n.primeFactors.filter (fun p => H<p), (1:ℝ)/p) < ε := by
  obtain ⟨H,bound⟩ := uniform_prime_reciprocal_tail_of_bounded_repeated k εpos
  refine ⟨H,fun {n} h cap => bound h _ cap ?_⟩
  intro p pf p2 outside
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  have small : ¬2≤n.factorization p := fun large => outside (Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr large⟩)
  omega


/-- For boundedly many repeated odd primes, the intervals covering all the
simple odd primes may have any prescribed upper-end function. Neither the
repeated primes nor the interval endpoints are fixed in advance. -/
theorem bounded_repeated_and_simple_intervals (r k : ℕ) (F : ℕ → ℕ) :
    ∃ U : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r →
      (∃ A : Finset ℕ, A.card≤k ∧ ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 →
        ∃ b∈A, b≤p ∧ p≤F b) → n≤U := by
  classical
  let C := fun n : ℕ => ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r
  let I := fun (_ b p : ℕ) => b≤p ∧ p ≤ max b (F b)
  have light (η : ℚ) (ηp : 0<η) : ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S,I d b p) → (∑p∈S,(1:ℚ)/p)≤η := by
    obtain ⟨H,tail⟩ := uniform_prime_tail_of_repeated_count r (by exact_mod_cast ηp : (0:ℝ)<(η:ℝ))
    refine ⟨H+1,by omega,?_⟩
    intro n nr h d b _ hb S sub fits
    have inside : S ⊆ n.primeFactors.filter (fun p => H<p) :=
      fun p hp => Finset.mem_filter.mpr ⟨sub hp,hb.trans (fits p hp).1⟩
    have m := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℝ)/p) inside
      (fun _ _ _ => by positivity)).trans (tail h nr).le
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact m
  obtain ⟨d,U,_,bound⟩ := bounded_of_low_mass_cover C I (fun b => max b (F b))
    (fun _ _ _ _ _ _ z => z) (fun _ _ _ _ z => z.2) light (k+r+1) 0
  refine ⟨U,?_⟩
  rintro n h nr ⟨A,ac,cover⟩
  let N := (n.primeFactors.erase 2).filter (fun p => p^2∣n)
  apply bound nr h (insert 2 (A∪N))
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add ac nr)) 1)
  · intro p pf
    apply Or.inr
    by_cases p2 : p=2
    · subst p; exact ⟨_,Finset.mem_insert_self ..,le_rfl,le_max_left ..⟩
    by_cases sq : p^2∣n
    · have pn : p∈N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,sq⟩
      exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_union_right _ pn),le_rfl,le_max_left ..⟩
    have pp := Nat.prime_of_mem_primeFactors pf
    have positive := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have e := (pp.pow_dvd_iff_le_factorization h.2.ne').not.mp sq
    obtain ⟨b,bm,lo,up⟩ := cover p pf p2 (by omega)
    exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_union_left _ bm),lo,up.trans (le_max_right ..)⟩

private lemma choose_ordered_cover (far : ℕ → ℕ → Prop) (P : Finset ℕ)
    (self : ∀ x∈P, ¬far x x) :
    ∃ T ⊆ P, (∀ x∈T, ∀ y∈T, x<y → far x y) ∧
      ∀ p∈P, ∃ x∈T, x≤p ∧ ¬far x p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · let x := P.min' ne
      have xm : x∈P := P.min'_mem ne
      let R := P.filter (far x)
      have rx : x∉R := fun m => self x xm (Finset.mem_filter.mp m).2
      obtain ⟨T,sub,sep,cov⟩ := ih R ((Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr ⟨x,xm,rx⟩)
        (fun p hp => self p (Finset.mem_filter.mp hp).1)
      refine ⟨insert x T,Finset.insert_subset xm (sub.trans (Finset.filter_subset ..)),?_,?_⟩
      · intro a ha b hb ab
        rcases Finset.mem_insert.mp ha with rfl | at'
        · rcases Finset.mem_insert.mp hb with rfl | bt
          · omega
          · exact (Finset.mem_filter.mp (sub bt)).2
        · rcases Finset.mem_insert.mp hb with rfl | bt
          · exact (not_lt_of_ge (P.min'_le a (Finset.mem_filter.mp (sub at')).1) ab).elim
          · exact sep a at' b bt ab
      · intro p hp
        by_cases outside : far x p
        · obtain ⟨a,am,lo,up⟩ := cov p (Finset.mem_filter.mpr ⟨hp,outside⟩)
          exact ⟨a,Finset.mem_insert_of_mem am,lo,up⟩
        · exact ⟨x,Finset.mem_insert_self ..,P.min'_le p hp,outside⟩
    · have nil := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      simp

/-- For all unitary perfect numbers, sufficiently large candidates have
many prime divisors separated by a fixed power greater than one. -/
theorem power_separated_primes_of_large (k : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → U<n →
    ∃ T ⊆ n.primeFactors, k<T.card ∧ ∀ x∈T, ∀ y∈T, x<y → x^(d+1)<y^d := by
  obtain ⟨d,U,dp,bound⟩ := bounded_of_prime_power_intervals k
  refine ⟨d,U,dp,?_⟩
  intro n h large
  obtain ⟨T,sub,sep,cov⟩ := choose_ordered_cover (fun x y => x^(d+1)<y^d) n.primeFactors
    (fun p hp => not_lt_of_ge (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_succ d)))
  refine ⟨T,sub,?_,sep⟩
  by_contra! small
  exact (not_le_of_gt large) (bound h T small (fun p hp => by simpa only [not_lt] using cov p hp))

/-- With boundedly many repeated odd primes, arbitrarily many separated simple
odd primes must already occur below a cutoff independent of the candidate.
The prescribed separation and the starting point can both be arbitrary. -/
theorem separated_simple_primes_below_of_repeated_count (r k L : ℕ) (F : ℕ → ℕ) :
    ∃ B U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ((n.primeFactors.erase 2).filter (fun p => p^2∣n)).card≤r → U<n →
      ∃ T ⊆ n.primeFactors, k<T.card ∧
        (∀ p∈T, p≠2 ∧ n.factorization p=1 ∧ L<p ∧ p≤B) ∧
        (∀ x∈T, ∀ y∈T, x<y → F x<y) := by
  classical
  by_contra! fail
  have bad (b : ℕ) := fail b b
  choose N good rep large misses using bad
  let G (b : ℕ) := max (max L (N b)) (max b (F b))
  obtain ⟨U,cap⟩ := bounded_repeated_and_simple_intervals r (k+2) G
  let n := N U
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1 ∧ L<p ∧ p≤U)
  obtain ⟨T,sub,sep,cov⟩ := choose_ordered_cover (fun x y => max x (F x)<y) P
    (fun x _ => not_lt_of_ge (le_max_left ..))
  have subset : T ⊆ n.primeFactors := sub.trans (Finset.filter_subset ..)
  have small : T.card≤k := by
    by_contra! many
    have neg := misses U T subset many (fun p hp => (Finset.mem_filter.mp (sub hp)).2)
    obtain ⟨x,hx,y,hy,xy,le⟩ := neg
    exact (not_lt_of_ge le) ((le_max_right ..).trans_lt (sep x hx y hy xy))
  apply (not_le_of_gt (large U))
  apply cap (good U) (rep U)
  refine ⟨insert 0 (insert U T),?_,?_⟩
  · have h₁ := Finset.card_insert_le 0 (insert U T)
    have h₂ := Finset.card_insert_le U T
    omega
  · intro p hp p2 ps
    by_cases lo : p≤L
    · exact ⟨0,Finset.mem_insert_self ..,Nat.zero_le _,lo.trans ((le_max_left ..).trans (le_max_left ..))⟩
    by_cases hi : U<p
    · have pn : p≤N U := Nat.le_of_dvd (good U).2 (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨U,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hi.le,pn.trans ((le_max_right ..).trans (le_max_left ..))⟩
    obtain ⟨x,hx,xp,up⟩ := cov p (Finset.mem_filter.mpr ⟨hp,p2,ps,by omega,by omega⟩)
    exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),xp,(le_of_not_gt up).trans (le_max_right ..)⟩


/-- Bounding the number of occupied dyadic prime intervals is enough for
finiteness, even if individual intervals contain arbitrarily many primes. -/
theorem finite_of_occupied_dyadic_bands (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.image Nat.log2).card≤k}.Finite := by
  obtain ⟨d,U,_,bound⟩ := bounded_of_dyadic_shell_cover k
  apply (Set.finite_Iic U).subset
  rintro n ⟨h,card⟩
  apply bound h (n.primeFactors.image Nat.log2) card
  intro p hp
  refine ⟨p.log2,Finset.mem_image_of_mem _ hp,(Nat.le_log2 (Nat.prime_of_mem_primeFactors hp).ne_zero).mp (le_refl _),?_⟩
  exact (Nat.lt_log2_self (n:=p)).trans_le (Nat.pow_le_pow_right (by decide) ((show p.log2+1≤p.log2+3 by omega).trans (Nat.le_add_right _ _)))

/-- The complete conjecture holds exactly when the count of occupied
dyadic prime intervals is uniformly bounded. -/
theorem finite_unitary_perfect_iff_dyadic_bands :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔ ∃ k : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → (n.primeFactors.image Nat.log2).card≤k := by
  constructor
  · intro fin
    obtain ⟨k,bound⟩ := (fin.image (fun n => (n.primeFactors.image Nat.log2).card)).bddAbove
    exact ⟨k,fun n h => bound ⟨n,h,rfl⟩⟩
  · rintro ⟨k,bound⟩
    exact (finite_of_occupied_dyadic_bands k).subset (fun n h => ⟨h,bound n h⟩)

private lemma odd_square_loss (S : Finset ℕ) (w : ℕ → ℕ) {t : ℕ} (ht : 0<t)
    (odd : ∀ p ∈ S, Odd p) (cut : ∀ p ∈ S, 2*t+1≤p)
    (sq : ∀ p ∈ S, p^2≤w p) :
    (∑ p ∈ S, 1/((w p:ℚ)+1)) ≤ 1/(4*(t:ℚ)) := by
  classical
  let b := fun p : ℕ => p/2-t
  let u := fun i : ℕ => 1/(4*((t:ℚ)+i))
  have shape (p : ℕ) (sp : p∈S) : p=2*(t+b p)+1 := by
    obtain ⟨m,hm⟩ := odd p sp
    have := cut p sp
    dsimp [b]
    omega
  have inj : Set.InjOn b (S:Set ℕ) := by
    intro p hp q hq e
    rw [shape p hp,e,←shape q hq]
  have dec (i : ℕ) : 0≤u i-u (i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have point (p : ℕ) (sp : p∈S) : 1/((w p:ℚ)+1) ≤ u (b p)-u (b p+1) := by
    let v : ℚ := (t:ℚ)+b p
    have vp : 0<v := by dsimp [v]; positivity
    have q : (p:ℚ) = 2*v+1 := by dsimp [v]; exact_mod_cast shape p sp
    have le : (p:ℚ)^2≤w p := by exact_mod_cast sq p sp
    calc
      _ ≤ 1/(4*v*(v+1)) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [q,le])
      _ = _ := by
        change 1/(4*v*(v+1))=1/(4*v)-1/(4*((t:ℚ)+((b p+1:ℕ):ℚ)))
        rw [Nat.cast_add,Nat.cast_one,←add_assoc]
        change 1/(4*v*(v+1))=1/(4*v)-1/(4*(v+1))
        field_simp; ring
  let B := S.image b
  let m := B.sup id+1
  have sub : B ⊆ Finset.range m := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (u i-u (i+1)))=u 0-u n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  calc
    _ ≤ ∑ p ∈ S, (u (b p)-u (b p+1)) := Finset.sum_le_sum point
    _ = ∑ i ∈ B, (u i-u (i+1)) := (Finset.sum_image (f:=fun i => u i-u (i+1)) inj).symm
    _ ≤ ∑ i ∈ Finset.range m, (u i-u (i+1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => dec i)
    _ ≤ _ := by rw [tel]; have : 0≤u m := by dsimp [u]; positivity
                simpa [u] using sub_le_self (u 0) this

private lemma odd_inverse_product_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let w := fun p : ℕ => p^n.factorization p
    let V := ∏ p∈n.primeFactors.erase 2,(w p:ℚ)/((w p:ℚ)+1)
    V ≤ (1+1/(2:ℚ)^n.factorization 2)/2 ∧ V≤3/4 := by
  classical
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏ p∈n.primeFactors.erase 2,f p
  have num : (∏ p∈n.primeFactors,(w p:ℚ))=n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq h.2.ne'
  have den : (∏ p∈n.primeFactors,((w p:ℚ)+1))=2*n := by
    simpa only [add_comm] using (show (∏p∈n.primeFactors,(1+(w p:ℚ)))=2*n by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R4.balance_eq h)
  have bal : (∏ p∈n.primeFactors,f p)=1/2 := by
    rw [show (∏ p∈n.primeFactors,f p)=(∏ p∈n.primeFactors,(w p:ℚ))/(∏ p∈n.primeFactors,((w p:ℚ)+1)) from Finset.prod_div_distrib ..,num,den]
    have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
    field_simp
  change V ≤ _ ∧ V ≤ _
  by_cases h2 : 2∈n.primeFactors
  · have epos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors h2)
    have wn : 2 ≤ w 2 := Nat.le_self_pow (by omega) _
    have wr : (2:ℚ) ≤ w 2 := by exact_mod_cast wn
    have wp : (0:ℚ)<w 2 := by linarith
    rw [←Finset.mul_prod_erase _ _ h2] at bal
    change (w 2:ℚ)/((w 2:ℚ)+1)*V = 1/2 at bal
    have veq : V=(1+1/(w 2:ℚ))/2 := by
      field_simp at bal ⊢
      linarith
    rw [veq]
    exact ⟨by simp [w],by have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) wr; linarith⟩
  · have v : V=1/2 := by simpa [V,Finset.erase_eq_of_notMem h2] using bal
    rw [v]
    constructor
    · linarith [show 0≤1/(2:ℚ)^n.factorization 2 by positivity]
    · norm_num


private def squareInverse (p : ℕ) : ℚ := (p:ℚ)^2/((p:ℚ)^2+1)
private def simpleAdjustment (p : ℕ) : ℚ := ((p:ℚ)^2+1)/((p:ℚ)*((p:ℚ)+1))

private lemma adjust_le_one {p : ℕ} (hp : 1≤p) : simpleAdjustment p≤1 := by
  have h : (1:ℚ)≤p := by exact_mod_cast hp
  apply (div_le_one (by positivity : 0<(p:ℚ)*(p+1))).mpr
  nlinarith

private lemma square_inverse_lower (P : Finset ℕ) (odd : ∀ p∈P, p.Prime ∧ p≠2) :
    (8198:ℚ)/10000 ≤ ∏p∈P, squareInverse p := by
  classical
  let C := (Finset.range 101).filter (fun p => p.Prime ∧ p≠2)
  let A := P.filter (fun p => p<101)
  let B := P.filter (fun p => ¬p<101)
  have sub : A ⊆ C := fun p m => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp m).2,odd p (Finset.mem_filter.mp m).1⟩
  have le := Finset.prod_le_prod_of_subset_of_le_one (f:=squareInverse) sub
    (fun p _ => by dsimp [squareInverse]; positivity)
    (fun p _ _ => by dsimp [squareInverse]; apply (div_le_one (by positivity)).mpr; linarith)
  have tail := odd_square_loss B (fun p => p^2) (t:=50) (by decide)
    (fun p m => (odd p (Finset.mem_filter.mp m).1).1.odd_of_ne_two (odd p (Finset.mem_filter.mp m).1).2)
    (fun p m => by have := (Finset.mem_filter.mp m).2; omega) (fun _ _ => le_rfl)
  have inv := inverse_product_loss B (fun p => p^2)
  push_cast at inv tail
  have b : (199:ℚ)/200 ≤ ∏p∈B,squareInverse p := by dsimp [squareInverse]; linarith
  have cert : (8198:ℚ)/10000 ≤ (∏p∈C,squareInverse p)*(199/200) := by decide +kernel
  exact cert.trans ((mul_le_mul le b (by norm_num) (Finset.prod_nonneg (fun p _ => by dsimp [squareInverse]; positivity))).trans_eq
    (Finset.prod_filter_mul_prod_filter_not ..))

private lemma large_band_reciprocal (P : Finset ℕ) {j : ℕ} (big : 11≤j)
    (prime : ∀ p∈P, p.Prime) (band : ∀ p∈P, 2^j≤p ∧ p<2^(j+1)) :
    (∑p∈P,(1:ℚ)/p) ≤ 2/(j:ℚ) := by
  classical
  let x := 2^j
  have composite : ¬Nat.Prime x := by
    intro pr
    change (2^j).Prime at pr
    have hle := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow (dvd_refl (2^j)))
    have large := Nat.pow_le_pow_right (by decide : 0<2) big
    norm_num at large
    omega
  have dv : (∏p∈P,p) ∣ (x+x).choose x := Finset.prod_primes_dvd _ (fun p m => (prime p m).prime)
    (fun p m => by
      have gt : x<p := lt_of_le_of_ne (band p m).1 (fun eq => composite (eq ▸ prime p m))
      have hi := (band p m).2
      rw [pow_succ] at hi
      exact (prime p m).dvd_choose_add gt gt (by change p≤2^j+2^j; omega))
  have ub : 2^(j*P.card) ≤ 2^(x+x) := calc
    _ = ∏_p∈P, x := by simp [x,pow_mul]
    _ ≤ ∏p∈P,p := Finset.prod_le_prod' fun p m => (band p m).1
    _ ≤ (x+x).choose x := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right x x)) dv
    _ ≤ _ := Nat.choose_le_two_pow .. 
  have count := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ub
  calc
    _ ≤ ∑_p∈P, (1:ℚ)/x := Finset.sum_le_sum fun p m => one_div_le_one_div_of_le (by dsimp [x]; positivity) (by exact_mod_cast (band p m).1)
    _ = (P.card:ℚ)/x := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by dsimp [x]; positivity) (by exact_mod_cast (show 0<j by omega))).mpr
      rw [mul_comm (P.card:ℚ)]
      exact_mod_cast (show j*P.card≤2*x by omega)

private def oddBand (j : ℕ) := (Finset.Ico (2^j) (2^(j+1))).filter (fun p => Nat.Prime p ∧ p≠2)
private def bandFloor (j : ℕ) : ℚ := if j=2 then 65/84 else 8135/10000

private def wheelScore (p : ℕ) := if p.Coprime 210 then 10000/p+1 else 0
private def wheelTotal (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => wheelTotal x b + wheelScore (x+b)
private lemma wheelTotal_eq (x b : ℕ) : wheelTotal x b = ∑ p ∈ Finset.Ico x (x+b), wheelScore p := by
  induction b with
  | zero => simp [wheelTotal]
  | succ b ih =>
    rw [wheelTotal,ih,Nat.add_succ,Finset.sum_Ico_succ_top (Nat.le_add_right ..)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma adjustment_band (P : Finset ℕ) (j : ℕ)
    (odd : ∀ p∈P, p.Prime ∧ p≠2) (band : ∀ p∈P, 2^j≤p ∧ p<2^(j+1)) :
    bandFloor j ≤ ∏p∈P,simpleAdjustment p := by
  classical
  have sub : P ⊆ oddBand j := fun p m => Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (band p m),odd p m⟩
  by_cases tiny : j<5
  · have cert : bandFloor j ≤ ∏p∈oddBand j,simpleAdjustment p := by interval_cases j <;> decide +kernel
    exact cert.trans (Finset.prod_le_prod_of_subset_of_le_one sub (fun p _ => by dsimp [simpleAdjustment]; positivity)
      (fun p m _ => adjust_le_one (Finset.mem_filter.mp m).2.1.one_lt.le))
  have mass : (∑p∈P,(1:ℚ)/p)≤1865/10000 := by
    by_cases big : 11≤j
    · apply (large_band_reciprocal P big (fun p m => (odd p m).1) band).trans
      apply (div_le_iff₀ (by exact_mod_cast (show 0<j by omega) : (0:ℚ)<j)).mpr
      have : (11:ℚ)≤j := by exact_mod_cast big
      linarith
    let w := fun p : ℕ => 10000/p+1
    have wt : ∀ p∈P, (1:ℚ)/p ≤ (w p:ℚ)/10000 := by
      intro p m
      have pp := (odd p m).1.pos
      have rem := Nat.mod_lt 10000 pp
      have div := Nat.mod_add_div 10000 p
      have z : 10000≤w p*p := by dsimp [w]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (10000/p) p]; omega
      apply (div_le_div_iff₀ (by exact_mod_cast pp) (by norm_num)).mpr
      exact_mod_cast (by simpa using z : 1*10000≤w p*p)
    have jj : 5≤j := by omega
    have jj' : j≤10 := by omega
    have cert : wheelTotal (2^j) (2^j)≤1865 := by interval_cases j <;> decide +kernel
    have lower := Nat.pow_le_pow_right (by decide : 0<2) jj
    have weight (p : ℕ) (pm : p∈P) : w p=wheelScore p := by
      have pp := (odd p pm).1
      have lo := (band p pm).1
      have large : 7<p := by norm_num at lower; omega
      have nd (q : ℕ) (pos : 0<q) (small : q≤7) : ¬p∣q := fun dv => by have := Nat.le_of_dvd pos dv; omega
      have cop : p.Coprime 210 := pp.coprime_iff_not_dvd.mpr (by
        change ¬p∣2*3*5*7
        simp only [pp.dvd_mul]
        exact fun h => by rcases h with ((h|h)|h)|h <;> exact nd _ (by decide) (by decide) h)
      simp [wheelScore,cop,w]
    have inclusion : P ⊆ Finset.Ico (2^j) (2^j+2^j) := fun p pm =>
      Finset.mem_Ico.mpr ⟨(band p pm).1,by simpa [pow_succ,Nat.mul_two] using (band p pm).2⟩
    have cnt : (∑p∈P,w p)≤1865 := calc
      _ = ∑p∈P,wheelScore p := Finset.sum_congr rfl weight
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (f:=wheelScore) inclusion (by intros; omega)).trans ((wheelTotal_eq ..) ▸ cert)
    calc
      _ ≤ ∑p∈P,(w p:ℚ)/10000 := Finset.sum_le_sum wt
      _ = (∑p∈P,(w p:ℚ))/10000 := by rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by norm_num)
  have loss := inverse_product_loss P id
  have m := Finset.sum_le_sum (fun p (hp : p∈P) => one_div_le_one_div_of_le
    (by exact_mod_cast (odd p hp).1.pos : (0:ℚ)<p) (show (p:ℚ)≤p+1 by linarith))
  simp only [id_eq] at loss
  have low : (8135:ℚ)/10000 ≤ ∏p∈P,(p:ℚ)/(p+1) := by linarith
  rw [bandFloor,if_neg (by omega : j≠2)]
  apply low.trans (Finset.prod_le_prod (fun p _ => by positivity) (fun p m => ?_))
  have hp := (odd p m).1.pos
  apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℚ)<p*(p+1))).mpr
  nlinarith


/-- Possible products of a bounded number of distinct odd components with a
specified remaining abundancy. A branch stops once its least component alone
would already make even the maximum remaining product too small. -/
private def componentProducts : ℕ → ℕ → ℚ → Finset ℕ
  | 0, _, r => if r=1 then {1} else ∅
  | k+1, lo, r =>
    if r=1 then {1} else
    if k=0 then
      let q := ⌈1/(r-1)⌉₊
      if lo≤q ∧ q%2=1 ∧ 1+1/(q:ℚ)=r then {q} else ∅
    else
    let hi := ⌈(2:ℚ)^(k+1)/(r-1)⌉₊
    let choices := (Finset.Icc lo hi).filter (fun q : ℕ => q%2=1 ∧ r≤(1+1/(q:ℚ))^(k+1))
    choices.biUnion fun q => (componentProducts k (q+1) (r/(1+1/(q:ℚ)))).image (q*·)

private lemma componentProducts_sound (k lo : ℕ) (r : ℚ) (S : Finset ℕ)
    (card : S.card≤k) (pos : ∀ q∈S, 0<q) (low : ∀ q∈S, lo≤q)
    (odd : ∀ q∈S, q%2=1) (rat : ∏q∈S,(1+1/(q:ℚ))=r) :
    (∏q∈S,q) ∈ componentProducts k lo r := by
  classical
  induction k generalizing lo r S with
  | zero =>
    have nil := Finset.card_eq_zero.mp (by omega : S.card=0)
    subst S; simp_all [componentProducts]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with nil | ne
    · subst S; simp_all [componentProducts]
    let q := S.min' ne
    have qm : q∈S := S.min'_mem ne
    have least : ∀p∈S,q≤p := fun p m => S.min'_le p m
    have pq : (0:ℚ)<q := by exact_mod_cast pos q qm
    have one : 1<r := by
      rw [←rat,←Finset.mul_prod_erase S _ qm]
      have := OMA.R_Erdos1052_erdos_1052_R4.one_le_prod_aux (S.erase q)
      have : (0:ℚ)<1/q := by positivity
      nlinarith
    by_cases last : k=0
    · subst k
      have er : S.erase q=∅ := Finset.card_eq_zero.mp (by have := Finset.card_erase_add_one qm; omega)
      have single : S={q} := by rw [←Finset.insert_erase qm,er]; rfl
      have qr : 1+1/(q:ℚ)=r := by simpa [single] using rat
      have val : ⌈1/(r-1)⌉₊=q := by
        rw [←qr]; simp
      rw [componentProducts,if_neg (ne_of_gt one),if_pos rfl,val,if_pos ⟨low q qm,odd q qm,qr⟩,single]
      simp
    have upper := OMA.R_Erdos1052_erdos_1052_R4.min_le_bound ⟨card,pos,rat⟩ qm least
    have sharp : r ≤ (1+1/(q:ℚ))^(k+1) := by
      calc
        _ ≤ ∏_p∈S,(1+1/(q:ℚ)) := by
          rw [←rat]
          exact Finset.prod_le_prod (fun p m => by positivity) (fun p m =>
            add_le_add_right (one_div_le_one_div_of_le pq (by exact_mod_cast least p m)) _)
        _ = _ ^ S.card := by simp
        _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) card
    rw [componentProducts,if_neg (ne_of_gt one),if_neg last]
    apply Finset.mem_biUnion.mpr
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low q qm,upper⟩,odd q qm,sharp⟩,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨∏p∈S.erase q,p,?_,Finset.mul_prod_erase S (fun p : ℕ => p) qm⟩
    apply ih
    · have := Finset.card_erase_add_one qm; omega
    · exact fun p m => pos p (Finset.mem_erase.mp m).2
    · intro p m; have h := Finset.mem_erase.mp m
      have := least p h.2; omega
    · exact fun p m => odd p (Finset.mem_erase.mp m).2
    · apply (eq_div_iff (by positivity : (1+1/(q:ℚ))≠0)).mpr
      simpa only [mul_comm] using ((Finset.mul_prod_erase S (fun p : ℕ => (1+1/(p:ℚ))) qm).trans rat)

-- A unitary perfect n has at most v_2(n) + 1 odd prime factors.
private theorem odd_card_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
/-- Complete enumeration of the cases in which the binary component is at most 16. -/
theorem classify_binary_exponent_at_most_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 ≤ 4) : n=6 ∨ n=60 ∨ n=90 := by
  classical
  let a := n.factorization 2
  let w := fun p : ℕ => p^n.factorization p
  let O := n.primeFactors.filter (fun p => p≠2)
  let S := O.image w
  have count := odd_card_bound h
  rw [←Nat.factorization_def n Nat.prime_two] at count
  have sc : S.card≤a+1 := Finset.card_image_le.trans count
  have dat (q : ℕ) (qm : q∈S) : 3≤q ∧ q%2=1 := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp qm
    obtain ⟨pf,p2⟩ := Finset.mem_filter.mp pm
    have pp := Nat.prime_of_mem_primeFactors pf
    have ep := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have base := pp.two_le
    exact ⟨(show 3≤p by omega).trans (Nat.le_self_pow (by omega) _),Nat.odd_iff.mp (pp.odd_of_ne_two p2).pow⟩
  have ⟨⟨_,_,rat⟩,total⟩ := OMA.R_Erdos1052_erdos_1052_R4.mem_good h (le_refl _)
  change (∏q∈n.primeFactors.image w,(1+1/(q:ℚ)))=2 at rat
  change (∏q∈n.primeFactors.image w,q)=n at total
  by_cases two : 2∈n.primeFactors
  · have az := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors two)
    have eq : insert 2 O=n.primeFactors := by
      ext q
      simp only [Finset.mem_insert, O, Finset.mem_filter]
      by_cases hh : q=2 <;> simp_all
    have im : n.primeFactors.image w=insert (w 2) S := by change _=insert _ (O.image w); rw [←Finset.image_insert,eq]
    have fresh : w 2∉S := by
      rintro mem
      obtain ⟨p,pm,ex⟩ := Finset.mem_image.mp mem
      have pf := Finset.mem_filter.mp pm
      exact pf.2 (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n pf.1 two ex)
    rw [im,Finset.prod_insert fresh] at rat total
    have rs : ∏q∈S,(1+1/(q:ℚ))=2/(1+1/(2:ℚ)^a) := by
      apply (eq_div_iff (by positivity : (1+1/(2:ℚ)^a)≠0)).mpr
      rw [mul_comm]
      simpa [w,a] using rat
    have ms := componentProducts_sound (a+1) 3 _ S sc (fun q m => by have := (dat q m).1; omega)
      (fun q m => (dat q m).1) (fun q m => (dat q m).2) rs
    have cert (b : ℕ) (hb : 0<b) (hb' : b≤4) :
        ∀ m∈componentProducts (b+1) 3 (2/(1+1/(2:ℚ)^b)), 2^b*m∈({6,60,90,1080,36720} : Finset ℕ) := by
      interval_cases b <;> decide +kernel
    have vals := cert a az ha _ ms
    change 2^a*(∏q∈S,q)=n at total
    rw [total] at vals
    simp only [Finset.mem_insert,Finset.mem_singleton] at vals
    rcases vals with h6 | h60 | h90 | rfl | rfl
    · exact Or.inl h6
    · exact Or.inr (Or.inl h60)
    · exact Or.inr (Or.inr h90)
    · have := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
      have bad : ¬((∏p∈(1080:ℕ).primeFactors,(1+p^(1080:ℕ).factorization p))=2*1080) := by decide +kernel
      exact (bad this).elim
    · have := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
      have bad : ¬((∏p∈(36720:ℕ).primeFactors,(1+p^(36720:ℕ).factorization p))=2*36720) := by decide +kernel
      exact (bad this).elim
  · have eq : O=n.primeFactors := Finset.filter_true_of_mem (fun q m z => two (z ▸ m))
    have az : a=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun dv => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,h.2.ne'⟩)
    have rs : (∏q∈S,(1+1/(q:ℚ)))=2 := by simpa [S,eq] using rat
    have ms := componentProducts_sound 1 3 _ S (by omega) (fun q m => by have := (dat q m).1; omega)
      (fun q m => (dat q m).1) (fun q m => (dat q m).2) rs
    have empty : componentProducts 1 3 2=∅ := by decide +kernel
    rw [empty] at ms
    simp at ms

/-- Odd primes dividing the candidate exactly once. -/
private abbrev simpleOddPrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)

private lemma square_model_on (n : ℕ) (hn : n≠0) (O : Finset ℕ) (sub : O ⊆ n.primeFactors.erase 2) :
    (∏p∈O,squareInverse p)*(∏p∈O.filter (fun p => n.factorization p=1),simpleAdjustment p) ≤
      ∏p∈O,((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1) := by
  classical
  let S := O.filter (fun p => n.factorization p=1)
  let w := fun p : ℕ => p^n.factorization p
  have odd (p : ℕ) (m : p∈O) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2,(Finset.mem_erase.mp (sub m)).1⟩
  have factor : (∏p∈O,squareInverse p)*(∏p∈S,simpleAdjustment p) ≤
      ∏p∈O,(w p:ℚ)/((w p:ℚ)+1) := by
    change _*(∏p∈O.filter _, _)≤_
    rw [Finset.prod_filter,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p m
      split_ifs <;> dsimp [squareInverse,simpleAdjustment] <;> positivity
    · intro p m
      have pp := (odd p m).1
      have pr : (0:ℚ)<p := by exact_mod_cast pp.pos
      by_cases e : n.factorization p=1
      · simp only [e,if_true,w,pow_one]
        dsimp [squareInverse,simpleAdjustment]
        apply le_of_eq; field_simp
      · simp only [e,if_false,mul_one]
        have ep := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2)
        have sq : (p:ℚ)^2≤w p := by exact_mod_cast (Nat.pow_le_pow_right pp.pos (by omega : 2≤n.factorization p))
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
  exact factor

private lemma square_model_le (n : ℕ) (hn : n≠0) :
    (∏p∈n.primeFactors.erase 2,squareInverse p)*(∏p∈simpleOddPrimes n,simpleAdjustment p) ≤
      ∏p∈n.primeFactors.erase 2,((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1) :=
  square_model_on n hn _ (fun _ m => m)

/-- Reciprocal mass that the simple primes outside any two chosen dyadic
bands must supply. Repeated primes can occur in any number of bands. -/
theorem loss_outside_two_simple_bands {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (i j : ℕ) :
    ((8198:ℚ)/10000*(65/84*(8135/10000))) *
      (1-∑p∈(simpleOddPrimes n).filter (fun p => ¬(p.log2=i ∨ p.log2=j)),1/((p:ℚ)+1)) ≤
      (1+1/(2:ℚ)^n.factorization 2)/2 := by
  classical
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => n.factorization p=1)
  let w := fun p : ℕ => p^n.factorization p
  have odd (p : ℕ) (m : p∈O) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩
  have factor := square_model_le n h.2.ne'
  let T := S.filter (fun p => p.log2=i ∨ p.log2=j)
  let R := S.filter (fun p => ¬(p.log2=i ∨ p.log2=j))
  let z := if i=j then i+1 else j
  have ne : i≠z := by dsimp [z]; split_ifs <;> omega
  have index (p : ℕ) (m : p∈T) : p.log2=i ∨ p.log2=z := by
    have d := (Finset.mem_filter.mp m).2
    dsimp [z]; split_ifs <;> omega
  have band (q t : ℕ) (pp : q.Prime) (ht : q.log2=t) : 2^t≤q ∧ q<2^(t+1) := by
    subst t; exact ⟨(Nat.le_log2 pp.ne_zero).mp (le_refl _),Nat.lt_log2_self⟩
  have oS (p : ℕ) (m : p∈T) := odd p (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  have one := adjustment_band (T.filter (fun p => p.log2=i)) i
    (fun p m => oS p (Finset.mem_filter.mp m).1)
    (fun p m => band p i (oS p (Finset.mem_filter.mp m).1).1 (Finset.mem_filter.mp m).2)
  have two := adjustment_band (T.filter (fun p => ¬p.log2=i)) z
    (fun p m => oS p (Finset.mem_filter.mp m).1)
    (fun p m => band p z (oS p (Finset.mem_filter.mp m).1).1 ((index p (Finset.mem_filter.mp m).1).resolve_left (Finset.mem_filter.mp m).2))
  have ab := mul_le_mul one two (by dsimp [bandFloor]; split_ifs <;> norm_num)
    (Finset.prod_nonneg (fun p _ => by dsimp [simpleAdjustment]; positivity))
  rw [Finset.prod_filter_mul_prod_filter_not] at ab
  have floors : (65:ℚ)/84*(8135/10000) ≤ bandFloor i*bandFloor z := by
    dsimp [bandFloor]; split_ifs <;> first | omega | norm_num
  have core := mul_le_mul (square_inverse_lower O odd) (floors.trans ab) (by norm_num)
    (Finset.prod_nonneg (fun p _ => by dsimp [squareInverse]; positivity))
  have rr := inverse_product_loss R id
  simp only [id_eq] at rr
  have rb : 1-(∑p∈R,1/((p:ℚ)+1)) ≤ ∏p∈R,simpleAdjustment p := by
    apply rr.trans (Finset.prod_le_prod (fun p _ => by positivity) (fun p m => ?_))
    have mo := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    have pr : (0:ℚ)<p := by exact_mod_cast (odd p mo).1.pos
    apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℚ)<p*(p+1))).mpr
    nlinarith
  have last := (mul_le_mul_of_nonneg_left rb (by norm_num : 0≤(8198:ℚ)/10000*(65/84*(8135/10000)))).trans
    (mul_le_mul_of_nonneg_right core (Finset.prod_nonneg (fun p _ => by dsimp [simpleAdjustment]; positivity)))
  rw [mul_assoc (∏p∈O,squareInverse p) _ _,show (∏p∈T,simpleAdjustment p)*(∏p∈R,simpleAdjustment p) = ∏p∈S,simpleAdjustment p from
     Finset.prod_filter_mul_prod_filter_not ..] at last
  exact (last.trans factor).trans (odd_inverse_product_bounds h).1

/-- If two dyadic bands contain every odd prime of exponent one, the
binary exponent is at most four. The repeated primes are unrestricted. -/
theorem binary_exponent_of_two_simple_bands {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (i j : ℕ) (cover : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p.log2=i ∨ p.log2=j) :
    n.factorization 2 ≤ 4 := by
  have empty : ((simpleOddPrimes n).filter (fun p => ¬(p.log2=i ∨ p.log2=j)))=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p m neg
    obtain ⟨mo,ep⟩ := Finset.mem_filter.mp m
    exact neg (cover p (Finset.mem_erase.mp mo).2 (Finset.mem_erase.mp mo).1 ep)
  have ub := loss_outside_two_simple_bands h i j
  rw [empty,Finset.sum_empty] at ub
  by_contra! ge
  have powBound : (32:ℚ)≤2^n.factorization 2 := by
    calc
      (32:ℚ) = 2^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ge
  have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32) powBound
  linarith


/-- A classification allowing arbitrary repeated primes. -/
theorem classify_two_simple_bands {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (i j : ℕ) (cover : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p.log2=i ∨ p.log2=j) :
    n=6 ∨ n=60 ∨ n=90 :=
  classify_binary_exponent_at_most_four h (binary_exponent_of_two_simple_bands h i j cover)


/-- When the binary exponent is at least eight, the odd primes of exponent
one outside any two dyadic bands supply more than 1/37 in reciprocal weight. -/
theorem mass_outside_two_simple_bands {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8≤n.factorization 2) (i j : ℕ) :
    (1:ℚ)/37 < ∑p∈(simpleOddPrimes n).filter (fun p => ¬(p.log2=i ∨ p.log2=j)),1/((p:ℚ)+1) := by
  have v := loss_outside_two_simple_bands h i j
  have pw : (256:ℚ) ≤ 2^n.factorization 2 := (show (256:ℚ)=2^8 by norm_num) ▸
    pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) pw
  linarith

/-- Three occupied bands are visible among the simple odd primes smaller
than 37 times one plus the binary exponent, regardless of the remaining factors. -/
theorem simple_prime_outside_two_bands_below {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8≤n.factorization 2) (i j : ℕ) :
    ∃ p∈simpleOddPrimes n, p.log2≠i ∧ p.log2≠j ∧ p<37*(n.factorization 2+1) := by
  classical
  let D := (simpleOddPrimes n).filter (fun p => ¬(p.log2=i ∨ p.log2=j))
  let a := n.factorization 2
  have sz := odd_card_bound h
  rw [←Nat.factorization_def n Nat.prime_two] at sz
  have cnt : D.card≤a+1 := (Finset.card_le_card (show D ⊆ n.primeFactors.filter (fun p => p≠2) from by
    intro p m
    have mo := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp mo).2,(Finset.mem_erase.mp mo).1⟩)).trans sz
  by_contra! fail
  have each (p : ℕ) (m : p∈D) : 37*(a+1)≤p := by
    have q := Finset.mem_filter.mp m
    exact fail p q.1 (fun e => q.2 (Or.inl e)) (fun e => q.2 (Or.inr e))
  have upper : (∑p∈D,1/((p:ℚ)+1)) ≤ 1/37 := calc
    _ ≤ ∑_p∈D,1/((37:ℚ)*(a+1)) := Finset.sum_le_sum fun p m =>
      one_div_le_one_div_of_le (by positivity) ((show 37*((a:ℚ)+1) ≤ p by exact_mod_cast each p m).trans (by linarith))
    _ = (D.card:ℚ)/(37*(a+1)) := by simp [div_eq_mul_inv]
    _ ≤ ((a:ℚ)+1)/(37*(a+1)) := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
    _ = _ := by field_simp
  exact (not_lt_of_ge upper) (mass_outside_two_simple_bands h ha i j)

/-- When exactly three bands suffice, all simple odd prime divisors lie
below an absolute cutoff, independently of the binary exponent. -/
theorem simple_primes_below_of_three_bands {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8≤n.factorization 2) (i j k : ℕ)
    (cover : ∀ p∈simpleOddPrimes n, p.log2=i ∨ p.log2=j ∨ p.log2=k) :
    ∀ p∈simpleOddPrimes n, p<2^74 := by
  classical
  have bound (u v t : ℕ) (cv : ∀ p∈simpleOddPrimes n, p.log2=u ∨ p.log2=v ∨ p.log2=t) : t<74 := by
    by_contra! large
    let D := (simpleOddPrimes n).filter (fun p => ¬(p.log2=u ∨ p.log2=v))
    have odd (p : ℕ) (m : p∈D) := Nat.prime_of_mem_primeFactors
      (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1).2
    have band (p : ℕ) (m : p∈D) : 2^t≤p ∧ p<2^(t+1) := by
      have mm := Finset.mem_filter.mp m
      have eq : p.log2=t := by rcases cv p mm.1 with e|e|e <;> tauto
      rw [←eq]
      exact ⟨(Nat.le_log2 (odd p m).ne_zero).mp (le_refl _),Nat.lt_log2_self⟩
    have upper := large_band_reciprocal D (by omega : 11≤t) odd band
    have m := Finset.sum_le_sum (fun p (hp : p∈D) => one_div_le_one_div_of_le
      (by exact_mod_cast (odd p hp).pos : (0:ℚ)<p) (show (p:ℚ)≤p+1 by linarith))
    have ub : (2:ℚ)/t≤1/37 := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0<t by omega))).mpr
      have : (74:ℚ)≤t := by exact_mod_cast large
      linarith
    exact (not_lt_of_ge ((m.trans upper).trans ub)) (mass_outside_two_simple_bands h ha u v)
  have bi := bound j k i (fun p m => by rcases cover p m with e|e|e <;> tauto)
  have bj := bound i k j (fun p m => by rcases cover p m with e|e|e <;> tauto)
  have bk := bound i j k cover
  intro p m
  apply Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)
  rcases cover p m with e|e|e <;> omega

private abbrev grahamCore : Finset ℕ := {3,5,7,13}
private abbrev smallOddBases : Finset ℕ := {3,5,7,11,13,17}

private lemma no_double_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {p : ℕ} (m : p∈simpleOddPrimes n) : ¬p^2∣2*n := by
  intro dv
  obtain ⟨mo,e⟩ := Finset.mem_filter.mp m
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp mo
  have pp := Nat.prime_of_mem_primeFactors pf
  have co := (pp.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).not.mpr p2)).pow_left 2
  have z := (pp.pow_dvd_iff_le_factorization h.2.ne').mp (co.dvd_of_dvd_mul_left dv)
  omega

/-- If every simple odd prime divisor is at most 17 and the binary exponent
is at least five, their set is exactly {3,5,7,13}. -/
theorem simple_odd_primes_forced_below_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (small : ∀ p∈simpleOddPrimes n, p≤17) :
    simpleOddPrimes n=grahamCore := by
  classical
  let S := simpleOddPrimes n
  have sub : S ⊆ smallOddBases := by
    intro p m
    have mo := (Finset.mem_filter.mp m).1
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp mo).2
    have p2 := (Finset.mem_erase.mp mo).1
    have range := small p m
    interval_cases p <;> first | decide | contradiction
  let f := fun p : ℕ => 1+p^n.factorization p
  have divides : (∏p∈S,(p+1))∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq h]
    have eq : (∏p∈S,(p+1))=∏p∈S,f p := Finset.prod_congr rfl fun p m => by simp [f,(Finset.mem_filter.mp m).2,add_comm]
    rw [eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p m => (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2)
  have squarefree (p : ℕ) (m : p∈S) : ¬p^2∣∏q∈S,(q+1) := fun dv => no_double_simple h m (dv.trans divides)
  have lower := mul_le_mul_of_nonneg_right (square_inverse_lower (n.primeFactors.erase 2)
    (fun p m => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩))
    (Finset.prod_nonneg (s:=S) (f:=simpleAdjustment) (fun p _ => by dsimp [simpleAdjustment]; positivity))
  have obs := (lower.trans (square_model_le n h.2.ne')).trans (odd_inverse_product_bounds h).1
  have pw : (32:ℚ)≤2^n.factorization 2 := (show (32:ℚ)=2^5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32) pw
  have test : ∀ T ∈ smallOddBases.powerset, (∀ p∈T, ¬p^2∣∏q∈T,(q+1)) →
      (8198:ℚ)/10000*(∏p∈T,simpleAdjustment p)≤33/64 → T=grahamCore := by decide +kernel
  exact test S (Finset.mem_powerset.mpr sub) squarefree (by linarith)

private lemma no_two_suppliers {n r p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rm : r∈simpleOddPrimes n) (pm : p∈n.primeFactors) (qm : q∈n.primeFactors) (ne : p≠q)
    (dp : r∣1+p^n.factorization p) (dq : r∣1+q^n.factorization q) : False := by
  let f := fun a : ℕ => 1+a^n.factorization a
  have dd : r^2∣∏a∈({p,q}:Finset ℕ),f a := by
    rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,pow_two]
    exact Nat.mul_dvd_mul dp dq
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm)
  have rest := dd.trans (Finset.prod_dvd_prod_of_subset _ _ f sub)
  exact no_double_simple h rm ((OMA.R_Erdos1052_erdos_1052_R4.balance_eq h) ▸ rest)

private lemma even_of_used_simple_three {n q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3∈simpleOddPrimes n) (cm : c∈simpleOddPrimes n) (dc : 3∣c+1)
    (qm : q∈n.primeFactors) (ne : q≠c) (dq : 3∣q+1) : Even (n.factorization q) := by
  by_contra notEven
  have od := Nat.not_even_iff_odd.mp notEven
  apply no_two_suppliers h three qm (Finset.mem_erase.mp (Finset.mem_filter.mp cm).1).2 ne
  · simpa [add_comm] using dq.trans (show q+1∣q^n.factorization q+1 by simpa using od.nat_add_dvd_pow_add_pow (x:=q) (y:=1))
  · simpa [(Finset.mem_filter.mp cm).2,add_comm] using dc

private lemma even_when_three_taken {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (s : simpleOddPrimes n=grahamCore) (qm : q∈n.primeFactors) (q5 : q≠5) (d : 3∣q+1) :
    Even (n.factorization q) :=
  even_of_used_simple_three h (s ▸ (by decide : 3∈grahamCore)) (s ▸ (by decide : 5∈grahamCore)) (by decide) qm q5 d

private lemma nonsimple_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (s : simpleOddPrimes n=grahamCore) (sq : ∀ p∈n.primeFactors, p∉grahamCore → Even (n.factorization p))
    {p : ℕ} (pf : p∈n.primeFactors) (out : p∉grahamCore) : p%4≠3 := by
  intro p3
  have pp := Nat.prime_of_mem_primeFactors pf
  have : Fact p.Prime := ⟨pp⟩
  have dv := (Nat.dvd_of_mem_primeFactors pf).trans (dvd_mul_left n 2)
  rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq h] at dv
  obtain ⟨q,qm,qp⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
  by_cases qc : q∈grahamCore
  · have exp := (Finset.mem_filter.mp (s ▸ qc : q∈simpleOddPrimes n)).2
    rw [exp,pow_one] at qp
    have possibilities : (1+q)∣168 := by
      simp only [grahamCore,Finset.mem_insert,Finset.mem_singleton] at qc
      rcases qc with rfl|rfl|rfl|rfl <;> decide
    have small := qp.trans possibilities
    have val : ∀ t∈(168:ℕ).divisors, t.Prime → t%4=3 → t∈grahamCore := by decide +kernel
    exact out (val p (Nat.mem_divisors.mpr ⟨small,by decide⟩) pp p3)
  · obtain ⟨b,eq⟩ := sq q qm qc
    rw [eq,pow_add] at qp
    have zz := (ZMod.natCast_eq_zero_iff _ _).mpr qp
    push_cast at zz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(q:ZMod p)^b) (by linear_combination zz) p3


private lemma square_tail_outside_core (R : Finset ℕ) (w : ℕ → ℕ)
    (data : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉grahamCore ∧ p%4≠3 ∧ p^2≤w p) :
    (∑p∈R,1/((w p:ℚ)+1)) ≤ 1/90 := by
  classical
  let C := (Finset.range 151).filter (fun p => p.Prime ∧ p≠2 ∧ p∉grahamCore ∧ p%4≠3)
  let A := R.filter (fun p => p<151)
  let B := R.filter (fun p => ¬p<151)
  have sub : A ⊆ C := by
    intro p m
    obtain ⟨pr,n2,out,m4,_⟩ := data p (Finset.mem_filter.mp m).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp m).2,pr,n2,out,m4⟩
  have low : (∑p∈A,1/((w p:ℚ)+1)) ≤ ∑p∈C,1/((p:ℚ)^2+1) := by
    apply (Finset.sum_le_sum (g:=fun p : ℕ => 1/((p:ℚ)^2+1)) _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    intro p m
    have sq := (data p (Finset.mem_filter.mp m).1).2.2.2.2
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right sq 1)
  have high := odd_square_loss B w (t:=75) (by decide)
    (fun p m => (data p (Finset.mem_filter.mp m).1).1.odd_of_ne_two (data p (Finset.mem_filter.mp m).1).2.1)
    (fun p m => by have := (Finset.mem_filter.mp m).2; omega) (fun p m => (data p (Finset.mem_filter.mp m).1).2.2.2.2)
  have bound : (∑p∈C,1/((p:ℚ)^2+1))+1/(4*75) ≤ 1/90 := by decide +kernel
  exact (Finset.sum_filter_add_sum_filter_not R (fun p => p<151) _).symm.le.trans ((add_le_add low high).trans bound)

private lemma saturated_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (C : Finset ℕ)
    (sub : C⊆n.primeFactors)
    (sat : ∏p∈C,(1+1/((p^n.factorization p:ℕ):ℚ))=2) :
    n=∏p∈C,p^n.factorization p := by
  classical
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => 1+1/(w p:ℚ)
  have rat := (OMA.R_Erdos1052_erdos_1052_R4.mem_good h (le_refl _)).1.2.2
  rw [Finset.prod_image (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n)] at rat
  change (∏p∈n.primeFactors,f p)=2 at rat
  change (∏p∈C,f p)=2 at sat
  have all : n.primeFactors=C := by
    by_contra ne
    have neR : (n.primeFactors \ C).Nonempty := Finset.sdiff_nonempty.mpr (fun z => ne (Finset.Subset.antisymm z sub))
    have gt : 1<∏p∈n.primeFactors \ C,f p := by
      have z := Finset.prod_lt_prod_of_nonempty (s:=n.primeFactors \ C) (f:=fun _ => (1:ℚ))
        (g:=f) (fun _ _ => zero_lt_one) (fun p m => by
          have pw : (0:ℚ)<w p := by exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp m).1).pos _
          dsimp [f]; exact lt_add_of_pos_right _ (by positivity)) neR
      simpa using z
    have prod := Finset.prod_sdiff sub (f:=f)
    rw [rat,sat] at prod
    linarith
  rw [←all,OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq h.2.ne']

/-- Only four unitary perfect numbers have every prime greater than 17
occurring to even exponent. There is no bound on their number or size. -/
theorem classify_odd_exponents_up_to_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (smooth : ∀ p∈n.primeFactors, 17<p → Even (n.factorization p)) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  classical
  by_cases low : n.factorization 2≤4
  · rcases classify_binary_exponent_at_most_four h low with v|v|v <;> tauto
  have ha : 5≤n.factorization 2 := by omega
  have s := simple_odd_primes_forced_below_seventeen h ha (by
    intro p m
    by_contra! greater
    obtain ⟨mo,e⟩ := Finset.mem_filter.mp m
    have even := smooth p (Finset.mem_erase.mp mo).2 greater
    rw [e] at even; exact (by decide : ¬Even (1:ℕ)) even)
  have evenOff (p : ℕ) (pf : p∈n.primeFactors) (nc : p∉grahamCore) : Even (n.factorization p) := by
    by_cases hi : 17<p
    · exact smooth p pf hi
    have pp := Nat.prime_of_mem_primeFactors pf
    have alts : p=2 ∨ p=11 ∨ p=17 := by
      have up : p≤17 := by omega
      interval_cases p <;> first | decide | exact (nc (by decide)).elim | contradiction
    rcases alts with rfl|rfl|rfl <;> exact even_when_three_taken h s pf (by decide) (by decide)
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
  have ae := evenOff 2 two (by decide)
  let O := n.primeFactors.erase 2
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  have coreSub : grahamCore ⊆ O := fun p m => (Finset.mem_filter.mp (s ▸ m : p∈simpleOddPrimes n)).1
  have ex (p : ℕ) (m : p∈grahamCore) : n.factorization p=1 := (Finset.mem_filter.mp (s ▸ m : p∈simpleOddPrimes n)).2
  have exactCore : (∏p∈grahamCore,f p)=65/128 := by
    rw [Finset.prod_congr rfl (g:=fun p : ℕ => (p:ℚ)/(p+1)) (fun p m => by simp [f,w,ex p m])]
    decide +kernel
  have tail := square_tail_outside_core (O \ grahamCore) w (by
    intro p m
    obtain ⟨mo,out⟩ := Finset.mem_sdiff.mp m
    obtain ⟨p2,pf⟩ := Finset.mem_erase.mp mo
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    obtain ⟨b,hb⟩ := evenOff p pf out
    exact ⟨pp,p2,out,nonsimple_mod_four h s evenOff pf out,Nat.pow_le_pow_right pp.pos (by omega)⟩)
  have inv := inverse_product_loss (O \ grahamCore) w
  have t : (89:ℚ)/90 ≤ ∏p∈O \ grahamCore,f p := by dsimp [f]; linarith
  have prod := Finset.prod_sdiff coreSub (f:=f)
  rw [exactCore] at prod
  have upper := (odd_inverse_product_bounds h).1
  change (∏p∈O,f p) ≤ _ at upper
  have a6 : n.factorization 2=6 := by
    by_contra nn
    have ge : 8≤n.factorization 2 := by obtain ⟨b,hb⟩ := ae; omega
    have pw : (256:ℚ)≤2^n.factorization 2 := (show (256:ℚ)=2^8 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ge
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) pw
    linarith
  let C := insert 2 grahamCore
  have v (p : ℕ) (m : p∈C) : n.factorization p=(if p=2 then 6 else 1) := by
    by_cases q : p=2
    · simpa [q] using a6
    · rw [if_neg q]; exact ex p ((Finset.mem_insert.mp m).resolve_left q)
  have cSub : C⊆n.primeFactors := Finset.insert_subset two (coreSub.trans (Finset.erase_subset ..))
  have done := saturated_core h C cSub (by
    rw [Finset.prod_congr rfl (g:=fun p : ℕ => 1+1/((p^(if p=2 then 6 else 1):ℕ):ℚ)) (fun p m => by rw [v p m])]
    decide +kernel)
  rw [Finset.prod_congr rfl (g:=fun p : ℕ => p^(if p=2 then 6 else 1)) (fun p m => by rw [v p m])] at done
  exact Or.inr (Or.inr (Or.inr (done.trans (by decide +kernel))))

private lemma perfect_of_balance {n : ℕ} (hn : 0<n)
    (eq : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n) : Erdos1052.IsUnitaryPerfect n := by
  have us := (OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hn.ne').trans eq
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n/d))=Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_properDivisors,Erdos1052.properUnitaryDivisors,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd,lt⟩,hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,lt⟩,hd,hc⟩
    · rintro ⟨⟨_,lt⟩,hd,hc⟩
      exact ⟨⟨hd,lt⟩,hc⟩
  rw [←Nat.insert_self_properDivisors hn.ne',Finset.sum_insert Nat.self_notMem_properDivisors,
    ←Finset.sum_filter,hset,Nat.div_self hn,if_pos (Nat.coprime_one_right n)] at us
  exact ⟨by omega,hn⟩

/-- Exact membership when the simple odd primes fit in two dyadic bands. -/
theorem unitary_perfect_in_two_simple_bands_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ ∃ i j : ℕ, ∀ p∈simpleOddPrimes n, p.log2=i ∨ p.log2=j) ↔
      n=6 ∨ n=60 ∨ n=90 := by
  constructor
  · rintro ⟨h,i,j,cv⟩
    exact classify_two_simple_bands h i j (fun p m p2 e => cv p (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,m⟩,e⟩))
  · rintro (rfl|rfl|rfl)
    · exact ⟨Erdos1052.isUnitaryPerfect_6,1,1,by decide +kernel⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_60,1,2,by decide +kernel⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_90,2,2,by decide +kernel⟩

private abbrev primes29 : Finset ℕ := {3,5,7,11,13,17,19,23,29}
private abbrev fourProfiles : Finset (Finset ℕ) :=
  {grahamCore, {3,5,7,19}, {3,5,7,13,19}, {3,7,11,13,19}}
private def adjustedSquareFloor (S : Finset ℕ) : ℚ :=
  let M := ∏p∈S,(p+1)
  if 81∣M then 899/1000 else if 27∣M then 878/1000 else 8198/10000

private lemma three_weight_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {j : ℕ}
    (j2 : 2≤j) (e : j≤n.factorization 3) :
    ((8198:ℚ)/10000*(10/9)*((3:ℚ)^j/(3^j+1))) *
      (∏p∈simpleOddPrimes n,simpleAdjustment p) ≤ (1+1/(2:ℚ)^n.factorization 2)/2 := by
  classical
  let O := n.primeFactors.erase 2
  let A := O.erase 3
  let S := simpleOddPrimes n
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  have three : 3∈O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,
    ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩⟩
  have eq : A.filter (fun p => n.factorization p=1)=S := by
    ext p
    change (p∈(O.erase 3).filter _) ↔ (p∈O.filter _)
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,m⟩,v⟩; exact ⟨m,v⟩
    · rintro ⟨m,v⟩; refine ⟨⟨?_,m⟩,v⟩; rintro rfl; omega
  have base := square_inverse_lower O (fun p m => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩)
  rw [←Finset.mul_prod_erase O squareInverse three] at base
  have sq3 : squareInverse 3=9/10 := by decide +kernel
  rw [sq3] at base
  have b : (8198:ℚ)/10000*(10/9)≤∏p∈A,squareInverse p := by change _≤∏p∈O.erase 3,_; linarith
  have bm := square_model_on n h.2.ne' A (Finset.erase_subset ..)
  rw [eq] at bm
  have lower := (mul_le_mul_of_nonneg_right b (Finset.prod_nonneg (s:=S) (f:=simpleAdjustment) (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans bm
  have point : (3:ℚ)^j/(3^j+1) ≤ f 3 := by
    have z : (3:ℚ)^j ≤ w 3 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<3) e
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have both := mul_le_mul point lower (mul_nonneg (by norm_num) (Finset.prod_nonneg (s:=S) (f:=simpleAdjustment) (fun p _ => by dsimp [simpleAdjustment]; positivity)))
    (by dsimp [f]; positivity : (0:ℚ)≤f 3)
  have ub := (odd_inverse_product_bounds h).1
  change (∏p∈O,f p)≤_ at ub
  rw [←Finset.mul_prod_erase O f three] at ub
  calc
    _ = ((3:ℚ)^j/(3^j+1))*((8198/10000*(10/9))*(∏p∈S,simpleAdjustment p)) := by dsimp only [S]; ring
    _ ≤ _ := both.trans ub

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- A finite list for the set of simple odd primes, with arbitrary repeated
components, under the sole additional hypothesis that the simple primes are at most 29. -/
theorem simple_profiles_below_twentynine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (small : ∀p∈simpleOddPrimes n,p≤29) :
    simpleOddPrimes n∈fourProfiles := by
  classical
  let S := simpleOddPrimes n
  let M := ∏p∈S,(p+1)
  have sub : S⊆primes29 := by
    intro p m; have mo := (Finset.mem_filter.mp m).1
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp mo).2
    have p2 := (Finset.mem_erase.mp mo).1
    have up := small p m
    interval_cases p <;> first | decide | contradiction
  have dvd : M∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq h]
    have eq : M=∏p∈S,(1+p^n.factorization p) := Finset.prod_congr rfl fun p m => by simp [(Finset.mem_filter.mp m).2,add_comm]
    rw [eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p m => (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2)
  have v3 (j : ℕ) (d : 3^j∣M) : j≤n.factorization 3 := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp
    (((by decide : Nat.Coprime 3 2).pow_left j).dvd_of_dvd_mul_left (d.trans dvd))
  have ub : adjustedSquareFloor S*(∏p∈S,simpleAdjustment p)≤(1+1/(2:ℚ)^n.factorization 2)/2 := by
    dsimp only [adjustedSquareFloor]
    split_ifs with hi mid
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (899:ℚ)/1000≤8198/10000*(10/9)*(3^4/(3^4+1))) (Finset.prod_nonneg (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans (three_weight_bound h (by decide) (v3 4 hi))
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (878:ℚ)/1000≤8198/10000*(10/9)*(3^3/(3^3+1))) (Finset.prod_nonneg (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans (three_weight_bound h (by decide) (v3 3 mid))
    · have base := square_inverse_lower (n.primeFactors.erase 2) (fun p m => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩)
      exact ((mul_le_mul_of_nonneg_right base (Finset.prod_nonneg (s:=S) (f:=simpleAdjustment) (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans (square_model_le n h.2.ne')).trans (odd_inverse_product_bounds h).1
  have pw : (32:ℚ)≤2^n.factorization 2 := (show (32:ℚ)=2^5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32) pw
  have table : ∀ T∈primes29.powerset, (∀ p∈T, ¬p^2∣∏q∈T,(q+1)) →
      adjustedSquareFloor T*(∏p∈T,simpleAdjustment p)≤33/64 → T∈fourProfiles := by decide +kernel
  exact table S (Finset.mem_powerset.mpr sub) (fun p m d => no_double_simple h m (d.trans dvd)) (by linarith)


private lemma no_square_supplier_of_19 {q e : ℕ} (he : Even e) : ¬19∣1+q^e := by
  intro d
  obtain ⟨b,eq⟩ := he
  rw [eq,pow_add] at d
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zz
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(q:ZMod 19)^b) (by linear_combination zz) (by decide)

/-- Above 29, at least one prime must occur to odd exponent in every
unitary perfect number except the first four. -/
theorem classify_odd_exponents_up_to_twentynine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (smooth : ∀p∈n.primeFactors, 29<p → Even (n.factorization p)) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  classical
  by_cases lo : n.factorization 2≤4
  · rcases classify_binary_exponent_at_most_four h lo with v|v|v <;> tauto
  have ha : 5≤n.factorization 2 := by omega
  let S := simpleOddPrimes n
  have small (p : ℕ) (m : p∈S) : p≤29 := by
    by_contra! hi
    obtain ⟨mo,e⟩ := Finset.mem_filter.mp m
    have ev := smooth p (Finset.mem_erase.mp mo).2 hi
    rw [e] at ev
    exact (by decide : ¬Even (1:ℕ)) ev
  have profile : S∈fourProfiles := simple_profiles_below_twentynine h ha small
  have basics : 3∈S ∧ 7∈S ∧ (5∈S ∨ 11∈S) := (by decide +kernel :
    ∀ T∈fourProfiles, 3∈T ∧ 7∈T ∧ (5∈T ∨ 11∈T)) S profile
  have used (q : ℕ) (qm : q∈n.primeFactors) (nc : q∉S) (dq : 3∣q+1) : Even (n.factorization q) := by
    rcases basics.2.2 with c|c
    · exact even_of_used_simple_three h basics.1 c (by decide) qm (fun e => nc (e ▸ c)) dq
    · exact even_of_used_simple_three h basics.1 c (by decide) qm (fun e => nc (e ▸ c)) dq
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
  have even2 := used 2 two (fun m => (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).1 rfl) (by decide)
  by_cases special : S=({3,5,7,19}:Finset ℕ)
  · have model := square_model_le n h.2.ne'
    change _*(∏p∈S,simpleAdjustment p)≤_ at model
    have lower := square_inverse_lower (n.primeFactors.erase 2)
      (fun p m => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp m).2,(Finset.mem_erase.mp m).1⟩)
    have ub := ((mul_le_mul_of_nonneg_right lower (Finset.prod_nonneg (s:=S) (f:=simpleAdjustment)
      (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans model).trans (odd_inverse_product_bounds h).1
    rw [special] at ub
    have exactBand : (257:ℚ)/512 < (8198/10000)*(∏p∈({3,5,7,19}:Finset ℕ),simpleAdjustment p) := by decide +kernel
    have a6 : n.factorization 2=6 := by
      by_contra ne
      have ge : 8≤n.factorization 2 := by obtain ⟨b,hb⟩ := even2; omega
      have pw : (256:ℚ)≤2^n.factorization 2 := (show (256:ℚ)=2^8 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ge
      have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) pw
      linarith
    have m19 : 19∈S := special ▸ (by decide)
    have m5 : 5∈S := special ▸ (by decide : 5∈({3,5,7,19}:Finset ℕ))
    exact (no_two_suppliers h (r:=5) m5 two
      (Finset.mem_erase.mp (Finset.mem_filter.mp m19).1).2 (by decide)
      (by rw [a6]; decide) (by rw [(Finset.mem_filter.mp m19).2]; decide)).elim
  have s13 : 13∈S := (by decide +kernel : ∀ T∈fourProfiles, T≠({3,5,7,19}:Finset ℕ) → 13∈T) S profile special
  have absent : 19∉n.primeFactors := by
    intro found
    have pp : Nat.Prime 19 := by decide
    have dv := (Nat.dvd_of_mem_primeFactors found).trans (dvd_mul_left n 2)
    rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq h] at dv
    obtain ⟨q,qm,qp⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
    have prime := Nat.prime_of_mem_primeFactors qm
    by_cases qs : q∈S
    · rw [(Finset.mem_filter.mp qs).2,pow_one] at qp
      have up := small q qs
      have po := prime.pos
      obtain ⟨t,et⟩ := qp
      have eq : q=18 := by omega
      subst q; exact (by decide : ¬Nat.Prime 18) prime
    by_cases hi : 29<q
    · exact no_square_supplier_of_19 (smooth q qm hi) qp
    have alternatives : q=19 ∨ 3∣q+1 := by
      have up : q≤29 := by omega
      have s3 := basics.1; have s7 := basics.2.1
      interval_cases q <;> first | decide | contradiction
    rcases alternatives with rfl|dq
    · have exp := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qm)
      have dd : 19∣19^n.factorization 19 := dvd_pow_self _ (by omega)
      have z := (Nat.dvd_add_iff_left dd).mpr qp
      exact (by decide : ¬19∣1) z
    · exact no_square_supplier_of_19 (used q qm qs dq) qp
  apply classify_odd_exponents_up_to_seventeen h
  intro p pf big
  by_cases hi : 29<p
  · exact smooth p pf hi
  have pp := Nat.prime_of_mem_primeFactors pf
  have upper : p≤29 := by omega
  have alt : p=23 ∨ p=29 := by
    interval_cases p <;> first | decide | contradiction
  have others := (by decide +kernel : ∀ T∈fourProfiles, 23∉T ∧ 29∉T) S profile
  rcases alt with rfl|rfl
  · exact used 23 pf others.1 (by decide)
  · exact used 29 pf others.2 (by decide)

/-- Exact classification of the 1,024 square classes represented by divisors
of the product of all primes up to 29. -/
theorem unitary_perfect_in_square_classes_through_29_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ ∃ d m : ℕ, d∣6469693230 ∧ n=d*m^2) ↔
      n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨h,d,m,dd,form⟩
    apply classify_odd_exponents_up_to_twentynine h
    intro p pf hi
    have dn : d≠0 := by rintro rfl; simp at dd
    have mn : m≠0 := by rintro rfl; simp at form; exact h.2.ne' form
    have pp := Nat.prime_of_mem_primeFactors pf
    have nd : ¬p∣d := by
      intro dv
      have cert : ∀q∈(6469693230:ℕ).primeFactors, q≤29 := by decide +kernel
      exact (not_le_of_gt hi) (cert p (Nat.mem_primeFactors.mpr ⟨pp,dv.trans dd,by decide⟩))
    rw [form,Nat.factorization_mul dn (pow_ne_zero _ mn),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact ⟨_,two_mul _⟩
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨Erdos1052.isUnitaryPerfect_6,6,1,by decide,by decide⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_60,15,2,by decide,by decide⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_90,10,3,by decide,by decide⟩
    · exact ⟨perfect_of_balance (by decide) (by decide +kernel),1365,8,by decide,by decide⟩



/-- For any further solution with every simple odd prime at most 29, there
are only four possible sets of such primes, and a prime greater than 29
congruent to one modulo three occurs to an odd exponent of at least three. -/
theorem odd_prime_beyond_twentynine_of_small_simple_primes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (small : ∀p∈simpleOddPrimes n,p≤29) (other : n∉({6,60,90,87360}:Finset ℕ)) :
    simpleOddPrimes n∈fourProfiles ∧
      ∃p∈n.primeFactors, 29<p ∧ p%3=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p) := by
  classical
  have exclude : ¬(n=6 ∨ n=60 ∨ n=90 ∨ n=87360) := by simpa using other
  have ha : 5≤n.factorization 2 := by
    by_contra! lo
    rcases classify_binary_exponent_at_most_four h (by omega) with v|v|v <;> tauto
  have pr := simple_profiles_below_twentynine h ha small
  refine ⟨pr,?_⟩
  have basics := (by decide +kernel : ∀T∈fourProfiles, 3∈T ∧ (5∈T ∨ 11∈T)) _ pr
  by_contra! fail
  apply exclude (classify_odd_exponents_up_to_twentynine h ?_)
  intro p pf hi
  by_contra ne
  have od := Nat.not_even_iff_odd.mp ne
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  have none : n.factorization p≠1 := fun e => (not_le_of_gt hi) (small p (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,pf⟩,e⟩))
  have big : 3≤n.factorization p := by have := Nat.odd_iff.mp od; omega
  have n2 : p%3≠2 := by
    intro v
    rcases basics.2 with c|c
    · exact ne (even_of_used_simple_three h basics.1 c (by decide) pf (by omega) (by omega))
    · exact ne (even_of_used_simple_three h basics.1 c (by decide) pf (by omega) (by omega))
  have n0 : p%3≠0 := by
    intro v
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero v)
    omega
  exact fail p pf hi (by omega) big od

/-- The odd primes above 29 that occur to exponent one. -/
private abbrev simplePrimesAbove29 (n : ℕ) : Finset ℕ :=
  (simpleOddPrimes n).filter (fun p => ¬p≤29)

private def localSquareFloor (m : ℕ) : ℚ :=
  if 2187∣m then (8198/10000)*(10/9)*(3^7/(3^7+1))
  else if 81∣m then (8198/10000)*(10/9)*(3^4/(3^4+1))
  else if 27∣m then (8198/10000)*(10/9)*(3^3/(3^3+1))
  else 8198/10000

private def localBinaryUpper (m : ℕ) : ℚ :=
  if 131072∣m then (1+1/65536)/2
  else if 8192∣m then (1+1/4096)/2
  else if 512∣m then (1+1/256)/2
  else 33/64

private lemma local_floor_nonneg (m : ℕ) : 0≤localSquareFloor m := by
  dsimp [localSquareFloor]; split_ifs <;> norm_num

private lemma local_envelope {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (dm : m∣2*n) :
    localSquareFloor m*(∏p∈simpleOddPrimes n,simpleAdjustment p) ≤ localBinaryUpper m := by
  let Y := (1+1/(2:ℚ)^n.factorization 2)/2
  have three (j : ℕ) (d : 3^j∣m) : j≤n.factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp
      (((by decide : Nat.Coprime 3 2).pow_left j).dvd_of_dvd_mul_left (d.trans dm))
  have two (j : ℕ) (d : 2^(j+1)∣m) : j≤n.factorization 2 := by
    have v := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) h.2.ne')).mp (d.trans dm)
    rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply] at v
    have e : (2:ℕ).factorization 2=1 := Nat.prime_two.factorization_self
    omega
  have lo : localSquareFloor m * (∏p∈simpleOddPrimes n,simpleAdjustment p) ≤ Y := by
    dsimp only [localSquareFloor]
    split_ifs with h7 h4 h3
    · exact (three_weight_bound h (j:=7) (by decide) (three 7 h7))
    · exact (three_weight_bound h (j:=4) (by decide) (three 4 h4))
    · exact (three_weight_bound h (j:=3) (by decide) (three 3 h3))
    · have base := square_inverse_lower (n.primeFactors.erase 2)
        (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2,(Finset.mem_erase.mp hp).1⟩)
      exact ((mul_le_mul_of_nonneg_right base (Finset.prod_nonneg (s:=simpleOddPrimes n)
        (f:=simpleAdjustment) (fun p _ => by dsimp [simpleAdjustment]; positivity))).trans
        (square_model_le n h.2.ne')).trans (odd_inverse_product_bounds h).1
  have bound (j : ℕ) (le : j≤n.factorization 2) : Y≤(1+1/(2:ℚ)^j)/2 := by
    have inv := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^j) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) le)
    dsimp [Y]; linarith
  apply lo.trans
  dsimp only [localBinaryUpper]
  split_ifs with h16 h12 h8
  · exact bound 16 (two 16 h16)
  · exact bound 12 (two 12 h12)
  · exact bound 8 (two 8 h8)
  · exact (bound 5 ha).trans (by norm_num)

private lemma adjustment_floor_on (U : Finset ℕ) {b : ℕ} (hb : 0<b) (cut : ∀p∈U,b≤p) :
    ((b:ℚ)/(b+1))^U.card ≤ ∏p∈U,simpleAdjustment p := by
  calc
    _ = ∏_p∈U,((b:ℚ)/(b+1)) := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) (fun p m => by
      have h : (b:ℚ)≤p := by exact_mod_cast cut p m
      have pp : 0<(p:ℚ) := (by exact_mod_cast hb : (0:ℚ)<b).trans_le h
      apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℚ)<p*(p+1))).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h) pp.le])

private lemma adjustment_after_omission (U : Finset ℕ) (pos : ∀p∈U,0<p) :
    1-(∑p∈U,1/((p:ℚ)+1)) ≤ ∏p∈U,simpleAdjustment p := by
  apply (inverse_product_loss U id).trans
  apply Finset.prod_le_prod (fun p _ => by positivity)
  intro p m
  have pp : 0<(p:ℚ) := by exact_mod_cast pos p m
  apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℚ)<p*(p+1))).mpr
  simp only [id_eq]
  nlinarith

private abbrev candidateSupports : Finset (Finset ℕ) :=
  {{5,7,11,13,17,19,23},{5,7,11,13,17,23,29}}
private abbrev middlePrimes : Finset ℕ := {41,47,53,59}
private abbrev successorProduct (T : Finset ℕ) := ∏p∈T,(p+1)
private abbrev adjustments (T : Finset ℕ) := ∏p∈T,simpleAdjustment p
private lemma adj_nonneg (T : Finset ℕ) : 0≤adjustments T :=
  Finset.prod_nonneg (fun p _ => by dsimp [simpleAdjustment]; positivity)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private lemma classify_small_support : ∀ T∈primes29.powerset,
    (∀p∈T, ¬p^2∣6*successorProduct T) →
    localSquareFloor (6*successorProduct T)*(adjustments T*(41/42)^3*(19999/20000)) ≤
      localBinaryUpper (6*successorProduct T) → T∈candidateSupports := by decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private lemma reject_remaining_support : ∀ T∈candidateSupports, ∀ U∈middlePrimes.powerset,
    ∀ k∈Finset.range 4, U.card+k≤3 →
    let m := successorProduct T*(successorProduct U*6^k)
    (∀p∈T, ¬p^2∣m) →
    localBinaryUpper m < localSquareFloor m*(adjustments T*(adjustments U*(71/72)^k)*(19999/20000)) := by
  decide +kernel

private lemma simple_prime_data {n : ℕ} {p : ℕ} (hp : p∈simpleOddPrimes n) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hp
  obtain ⟨ne,f⟩ := Finset.mem_erase.mp m
  exact ⟨f,Nat.prime_of_mem_primeFactors f,ne,e⟩

private lemma large_prime_data {n : ℕ}
    (res : ∀p∈simplePrimesAbove29 n, p%3=2) {p : ℕ} (hp : p∈simplePrimesAbove29 n) : p∈simpleOddPrimes n ∧ 29<p ∧ p%3=2 ∧ 6∣p+1 := by
  obtain ⟨m,hi⟩ := Finset.mem_filter.mp hp
  have ⟨f,pr,p2,e⟩ := simple_prime_data m
  have rem := res p hp
  have odd := pr.odd_of_ne_two p2
  rcases odd with ⟨i,hi'⟩
  exact ⟨m,by omega,rem,by omega⟩

private abbrev smallSimple29 (n : ℕ) := (simpleOddPrimes n).filter (fun p => p≤29)

private lemma five_le_of_other {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (other : n∉({6,60,90,87360}:Finset ℕ)) : 5≤n.factorization 2 := by
  by_contra! lo
  rcases classify_binary_exponent_at_most_four h (by omega) with v|v|v <;> simp [v] at other

private lemma small_simple_subset (n : ℕ) : smallSimple29 n⊆primes29 := by
  intro p m; obtain ⟨sp,up⟩ := Finset.mem_filter.mp m
  obtain ⟨_,pr,ne,_⟩ := simple_prime_data sp
  interval_cases p <;> first | decide | contradiction

private lemma small_large_successors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    successorProduct (smallSimple29 n)*successorProduct (simplePrimesAbove29 n) ∣ 2*n := by
  rw [show successorProduct (smallSimple29 n)*successorProduct (simplePrimesAbove29 n)=successorProduct (simpleOddPrimes n) from Finset.prod_filter_mul_prod_filter_not ..]
  let S := simpleOddPrimes n
  have allDv : successorProduct S∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R4.balance_eq h]
    have eq : successorProduct S=∏p∈S,(1+p^n.factorization p) :=
      Finset.prod_congr rfl fun p m => by simp [(simple_prime_data m).2.2.2,add_comm]
    rw [eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p m => (simple_prime_data m).1)
  exact allDv


private lemma sixes_divide {n : ℕ}
    (res : ∀p∈simplePrimesAbove29 n, p%3=2)
    {V : Finset ℕ} (sub : V⊆simplePrimesAbove29 n) : 6^V.card∣successorProduct V := by
  have ds := Finset.prod_dvd_prod_of_dvd (s:=V) (fun _ => (6:ℕ)) (fun p => p+1)
    (fun p z => (large_prime_data res (sub z)).2.2.2)
  simpa only [Finset.prod_const] using ds

private lemma large_card_le_three_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (res : ∀p∈simplePrimesAbove29 n, p%3=2) :
    (simplePrimesAbove29 n).card ≤ n.factorization 3 := by
  let H := simplePrimesAbove29 n
  have d : 3^H.card∣2*n := (pow_dvd_pow_of_dvd (by decide : 3∣6) _).trans
    ((sixes_divide res (V:=H) (fun _ m => m)).trans
      ((dvd_mul_left (successorProduct H) (successorProduct (smallSimple29 n))).trans (small_large_successors h)))
  exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp
    (((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left d)

private lemma outside_four_of_large_simple {n : ℕ} (nonempty : (simplePrimesAbove29 n).Nonempty) :
    n∉({6,60,90,87360}:Finset ℕ) := by
  intro incl
  simp only [Finset.mem_insert,Finset.mem_singleton] at incl
  rcases incl with rfl|rfl|rfl|rfl <;> revert nonempty <;> decide +kernel

private lemma first_large_successor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty) (res : ∀p∈simplePrimesAbove29 n,p%3=2) :
    6*successorProduct (smallSimple29 n) ∣ 2*n := by
  obtain ⟨p,m⟩ := large
  have dv := (large_prime_data res m).2.2.2.trans (Finset.dvd_prod_of_mem (fun q => q+1) m)
  rw [mul_comm 6]
  exact (Nat.mul_dvd_mul_left _ dv).trans (small_large_successors h)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private lemma total_residue_mass_table : ∀ T∈primes29.powerset,
    (∀p∈T, ¬p^2∣6*successorProduct T) →
    localBinaryUpper (6*successorProduct T) < localSquareFloor (6*successorProduct T)*(adjustments T*(24/25)) := by
  decide +kernel

set_option maxHeartbeats 1400000 in
/-- If there is a simple prime above 29 and all such primes are two modulo
three, their reciprocal mass stays positive after any three deletions.
Repeated components may have arbitrary prime base and exponent. -/
theorem residue_two_mass_after_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty)
    (res : ∀p∈simplePrimesAbove29 n, p%3=2)
    (A : Finset ℕ) (sub : A⊆simplePrimesAbove29 n) (card : A.card≤3) :
    (1:ℚ)/20000 < ∑p∈simplePrimesAbove29 n \ A,1/((p:ℚ)+1) := by
  classical
  let S := simpleOddPrimes n
  let T := smallSimple29 n
  let H := simplePrimesAbove29 n
  let E := H \ A
  have cutoff {p : ℕ} (hp : p∈H) : 41≤p := by
    obtain ⟨m,b,r,_⟩ := large_prime_data res hp
    have pr := (simple_prime_data m).2.1
    by_contra! up
    interval_cases p <;> first | decide | contradiction
  have ha := five_le_of_other h (outside_four_of_large_simple large)
  have fullDv := small_large_successors h
  have firstDv := first_large_successor h large res
  have noDouble {m : ℕ} (dv : m∣2*n) (p : ℕ) (pm : p∈T) : ¬p^2∣m :=
    fun z => no_double_simple h (Finset.mem_filter.mp pm).1 (z.trans dv)
  by_contra! smallMass
  have tail : (19999:ℚ)/20000 ≤ adjustments E := by
    have lower := adjustment_after_omission E (fun p m => (simple_prime_data (large_prime_data res (Finset.mem_sdiff.mp m).1).1).2.1.pos)
    change (∑p∈E,1/((p:ℚ)+1))≤1/20000 at smallMass
    linarith
  have prodS : adjustments T*adjustments H=adjustments S := Finset.prod_filter_mul_prod_filter_not ..
  have prodH : adjustments E*adjustments A=adjustments H := Finset.prod_sdiff sub
  have envelope (m : ℕ) (dv : m∣2*n) (B : ℚ) (ab : B≤adjustments A) :
      localSquareFloor m*(adjustments T*B*(19999/20000)) ≤ localBinaryUpper m := by
    apply le_trans _ (local_envelope h ha dv)
    apply mul_le_mul_of_nonneg_left _ (local_floor_nonneg _)
    change _≤adjustments S
    rw [←prodS,←prodH]
    have two := mul_le_mul ab tail (by norm_num) (adj_nonneg A)
    calc
      _ = adjustments T*(B*(19999/20000)) := mul_assoc ..
      _ ≤ adjustments T*(adjustments A*adjustments E) := mul_le_mul_of_nonneg_left two (adj_nonneg T)
      _ = _ := by ring
  have first := adjustment_floor_on A (b:=41) (by decide) (fun _ m => cutoff (sub m))
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, one_div, show (41:ℚ)+1=42 by norm_num] at first
  have power := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤41/42) (by norm_num : (41:ℚ)/42≤1) card
  have reduced := classify_small_support T (Finset.mem_powerset.mpr (small_simple_subset n)) (noDouble firstDv)
    (envelope _ firstDv _ (power.trans first))
  let U := A.filter (fun p => p≤59)
  let V := A.filter (fun p => ¬p≤59)
  have inMiddle : U⊆middlePrimes := by
    intro p pm
    obtain ⟨am,up⟩ := Finset.mem_filter.mp pm
    obtain ⟨sm,lo,r,_⟩ := large_prime_data res (sub am)
    have pr := (simple_prime_data sm).2.1
    interval_cases p <;> first | decide | contradiction
  have high {p : ℕ} (pm : p∈V) : 71≤p := by
    obtain ⟨am,big⟩ := Finset.mem_filter.mp pm
    obtain ⟨sm,lo,r,_⟩ := large_prime_data res (sub am)
    have pr := (simple_prime_data sm).2.1
    by_contra! up
    interval_cases p <;> first | decide | contradiction
  have count : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not ..
  let m := successorProduct T*(successorProduct U*6^V.card)
  have mDvd : m∣2*n := by
    have late := sixes_divide res (V:=V) (fun _ z => sub (Finset.mem_filter.mp z).1)
    have splitA : successorProduct U*successorProduct V=successorProduct A :=
      Finset.prod_filter_mul_prod_filter_not ..
    have dst : successorProduct A∣successorProduct H := Finset.prod_dvd_prod_of_subset _ _ _ sub
    have inside := (Nat.mul_dvd_mul_left (successorProduct U) late).trans (splitA ▸ dst)
    exact (Nat.mul_dvd_mul_left (successorProduct T) inside).trans fullDv
  have prodA : adjustments U*adjustments V=adjustments A := Finset.prod_filter_mul_prod_filter_not ..
  have vfloor := adjustment_floor_on V (b:=71) (by decide) (fun _ => high)
  norm_num only [Nat.cast_ofNat, show (71:ℚ)+1=72 by norm_num] at vfloor
  have e := envelope m mDvd (adjustments U*(71/72)^V.card)
    ((mul_le_mul_of_nonneg_left vfloor (adj_nonneg U)).trans_eq prodA)
  exact (not_lt_of_ge e) (reject_remaining_support T reduced U (Finset.mem_powerset.mpr inMiddle)
    V.card (Finset.mem_range.mpr (by omega)) (by omega) (noDouble mDvd))

/-- In the residue-two case at least four of the required simple primes occur
below 20000 times the exponent of three, irrespective of all other factors. -/
theorem four_large_simple_primes_below {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty)
    (res : ∀p∈simplePrimesAbove29 n, p%3=2) :
    4≤((simplePrimesAbove29 n).filter (fun p => p<20000*n.factorization 3)).card := by
  classical
  let H := simplePrimesAbove29 n
  let a := n.factorization 3
  let A := H.filter (fun p => p<20000*a)
  change 4≤A.card
  by_contra! few
  have mass := residue_two_mass_after_three h large res A (Finset.filter_subset ..) (by omega)
  let R := H \ A
  change (1:ℚ)/20000 < ∑p∈R,1/((p:ℚ)+1) at mass
  have count : R.card≤a := (Finset.card_le_card (Finset.sdiff_subset : R⊆H)).trans (large_card_le_three_exponent h res)
  by_cases zero : a=0
  · have empty : R=∅ := Finset.card_eq_zero.mp (by omega)
    norm_num [empty] at mass
  have pos : 0<(a:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have upper : (∑p∈R,1/((p:ℚ)+1))≤1/20000 := calc
    _ ≤ ∑_p∈R,(1:ℚ)/(20000*a) := Finset.sum_le_sum fun p pm => by
      obtain ⟨inH,missing⟩ := Finset.mem_sdiff.mp pm
      have lower : 20000*a≤p := by
        by_contra! small; exact missing (Finset.mem_filter.mpr ⟨inH,small⟩)
      have rat : (20000:ℚ)*a≤p := by exact_mod_cast lower
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (R.card:ℚ)/(20000*a) := by simp [div_eq_mul_inv]
    _ ≤ (a:ℚ)/(20000*a) := div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = _ := by field_simp
  exact (not_lt_of_ge upper) mass

private abbrev threeBudgetCases : Finset (Finset ℕ × ℕ) :=
  {({5,7,11,13,19},7), ({5,7,11,13,17,19},4), ({5,7,11,13,17,19},5),
   ({5,7,11,13,19,23},5), ({5,7,11,13,19,23},6), ({5,7,11,13,17,19,23},4)}
private abbrev residuePrimesBelow101 : Finset ℕ := {41,47,53,59,71,83,89}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma low_three_budget_cases : ∀ T∈primes29.powerset, ∀ k∈Finset.Icc 4 9,
    let m := successorProduct T*6^k
    ¬59049∣m → (∀p∈T, ¬p^2∣m) →
    localSquareFloor m*(adjustments T*(41/42)^k)≤localBinaryUpper m →
    (T,k)∈threeBudgetCases := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma no_low_three_budget : ∀ c∈threeBudgetCases, ∀ U∈residuePrimesBelow101.powerset,
    U.card≤c.2 →
    let k := c.2-U.card
    let m := successorProduct c.1*(successorProduct U*6^k)
    ¬59049∣m → (∀p∈c.1, ¬p^2∣m) →
    localBinaryUpper m < localSquareFloor m*(adjustments c.1*(adjustments U*(101/102)^k)) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
/-- If at least one prime above 29 has exponent one and all such primes are
two modulo three, then 3^10 divides the number. -/
theorem three_pow_ten_of_residue_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty)
    (res : ∀p∈simplePrimesAbove29 n, p%3=2) : 3^10∣n := by
  classical
  let H := simplePrimesAbove29 n
  let T := smallSimple29 n
  have ha := five_le_of_other h (outside_four_of_large_simple large)
  have f := four_large_simple_primes_below h large res
  have four : 4≤H.card := f.trans (Finset.card_filter_le ..)
  by_contra fail
  have v := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').not.mp fail
  have k9 : H.card≤9 := by have c := large_card_le_three_exponent h res; change H.card≤_ at c; omega
  have exclude {m : ℕ} (dv : m∣2*n) : ¬59049∣m :=
    fun z => fail ((by decide : Nat.Coprime (3^10) 2).dvd_of_dvd_mul_left (z.trans dv))
  have exactOne {m : ℕ} (dv : m∣2*n) (p : ℕ) (pm : p∈T) : ¬p^2∣m :=
    fun z => no_double_simple h (Finset.mem_filter.mp pm).1 (z.trans dv)
  have combined (m : ℕ) (dv : m∣2*n) (B : ℚ) (lb : B≤adjustments H) :
      localSquareFloor m*(adjustments T*B)≤localBinaryUpper m := by
    have prodS : adjustments T*adjustments H=adjustments (simpleOddPrimes n) :=
      Finset.prod_filter_mul_prod_filter_not ..
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left lb (adj_nonneg T)).trans_eq prodS)
      (local_floor_nonneg m)).trans (local_envelope h ha dv)
  have allDv := small_large_successors h
  have dv0 := (Nat.mul_dvd_mul_left (successorProduct T) (sixes_divide res (V:=H) (fun _ x => x))).trans allDv
  have early := adjustment_floor_on H (b:=41) (by decide) (fun p hp => by
    obtain ⟨sm,lo,r,_⟩ := large_prime_data res hp
    have pr := (simple_prime_data sm).2.1
    by_contra! up
    interval_cases p <;> first | decide | contradiction)
  norm_num only [Nat.cast_ofNat, show (41:ℚ)+1=42 by norm_num] at early
  have cases := low_three_budget_cases T (Finset.mem_powerset.mpr (small_simple_subset n)) H.card
    (Finset.mem_Icc.mpr ⟨four,k9⟩) (exclude dv0) (exactOne dv0) (combined _ dv0 _ early)
  let U := H.filter (fun p => p<101)
  let V := H.filter (fun p => ¬p<101)
  have sub : U⊆residuePrimesBelow101 := by
    intro p pm
    obtain ⟨hm,up⟩ := Finset.mem_filter.mp pm
    obtain ⟨sm,lo,r,_⟩ := large_prime_data res hm
    have pr := (simple_prime_data sm).2.1
    interval_cases p <;> first | decide | contradiction
  have count : U.card+V.card=H.card := Finset.card_filter_add_card_filter_not ..
  let m := successorProduct T*(successorProduct U*6^V.card)
  have dvd : m∣2*n := by
    have dv := sixes_divide res (V:=V) (Finset.filter_subset ..)
    have eq : successorProduct U*successorProduct V=successorProduct H := Finset.prod_filter_mul_prod_filter_not ..
    exact (Nat.mul_dvd_mul_left (successorProduct T) ((Nat.mul_dvd_mul_left (successorProduct U) dv).trans (eq ▸ dvd_refl _))).trans allDv
  have rat := adjustment_floor_on V (b:=101) (by decide) (fun p pm => by have := (Finset.mem_filter.mp pm).2; omega)
  norm_num only [Nat.cast_ofNat, show (101:ℚ)+1=102 by norm_num] at rat
  have prodH : adjustments U*adjustments V=adjustments H := Finset.prod_filter_mul_prod_filter_not ..
  have bound := combined m dvd _ ((mul_le_mul_of_nonneg_left rat (adj_nonneg U)).trans_eq prodH)
  have final := no_low_three_budget (T,H.card) cases U (Finset.mem_powerset.mpr sub) (by dsimp; omega)
  simp only [show H.card-U.card=V.card by omega] at final
  exact (not_lt_of_ge bound) (final (exclude dvd) (exactOne dvd))

/-- A simple prime above 29 forces a simple prime one modulo three there,
or both the divisibility by 3^10 and four simple primes in a controlled range. -/
theorem large_simple_residue_dichotomy {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty) :
    (∃p∈simplePrimesAbove29 n,p%3=1) ∨
      (3^10∣n ∧ 4≤((simplePrimesAbove29 n).filter (fun p => p<20000*n.factorization 3)).card) := by
  by_cases one : ∃p∈simplePrimesAbove29 n,p%3=1
  · exact Or.inl one
  have residue (p : ℕ) (pm : p∈simplePrimesAbove29 n) : p%3=2 := by
    obtain ⟨sm,hi⟩ := Finset.mem_filter.mp pm
    have pr := (simple_prime_data sm).2.1
    have nonzero : p%3≠0 := by
      intro e
      have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp (Nat.dvd_of_mod_eq_zero e)
      omega
    have ne : p%3≠1 := fun e => one ⟨p,pm,e⟩
    omega
  exact Or.inr ⟨three_pow_ten_of_residue_two h large residue,four_large_simple_primes_below h large residue⟩

/-- Every solution apart from the first four either contains a prime above
29 equal to one modulo three at odd exponent, or is divisible by 3^10 and
has at least four different simple primes above 29 and below 20000 v₃(n). -/
theorem large_odd_exponent_or_three_pow_ten {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (other : n∉({6,60,90,87360}:Finset ℕ)) :
    (∃p∈n.primeFactors, 29<p ∧ p%3=1 ∧ Odd (n.factorization p)) ∨
      (3^10∣n ∧ 4≤((simplePrimesAbove29 n).filter (fun p => p<20000*n.factorization 3)).card) := by
  by_cases large : (simplePrimesAbove29 n).Nonempty
  · rcases large_simple_residue_dichotomy h large with ⟨p,pm,eq⟩|heavy
    · obtain ⟨sm,hi⟩ := Finset.mem_filter.mp pm
      obtain ⟨pf,_,_,e⟩ := simple_prime_data sm
      exact Or.inl ⟨p,pf,by omega,eq,by rw [e]; decide⟩
    · exact Or.inr heavy
  have small (p : ℕ) (pm : p∈simpleOddPrimes n) : p≤29 := by
    by_contra hi; exact large ⟨p,Finset.mem_filter.mpr ⟨pm,hi⟩⟩
  obtain ⟨_,p,pf,hi,rem,_,od⟩ := odd_prime_beyond_twentynine_of_small_simple_primes h small other
  exact Or.inl ⟨p,pf,hi,rem,od⟩

/-- Exact classification with arbitrarily large prime bases allowed in the
squarefree part: beyond 29 those bases may all be two modulo three, provided
3^10 does not divide the number. -/
theorem residue_two_square_classes_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ ¬3^10∣n ∧
      ∀p∈n.primeFactors, 29<p → Odd (n.factorization p) → p%3=2) ↔
      n∈({6,60,90,87360}:Finset ℕ) := by
  constructor
  · rintro ⟨h,small,res⟩
    by_contra other
    rcases large_odd_exponent_or_three_pow_ten h other with ⟨p,pf,hi,rem,od⟩|heavy
    · have eq := res p pf hi od; omega
    · exact small heavy.1
  · intro known
    have one : n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using known
    refine ⟨((unitary_perfect_in_square_classes_through_29_iff n).mpr one).1,?_⟩
    rcases one with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The total reciprocal weight above 29 exceeds 1/25 in the residue-two
case, even if the number of simple or repeated prime factors is unbounded. -/
theorem total_mass_of_large_simple_residue_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty) (res : ∀p∈simplePrimesAbove29 n,p%3=2) :
    (1:ℚ)/25 < ∑p∈simplePrimesAbove29 n,1/((p:ℚ)+1) := by
  let H := simplePrimesAbove29 n
  let T := smallSimple29 n
  let m := 6*successorProduct T
  have dvd : m∣2*n := first_large_successor h large res
  have obstruction := total_residue_mass_table T (Finset.mem_powerset.mpr (small_simple_subset n))
    (fun p pm d => no_double_simple h (Finset.mem_filter.mp pm).1 (d.trans dvd))
  by_contra! low
  have inv := adjustment_after_omission H (fun p hp => (simple_prime_data (large_prime_data res hp).1).2.1.pos)
  have floor : (24:ℚ)/25 ≤ adjustments H := by change (∑p∈H,1/((p:ℚ)+1))≤1/25 at low; linarith
  have prodS : adjustments T*adjustments H=adjustments (simpleOddPrimes n) := Finset.prod_filter_mul_prod_filter_not ..
  have ub := local_envelope h (five_le_of_other h (outside_four_of_large_simple large)) dvd
  apply (not_lt_of_ge (le_trans _ ub)) obstruction
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left floor (adj_nonneg T)).trans_eq prodS) (local_floor_nonneg m)

/-- At least one of these simple primes lies below 25 times the exponent
of three. -/
theorem least_simple_residue_two_below {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (large : (simplePrimesAbove29 n).Nonempty) (res : ∀p∈simplePrimesAbove29 n,p%3=2) :
    ∃p∈simplePrimesAbove29 n,p<25*n.factorization 3 := by
  let H := simplePrimesAbove29 n
  let a := n.factorization 3
  have count : H.card≤a := large_card_le_three_exponent h res
  have ap : 0<a := (Finset.card_pos.mpr large).trans_le count
  have ar : 0<(a:ℚ) := by exact_mod_cast ap
  by_contra! far
  have upper : (∑p∈H,1/((p:ℚ)+1)) ≤ 1/25 := calc
    _ ≤ ∑_p∈H,(1:ℚ)/(25*a) := Finset.sum_le_sum fun p pm => by
      have rat : (25:ℚ)*a≤p := by exact_mod_cast far p pm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (H.card:ℚ)/(25*a) := by simp [div_eq_mul_inv]
    _ ≤ (a:ℚ)/(25*a) := div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = _ := by field_simp
  exact (not_lt_of_ge upper) (total_mass_of_large_simple_residue_two h large res)

/-- Uniform classification for square classes with variable prime bases. The
large primes of d are all two modulo three. They may be any three such primes,
or any finite number whose reciprocal sum with denominators p+1 is at most 1/25.
The square factor m is unrestricted. -/
theorem classify_sparse_residue_two_square_classes {n d m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (form : n=d*m^2) (res : ∀p∈d.primeFactors, 29<p → p%3=2)
    (sparse : (d.primeFactors.filter (fun p => 29<p)).card≤3 ∨
      (∑p∈d.primeFactors.filter (fun p => 29<p),1/((p:ℚ)+1))≤1/25) :
    n∈({6,60,90,87360}:Finset ℕ) := by
  classical
  let D := d.primeFactors.filter (fun p => 29<p)
  let H := simplePrimesAbove29 n
  have dn : d≠0 := by rintro rfl; simp at form; exact h.2.ne' form
  have mn : m≠0 := by rintro rfl; simp at form; exact h.2.ne' form
  have carries {p : ℕ} (pf : p∈n.primeFactors) (odd : Odd (n.factorization p)) : p∈d.primeFactors := by
    have pp := Nat.prime_of_mem_primeFactors pf
    apply Nat.mem_primeFactors.mpr ⟨pp,?_,dn⟩
    by_contra nd
    rw [form,Nat.factorization_mul dn (pow_ne_zero _ mn),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at odd
    exact (Nat.not_even_iff_odd.mpr odd) ⟨_,two_mul _⟩
  have sub : H⊆D := by
    intro p hp
    obtain ⟨sm,hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨pf,_,_,e⟩ := simple_prime_data sm
    exact Finset.mem_filter.mpr ⟨carries pf (by rw [e]; decide),by omega⟩
  have restricted (p : ℕ) (m : p∈H) : p%3=2 := res p (Finset.mem_filter.mp (sub m)).1 (Finset.mem_filter.mp (sub m)).2
  by_contra other
  by_cases nonempty : H.Nonempty
  · rcases sparse with cnt|sum
    · have c := four_large_simple_primes_below h nonempty restricted
      have lower : 4≤H.card := c.trans (Finset.card_filter_le ..)
      exact (by omega : ¬4≤3) (lower.trans ((Finset.card_le_card sub).trans cnt))
    · have upper := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/((p:ℚ)+1)) sub (fun _ _ _ => by positivity)
      exact (not_lt_of_ge (upper.trans sum)) (total_mass_of_large_simple_residue_two h nonempty restricted)
  · have small (p : ℕ) (m : p∈simpleOddPrimes n) : p≤29 := by
      by_contra hi; exact nonempty ⟨p,Finset.mem_filter.mpr ⟨m,hi⟩⟩
    obtain ⟨_,p,pf,hi,rem,_,od⟩ := odd_prime_beyond_twentynine_of_small_simple_primes h small other
    have eq := res p (carries pf od) hi
    omega

/-- An elementary size condition works for arbitrarily many large primes of
d. If there are k of them, it suffices that every one is at least 25k. -/
theorem classify_separated_residue_two_square_classes {n d m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (form : n=d*m^2) (res : ∀p∈d.primeFactors, 29<p → p%3=2)
    (sizes : ∀p∈d.primeFactors, 29<p → 25*(d.primeFactors.filter (fun q => 29<q)).card≤p) :
    n∈({6,60,90,87360}:Finset ℕ) := by
  let D := d.primeFactors.filter (fun p => 29<p)
  apply classify_sparse_residue_two_square_classes h form res
  by_cases zero : D.card=0
  · exact Or.inl (by change D.card≤3; omega)
  apply Or.inr
  have pos : 0<(D.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  change (∑p∈D,1/((p:ℚ)+1))≤1/25
  calc
    _ ≤ ∑_p∈D,(1:ℚ)/(25*D.card) := Finset.sum_le_sum fun p pm => by
      obtain ⟨pf,hi⟩ := Finset.mem_filter.mp pm
      have rat : (25:ℚ)*D.card≤p := by exact_mod_cast sizes p pf hi
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (D.card:ℚ)/(25*D.card) := by simp [div_eq_mul_inv]
    _ = _ := by field_simp

private abbrev seedQuotient (n : ℕ) := n/(2^n.factorization 2*(2^n.factorization 2+1))
private abbrev oddBases (n : ℕ) := n.primeFactors.erase 2
private abbrev component (n p : ℕ) := p^n.factorization p
private abbrev shifted (n p : ℕ) := component n p+1

private lemma quotient_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    let a := n.factorization 2
    let u := seedQuotient n
    n=2^a*(2^a+1)*u ∧ 0<u ∧ ¬2∣u ∧
      (∏p∈oddBases n,shifted n p)=2^(a+1)*u := by
  let a := n.factorization 2
  let u := seedQuotient n
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr ha,h.2.ne'⟩
  have bal : (∏p∈n.primeFactors,shifted n p)=2*n := by
    simpa only [shifted,component,add_comm] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  rw [←Finset.mul_prod_erase _ _ two] at bal
  change (2^a+1)*(∏p∈oddBases n,shifted n p)=2*n at bal
  have even : 2∣2^a := dvd_pow_self _ (by omega)
  have co : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have sd : 2^a+1∣n := co.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right _ _)
  have both : 2^a*(2^a+1)∣n := (co.pow_right a).symm.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd ..) sd
  have form : n=2^a*(2^a+1)*u := (Nat.mul_div_cancel' both).symm
  have up : 0<u := by
    by_contra! z
    have zu : u=0 := by omega
    exact h.2.ne' (form.trans (by rw [zu,mul_zero]))
  have odd : ¬2∣u := by
    intro d
    have big : 2^(a+1)∣n := by
      rw [form,pow_succ]; exact Nat.mul_dvd_mul_left _ (d.trans (dvd_mul_left _ _)) |> fun z => by simpa [mul_assoc] using z
    have j := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp big
    change a+1 ≤ a at j; omega
  refine ⟨form,up,odd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^a))
  calc
    _ = 2*n := bal
    _ = 2*(2^a*(2^a+1)*u) := congrArg (2*·) form
    _ = (2^a+1)*(2^(a+1)*u) := by rw [pow_succ]; ring

private lemma seed_not_seven {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) : p%8≠7 := by
  intro residue
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,eq⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inr residue)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have sq : (x^a)^2=(-1:ZMod p) := by
    rw [eq,mul_pow] at z
    linear_combination z
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by omega)

private lemma shifted_weight_le {p e : ℕ} (po : Odd p) :
    (p^e+1).factorization 2 ≤ (p+1).factorization 2 := by
  have one : 1 ≤ (p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp
    (by obtain ⟨i,hi⟩ := po; omega)
  rcases Nat.even_or_odd' e with ⟨k,eq|eq⟩
  · have od := po.pow (n:=k)
    obtain ⟨j,hj⟩ := od
    have not4 : ¬4∣p^e+1 := by
      rw [eq,pow_mul',pow_two,hj]
      intro d; rcases d with ⟨t,ht⟩
      have h2 : 4*(j*j+j)+2=4*t := by nlinarith only [ht]
      omega
    have bound : (p^e+1).factorization 2<2 := by
      by_contra! high
      exact not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p^e+1≠0)).mpr high)
    omega
  · have oddFactor (k : ℕ) : ∃t, p^(2*k+1)+1=(p+1)*(2*t+1) := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨j,hj⟩ := po
        refine ⟨t+p^(2*k+1)*j,?_⟩
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        nlinarith only [ht,congrArg (fun x : ℕ => p^(2*k+1)*(p+1)*x) hj]
    obtain ⟨t,ht⟩ := oddFactor k
    rw [eq,ht,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]

private lemma seed_weight_le_two {p a e : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) :
    (p^e+1).factorization 2 ≤ 2 := by
  apply (shifted_weight_le (pp.odd_of_ne_two p2)).trans
  by_contra! high
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 3 ≤ (p+1).factorization 2 by omega)
  have x := seed_not_seven pp p2 dv
  norm_num at d; omega

private lemma shift_series (D : Finset ℕ) {s : ℕ} (hs : 3 ≤ s)
    (shape : ∀x∈D, ∃j : ℕ, x=2*s^(j+1) ∨ x=4*s^(j+1)) :
    (∑x∈D,(1:ℚ)/x) ≤ 3/(4*((s:ℚ)-1)) := by
  classical
  let M := D.sup id+1
  let row (b : ℕ) := (Finset.range M).image (fun j => b*s^(j+1))
  have inside : D⊆row 2 ∪ row 4 := by
    intro x xm
    obtain ⟨j,eq⟩ := shape x xm
    have jlt : j<s^(j+1) := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ s) j)).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
    have cut : x ≤ D.sup id := Finset.le_sup (f:=id) xm
    have jmem : j∈Finset.range M := Finset.mem_range.mpr (by dsimp [M]; rcases eq with t|t <;> omega)
    rcases eq with t|t
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,jmem,t.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,jmem,t.symm⟩)
  have sr : 1<(s:ℚ) := by exact_mod_cast (show 1<s by omega)
  have geom (b : ℕ) (bp : 0<b) : (∑x∈row b,(1:ℚ)/x) ≤ 1/((b:ℚ)*(s-1)) := by
    have br : 0<(b:ℚ) := by exact_mod_cast bp
    have calcSum (N : ℕ) : (∑j∈Finset.range N,(1:ℚ)/((b:ℚ)*s^(j+1))) =
        (1-1/(s:ℚ)^N)/((b:ℚ)*(s-1)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ,ih,pow_succ]
        field_simp [ne_of_gt br,ne_of_gt (lt_trans zero_lt_one sr),ne_of_gt (sub_pos.mpr sr)]
        ring
    dsimp only [row]
    rw [Finset.sum_image (fun i _ j _ eq => by
      have := (Nat.pow_right_injective (by omega : 2 ≤ s)) (Nat.eq_of_mul_eq_mul_left bp eq)
      omega)]
    push_cast
    rw [calcSum]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have a := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => (1:ℚ)/x) inside (fun _ _ _ => by positivity)
  have b := Finset.sum_union_inter (s₁:=row 2) (s₂:=row 4) (f:=fun x : ℕ => (1:ℚ)/x)
  have pos := Finset.sum_nonneg (s:=row 2∩row 4) (f:=fun x : ℕ => (1:ℚ)/x) (fun _ _ => by positivity)
  have num : (1:ℚ)/((2:ℚ)*(s-1))+1/(4*(s-1))=3/(4*(s-1)) := by
    field_simp; ring
  have bound := add_le_add (geom 2 (by decide)) (geom 4 (by decide))
  norm_num only [Nat.cast_ofNat] at bound
  linarith

private lemma oddbase_data {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p∈oddBases n) :
    p.Prime ∧ p≠2 ∧ p ≤ component n p ∧ Odd (component n p) := by
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp pm
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  exact ⟨pp,p2,Nat.le_self_pow pos.ne' _,(pp.odd_of_ne_two p2).pow⟩

private lemma oddbase_seed {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2)
    (pm : p∈oddBases n) (outside : p∉(seedQuotient n).primeFactors) : p∣2^n.factorization 2+1 := by
  have pp := (oddbase_data h pm).1
  have p2 := (Finset.mem_erase.mp pm).1
  obtain ⟨eq,up,_,_⟩ := quotient_data h ha
  have d := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp pm).2
  rw [eq] at d
  rcases pp.dvd_mul.mp d with b|q
  · exact (pp.dvd_mul.mp b).resolve_left (fun u => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow u)))
  · exact (outside (Nat.mem_primeFactors.mpr ⟨pp,q,up.ne'⟩)).elim

private lemma small_shift_shape {n s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (L : ℕ) (small : ∀q∈(seedQuotient n).primeFactors, q<L → q=s)
    {p : ℕ} (pm : p∈oddBases n) (ns : p≠s) (n3 : p≠3) (cut : shifted n p<L) :
    (∃j : ℕ, shifted n p=2*s^(j+1) ∨ shifted n p=4*s^(j+1)) ∧ p∣2^n.factorization 2+1 := by
  let w := component n p
  let t := w+1
  let d := ordCompl[2] t
  obtain ⟨pp,p2,le,odd⟩ := oddbase_data h pm
  have outside : p∉(seedQuotient n).primeFactors := fun m => ns (small p m (by change w+1<L at cut; change p ≤ w at le; omega))
  have seed := oddbase_seed h ha pm outside
  have order : t.factorization 2 ≤ 2 := seed_weight_le_two pp p2 seed
  have pos : 1 ≤ t.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero w)).mp
    (by obtain ⟨v,hv⟩ := odd; change w=2*v+1 at hv; change 2∣w+1; omega)
  have hform : t=2^t.factorization 2*d := (Nat.ordProj_mul_ordCompl_eq_self t 2).symm
  have tDiv : t∣2^(n.factorization 2+1)*seedQuotient n := by
    rw [←(quotient_data h ha).2.2.2]; exact Finset.dvd_prod_of_mem (shifted n) pm
  have dvs : d∣seedQuotient n := ((Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero w)).symm.pow_right _).dvd_of_dvd_mul_left
    ((hform ▸ dvd_mul_left d _).trans tDiv)
  have dp : 0<d := Nat.ordCompl_pos _ (Nat.succ_ne_zero w)
  have pow : d=s^d.factorization s := by
    apply Nat.eq_pow_of_factorization_eq_single dp.ne'
    ext q
    by_cases same : s=q
    · subst q; simp
    · rw [Finsupp.single_eq_of_ne' same]
      by_contra nonzero
      have f : q∈d.primeFactors := Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr nonzero
      have qr := Nat.prime_of_mem_primeFactors f
      have qd := Nat.dvd_of_mem_primeFactors f
      have mem := Nat.mem_primeFactors.mpr ⟨qr,qd.trans dvs,(quotient_data h ha).2.1.ne'⟩
      have lt := (Nat.le_of_dvd dp qd).trans (Nat.ordCompl_le t 2)
      exact same (small q mem (lt.trans_lt cut)).symm
  have ep : 0<d.factorization s := by
    by_contra! zero
    have eq : d.factorization s=0 := by omega
    rw [eq,pow_zero] at pow
    have tr : t=2 ∨ t=4 := by interval_cases t.factorization 2 <;> simp_all
    have pmin := pp.two_le
    change p ≤ w at le
    dsimp [t] at tr
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have finish : t=2*s^(j+1) ∨ t=4*s^(j+1) := by
    have z : t=2^t.factorization 2*s^(j+1) := by calc
      _ = _ := hform
      _ = _ := congrArg (2^t.factorization 2*·) (pow.trans (by rw [hj]))
    interval_cases t.factorization 2
    · exact Or.inl (by simpa using z)
    · exact Or.inr (by simpa using z)
  exact ⟨⟨j,finish⟩,seed⟩

private lemma five_eleven_incompatible (a : ℕ) : ¬(5∣2^a+1 ∧ 11∣2^a+1) := by
  rintro ⟨f,g⟩
  by_cases even : Even a
  · obtain ⟨k,hk⟩ := even
    have z := (ZMod.natCast_eq_zero_iff _ 11).mpr g
    rw [hk,pow_add] at z
    push_cast at z
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(2:ZMod 11)^k) (by linear_combination z) (by decide)
  · have mod : (2:ZMod 5)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ 5).mpr f
    have cut := Nat.mod_add_div a 4
    have red : (2:ZMod 5)^a=(2:ZMod 5)^(a%4) := by
      nth_rw 1 [←cut]; rw [pow_add,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow,mul_one]
    rw [red] at mod
    have odd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp even)
    have alt : a%4=1 ∨ a%4=3 := by omega
    rcases alt with h|h
    · rw [h] at mod; exact (by decide : (2:ZMod 5)^1+1≠0) mod
    · rw [h] at mod; exact (by decide : (2:ZMod 5)^3+1≠0) mod

private lemma small_cofactor_contradiction {n s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2) (sp : s.Prime) (s2 : s≠2)
    (small : ∀q∈(seedQuotient n).primeFactors, q<128*(n.factorization 2+1) → q=s) : False := by
  classical
  let a := n.factorization 2
  let O := oddBases n
  let f := fun p : ℕ => ((component n p:ℕ):ℚ)/((component n p:ℕ)+1)
  let C := O.filter (fun p => p=3 ∨ p=s)
  let R := O.filter (fun p => ¬(p=3 ∨ p=s))
  let B := R.filter (fun p => 128*(a+1) ≤ shifted n p)
  let G := R.filter (fun p => ¬128*(a+1) ≤ shifted n p)
  let D := G.image (shifted n)
  have ss : 3 ≤ s := by have := sp.two_le; omega
  have aa : 0<(a:ℚ)+1 := by positivity
  have csub : C⊆{3,s} := by intro p m; simpa using (Finset.mem_filter.mp m).2
  let g := fun p : ℕ => (p:ℚ)/((p:ℚ)+1)
  have factors : (∏p∈({3,s}:Finset ℕ),g p) ≤ ∏p∈C,f p := by
    apply (Finset.prod_le_prod_of_subset_of_le_one (f:=g) csub (fun p _ => by dsimp [g]; positivity)
      (fun p _ _ => by dsimp [g]; apply (div_le_one (by positivity)).mpr; linarith)).trans
    apply Finset.prod_le_prod (fun p _ => by dsimp [g]; positivity)
    intro p m
    have lb : (p:ℚ) ≤ component n p := by exact_mod_cast (oddbase_data h (Finset.mem_filter.mp m).1).2.2.1
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<p+1) (by positivity : (0:ℚ)<(component n p:ℚ)+1)).mpr
    linarith
  have rc : R.card ≤ a+1 := by
    have count := odd_card_bound h
    rw [←Nat.factorization_def n Nat.prime_two] at count
    have sub : R⊆n.primeFactors.filter (fun p => p≠2) := by
      intro p m; have e := Finset.mem_erase.mp (Finset.mem_filter.mp m).1
      exact Finset.mem_filter.mpr ⟨e.2,e.1⟩
    exact (Finset.card_le_card sub).trans count
  have big : (∑p∈B,(1:ℚ)/shifted n p) ≤ 1/128 := calc
    _ ≤ ∑_p∈B,(1:ℚ)/(128*(a+1)) := Finset.sum_le_sum fun p m => one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast (Finset.mem_filter.mp m).2)
    _ = (B.card:ℚ)/(128*(a+1)) := by simp [div_eq_mul_inv]
    _ ≤ ((a:ℚ)+1)/(128*(a+1)) := div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le ..).trans rc) (by positivity)
    _ = _ := by field_simp
  have onG {p : ℕ} (m : p∈G) := small_shift_shape h (by omega) _ small
    (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    (fun x => (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 (Or.inr x))
    (fun x => (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 (Or.inl x))
    (lt_of_not_ge (Finset.mem_filter.mp m).2)
  have shapes (x : ℕ) (m : x∈D) : ∃j : ℕ, x=2*s^(j+1) ∨ x=4*s^(j+1) := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp m; exact (onG pm).1
  have gm {p : ℕ} (m : p∈G) : p∈n.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1).2
  have inj : Set.InjOn (shifted n) (G:Set ℕ) := fun p pm q qm eq =>
    OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n (gm pm) (gm qm) (Nat.add_right_cancel eq)
  have sumD : (∑x∈D,(1:ℚ)/x)=(∑p∈G,(1:ℚ)/shifted n p) := Finset.sum_image inj
  have sumR : (∑p∈B,(1:ℚ)/shifted n p)+(∑p∈G,(1:ℚ)/shifted n p)=∑p∈R,(1:ℚ)/shifted n p :=
    Finset.sum_filter_add_sum_filter_not ..
  have loss := inverse_product_loss R (component n)
  have lower : 1-(∑p∈R,(1:ℚ)/shifted n p) ≤ ∏p∈R,f p := by
    simpa only [shifted,Nat.cast_add,Nat.cast_one] using loss
  have upper := (odd_inverse_product_bounds h).1
  change (∏p∈O,f p) ≤ (1+1/(2:ℚ)^a)/2 at upper
  have cap := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256)
    (show (256:ℚ) ≤ 2^a from (by norm_num : (256:ℚ)=2^8) ▸ pow_le_pow_right₀ (by norm_num) ha)
  have eqprod : (∏p∈C,f p)*(∏p∈R,f p)=∏p∈O,f p := Finset.prod_filter_mul_prod_filter_not ..
  have rn : 0 ≤ ∏p∈R,f p := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  by_cases s3 : s=3
  · subst s
    have cm : (3:ℚ)/4 ≤ ∏p∈C,f p := by norm_num [g] at factors ⊢; exact factors
    have missed : 6∉D ∨ 12∉D := by
      by_contra! both
      have seedFrom {t : ℕ} (pr : t.Prime) (m : t+1∈D) : t∣2^a+1 := by
        obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp m
        have val : component n p=t := Nat.add_right_cancel eq
        have pp := Nat.prime_of_mem_primeFactors (gm pm)
        have pow := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (gm pm))
        have dd : p∣t := val ▸ dvd_pow_self p pow.ne'
        have same := (Nat.prime_dvd_prime_iff_eq pp pr).mp dd
        exact same ▸ (onG pm).2
      exact five_eleven_incompatible a ⟨seedFrom (by decide : Nat.Prime 5) both.1,
        seedFrom (by decide : Nat.Prime 11) both.2⟩
    have gap {x : ℕ} (notin : x∉D) (forme : x=6 ∨ x=12) : (∑x∈D,(1:ℚ)/x) ≤ 7/24 := by
      have sh := shift_series (insert x D) (s:=3) (by decide) (fun z m => by
        rcases Finset.mem_insert.mp m with rfl|mm
        · exact ⟨0,by simpa using forme⟩
        · exact shapes z mm)
      rw [Finset.sum_insert notin] at sh
      rcases forme with rfl|rfl <;> norm_num [one_div] at sh ⊢ <;> linarith
    have gd := missed.elim (fun m => gap m (Or.inl rfl)) (fun m => gap m (Or.inr rfl))
    have rest : (1:ℚ)-1/128-7/24 ≤ ∏p∈R,f p := by linarith
    have endp := mul_le_mul_of_nonneg_right cm rn
    rw [eqprod] at endp
    linarith
  · have sf : 5 ≤ s := by
      by_contra! up; interval_cases s <;> first | decide | contradiction
    have cf : (5:ℚ)/8 ≤ ∏p∈C,f p := by
      apply le_trans _ factors
      rw [Finset.prod_pair (Ne.symm s3)]
      dsimp [g]
      have z : (5:ℚ) ≤ s := by exact_mod_cast sf
      have val : (5:ℚ)/6 ≤ (s:ℚ)/(s+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      norm_num; linarith
    have z : (5:ℚ) ≤ s := by exact_mod_cast sf
    have den : (16:ℚ) ≤ 4*((s:ℚ)-1) := by linarith
    have gd := (shift_series D ss shapes).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℚ)<16) den)
    have rest : (1:ℚ)-1/128-3/16 ≤ ∏p∈R,f p := by linarith
    have endp := mul_le_mul_of_nonneg_right cf rn
    rw [eqprod] at endp
    linarith

/-- Once the binary exponent is at least eight, the quotient of the odd part
by the binary seed has two distinct prime divisors below 128(a+1). -/
theorem two_small_primes_in_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2) :
    2 ≤ ((seedQuotient n).primeFactors.filter (fun p => p<128*(n.factorization 2+1))).card := by
  classical
  let S := (seedQuotient n).primeFactors.filter (fun p => p<128*(n.factorization 2+1))
  change 2 ≤ S.card
  by_contra! few
  have not2 := (quotient_data h (by omega)).2.2.1
  by_cases someS : S.Nonempty
  · obtain ⟨s,sm⟩ := someS
    have sf := (Finset.mem_filter.mp sm).1
    apply small_cofactor_contradiction h ha (Nat.prime_of_mem_primeFactors sf)
      (fun eq => not2 (eq ▸ Nat.dvd_of_mem_primeFactors sf))
    intro p pf range
    exact Finset.card_le_one.mp (by omega : S.card ≤ 1) _ (Finset.mem_filter.mpr ⟨pf,range⟩) _ sm
  · exact small_cofactor_contradiction h ha (s:=3) (by decide) (by decide)
      (fun p pf range => (someS ⟨p,Finset.mem_filter.mpr ⟨pf,range⟩⟩).elim)

private lemma odd_weight_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    (∑p∈oddBases n,(shifted n p).factorization 2)=n.factorization 2+1 := by
  obtain ⟨_,up,no2,eq⟩ := quotient_data h ha
  have weight := congrArg (fun m : ℕ => m.factorization 2) eq
  rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero (component n p)),Finsupp.finsetSum_apply,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) up.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no2,add_zero] at weight
  exact weight

/-- Seed primes contribute at most two each to the binary exponent. Every
other contribution is bounded by the valuation of p+1 at a prime of the
odd cofactor. All multiplicities in n are allowed. -/
theorem binary_weight_from_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) :
    n.factorization 2+1 ≤ 2*(2^n.factorization 2+1:ℕ).primeFactors.card+
      ∑p∈(seedQuotient n).primeFactors,(p+1).factorization 2 := by
  let a := n.factorization 2
  let O := oddBases n
  let U := (seedQuotient n).primeFactors
  let I := O.filter (fun p => p∉U)
  let J := O.filter (fun p => ¬p∉U)
  let b := fun p => (shifted n p).factorization 2
  have weight := odd_weight_identity h ha
  have split : (∑p∈I,b p)+(∑p∈J,b p)=∑p∈O,b p := Finset.sum_filter_add_sum_filter_not ..
  have sub : I⊆(2^a+1:ℕ).primeFactors := by
    intro p m; obtain ⟨pm,nm⟩ := Finset.mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(oddbase_data h pm).1,oddbase_seed h ha pm nm,Nat.succ_ne_zero _⟩
  have left : (∑p∈I,b p) ≤ 2*(2^a+1:ℕ).primeFactors.card := calc
    _ ≤ ∑_p∈I,2 := Finset.sum_le_sum fun p m => by
      obtain ⟨pm,nm⟩ := Finset.mem_filter.mp m
      exact seed_weight_le_two (oddbase_data h pm).1 (oddbase_data h pm).2.1 (oddbase_seed h ha pm nm)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_card sub)
  have right : (∑p∈J,b p) ≤ ∑p∈U,(p+1).factorization 2 := calc
    _ ≤ ∑p∈J,(p+1).factorization 2 := Finset.sum_le_sum fun p m => by
      have pm := (Finset.mem_filter.mp m).1
      exact shifted_weight_le ((oddbase_data h pm).1.odd_of_ne_two (oddbase_data h pm).2.1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p m => not_not.mp (Finset.mem_filter.mp m).2) (fun _ _ _ => Nat.zero_le _)
  change (∑p∈O,b p)=a+1 at weight
  exact (split.trans weight) ▸ Nat.add_le_add left right

private lemma seed_prime_count {a : ℕ} (ha : 0<a) :
    (2^a+1:ℕ).primeFactors.card ≤ 5+(a+1)/4 := by
  let S := (2^a+1:ℕ).primeFactors
  let L := S.filter (fun p => 16 ≤ p)
  let B := S.filter (fun p => ¬16 ≤ p)
  have even : 2∣2^a := dvd_pow_self 2 ha.ne'
  have sub : B⊆({3,5,7,11,13}:Finset ℕ) := by
    intro p m; obtain ⟨f,no⟩ := Finset.mem_filter.mp m
    have pr := Nat.prime_of_mem_primeFactors f
    have dv := Nat.dvd_of_mem_primeFactors f
    change p∣2^a+1 at dv
    have p2 : p≠2 := by rintro rfl; omega
    interval_cases p <;> first | decide | contradiction
  have bc := (Finset.card_le_card sub).trans (by decide : ({3,5,7,11,13}:Finset ℕ).card ≤ 5)
  have dd := Finset.prod_primes_dvd (2^a+1) (s:=L) (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have low : 2^(4*L.card) ≤ 2^a+1 := calc
    _ = ∏_p∈L,16 := by rw [pow_mul,Finset.prod_const]; norm_num
    _ ≤ ∏p∈L,p := Finset.prod_le_prod' fun p m => (Finset.mem_filter.mp m).2
    _ ≤ _ := Nat.le_of_dvd (Nat.succ_pos _) dd
  have top : 2^a+1 ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.one_le_pow a 2 (by decide); omega
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans top)
  have count : L.card+B.card=S.card := Finset.card_filter_add_card_filter_not ..
  change S.card ≤ _
  omega

private lemma exp_dominates_cut {a : ℕ} (ha : 160 ≤ a) : 128*(a+1) ≤ 2^(a/8) := by
  have aux (k : ℕ) (hk : 20 ≤ k) : 128*(8*k+8) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  exact (show 128*(a+1) ≤ 128*(8*(a/8)+8) by omega).trans (aux _ (by omega))

private lemma binary_cap_with_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : (seedQuotient n).primeFactors.card ≤ 2) : n.factorization 2 ≤ 75 := by
  let a := n.factorization 2
  let U := (seedQuotient n).primeFactors
  by_cases ha : 8 ≤ a
  · have count := two_small_primes_in_seed_quotient h ha
    have all : U.filter (fun p => p<128*(a+1))=U := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (few.trans count)
    have small (p : ℕ) (m : p∈U) : p+1 ≤ 128*(a+1) := (Finset.mem_filter.mp (show p∈U.filter (fun q => q<128*(a+1)) by rw [all]; exact m)).2
    have seed := seed_prime_count (a:=a) (by omega)
    have budget := binary_weight_from_seed_quotient h (show 0<a by omega)
    change a+1 ≤ 2*(2^a+1:ℕ).primeFactors.card+∑p∈U,(p+1).factorization 2 at budget
    have sum (k : ℕ) (bk : ∀p∈U, (p+1).factorization 2 ≤ k) : (∑p∈U,(p+1).factorization 2) ≤ 2*k := by
      apply (Finset.sum_le_sum bk).trans
      simpa using Nat.mul_le_mul_right k few
    have pow (p : ℕ) : 2^((p+1).factorization 2) ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd ..)
    have below : a<160 := by
      by_contra! big
      have cap := sum (a/8) (fun p pm => (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((pow p).trans ((small p pm).trans (exp_dominates_cut big))))
      omega
    have cap := sum 14 (fun p pm => by
      have lt : 2^((p+1).factorization 2)<2^15 := (pow p).trans_lt ((small p pm).trans_lt (by norm_num; omega))
      have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      omega)
    change a ≤ 75
    omega
  · change a ≤ 75; omega


private lemma seed_factor_list {L : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime)
    (hp : ∀ t ∈ L, Nat.Prime t.1)
    (hd : q ∣ (L.map (fun t => t.1^t.2)).prod) : q ∈ L.map Prod.fst := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp t (by simp))).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hp x (by simp [hx])) h))

private lemma certify_seed_prime {n g : ℕ} (L : List (ℕ × ℕ))
    (eqn : n-1 = (L.map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ L, Nat.Prime t.1)
    (binary : ∀ k, (g : ZMod n)^k = npowBinRecAuto k (g : ZMod n))
    (one : npowBinRecAuto (n-1) (g : ZMod n) = 1)
    (rest : L.all (fun t => decide (npowBinRecAuto ((n-1)/t.1) (g : ZMod n) ≠ 1)) = true) :
    Nat.Prime n := by
  apply lucas_primality n (g : ZMod n) ((binary _).trans one)
  intro q hq hd
  rw [eqn] at hd
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp (seed_factor_list hq primes hd)
  rw [← eq, binary]
  exact of_decide_eq_true (List.all_eq_true.mp rest t ht)

set_option maxRecDepth 30000 in
private lemma seed_prime_14449 : Nat.Prime 14449 := by
  apply certify_seed_prime (g:=22) [(2,4),(3,1),(7,1),(43,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 43)
  · intro k; change npowRecAuto k ((22 : ℕ) : ZMod 14449) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_17449 : Nat.Prime 17449 := by
  apply certify_seed_prime (g:=14) [(2,3),(3,1),(727,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 727)
  · intro k; change npowRecAuto k ((14 : ℕ) : ZMod 17449) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_20857 : Nat.Prime 20857 := by
  apply certify_seed_prime (g:=10) [(2,3),(3,1),(11,1),(79,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 11)
    · exact (by norm_num1 : Nat.Prime 79)
  · intro k; change npowRecAuto k ((10 : ℕ) : ZMod 20857) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_26317 : Nat.Prime 26317 := by
  apply certify_seed_prime (g:=6) [(2,2),(3,2),(17,1),(43,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 17)
    · exact (by norm_num1 : Nat.Prime 43)
  · intro k; change npowRecAuto k ((6 : ℕ) : ZMod 26317) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_38737 : Nat.Prime 38737 := by
  apply certify_seed_prime (g:=5) [(2,4),(3,2),(269,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 269)
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 38737) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_43691 : Nat.Prime 43691 := by
  apply certify_seed_prime (g:=6) [(2,1),(5,1),(17,1),(257,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 17)
    · exact (by norm_num1 : Nat.Prime 257)
  · intro k; change npowRecAuto k ((6 : ℕ) : ZMod 43691) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_61681 : Nat.Prime 61681 := by
  apply certify_seed_prime (g:=29) [(2,4),(3,1),(5,1),(257,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 257)
  · intro k; change npowRecAuto k ((29 : ℕ) : ZMod 61681) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_65537 : Nat.Prime 65537 := by
  apply certify_seed_prime (g:=3) [(2,16)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    · exact (by norm_num1 : Nat.Prime 2)
  · intro k; change npowRecAuto k ((3 : ℕ) : ZMod 65537) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_86171 : Nat.Prime 86171 := by
  apply certify_seed_prime (g:=7) [(2,1),(5,1),(7,1),(1231,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 1231)
  · intro k; change npowRecAuto k ((7 : ℕ) : ZMod 86171) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_87211 : Nat.Prime 87211 := by
  apply certify_seed_prime (g:=13) [(2,1),(3,3),(5,1),(17,1),(19,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 17)
    · exact (by norm_num1 : Nat.Prime 19)
  · intro k; change npowRecAuto k ((13 : ℕ) : ZMod 87211) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_116131 : Nat.Prime 116131 := by
  apply certify_seed_prime (g:=2) [(2,1),(3,1),(5,1),(7,2),(79,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 79)
  · intro k; change npowRecAuto k ((2 : ℕ) : ZMod 116131) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_174763 : Nat.Prime 174763 := by
  apply certify_seed_prime (g:=17) [(2,1),(3,2),(7,1),(19,1),(73,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 19)
    · exact (by norm_num1 : Nat.Prime 73)
  · intro k; change npowRecAuto k ((17 : ℕ) : ZMod 174763) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_525313 : Nat.Prime 525313 := by
  apply certify_seed_prime (g:=5) [(2,10),(3,3),(19,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 19)
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 525313) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_2796203 : Nat.Prime 2796203 := by
  apply certify_seed_prime (g:=5) [(2,1),(23,1),(89,1),(683,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 23)
    · exact (by norm_num1 : Nat.Prime 89)
    · exact (by norm_num1 : Nat.Prime 683)
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 2796203) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_2991673 : Nat.Prime 2991673 := by
  apply certify_seed_prime (g:=7) [(2,3),(3,2),(37,1),(1123,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 37)
    · exact (by norm_num1 : Nat.Prime 1123)
  · intro k; change npowRecAuto k ((7 : ℕ) : ZMod 2991673) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_3033169 : Nat.Prime 3033169 := by
  apply certify_seed_prime (g:=7) [(2,4),(3,1),(29,1),(2179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 29)
    · exact (by norm_num1 : Nat.Prime 2179)
  · intro k; change npowRecAuto k ((7 : ℕ) : ZMod 3033169) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_6700417 : Nat.Prime 6700417 := by
  apply certify_seed_prime (g:=5) [(2,7),(3,1),(17449,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact seed_prime_17449
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 6700417) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_15790321 : Nat.Prime 15790321 := by
  apply certify_seed_prime (g:=19) [(2,4),(3,2),(5,1),(7,1),(13,1),(241,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 13)
    · exact (by norm_num1 : Nat.Prime 241)
  · intro k; change npowRecAuto k ((19 : ℕ) : ZMod 15790321) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_18837001 : Nat.Prime 18837001 := by
  apply certify_seed_prime (g:=19) [(2,3),(3,2),(5,3),(7,1),(13,1),(23,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 13)
    · exact (by norm_num1 : Nat.Prime 23)
  · intro k; change npowRecAuto k ((19 : ℕ) : ZMod 18837001) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_22366891 : Nat.Prime 22366891 := by
  apply certify_seed_prime (g:=3) [(2,1),(3,2),(5,1),(7,1),(13,1),(2731,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 13)
    · exact (by norm_num1 : Nat.Prime 2731)
  · intro k; change npowRecAuto k ((3 : ℕ) : ZMod 22366891) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_25781083 : Nat.Prime 25781083 := by
  apply certify_seed_prime (g:=5) [(2,1),(3,1),(37,1),(116131,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 37)
    · exact seed_prime_116131
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 25781083) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_715827883 : Nat.Prime 715827883 := by
  apply certify_seed_prime (g:=5) [(2,1),(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 11)
    · exact (by norm_num1 : Nat.Prime 31)
    · exact (by norm_num1 : Nat.Prime 151)
    · exact (by norm_num1 : Nat.Prime 331)
  · intro k; change npowRecAuto k ((5 : ℕ) : ZMod 715827883) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_2931542417 : Nat.Prime 2931542417 := by
  apply certify_seed_prime (g:=3) [(2,4),(11,1),(1913,1),(8707,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 11)
    · exact (by norm_num1 : Nat.Prime 1913)
    · exact (by norm_num1 : Nat.Prime 8707)
  · intro k; change npowRecAuto k ((3 : ℕ) : ZMod 2931542417) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_4278255361 : Nat.Prime 4278255361 := by
  apply certify_seed_prime (g:=23) [(2,8),(3,1),(5,1),(17,1),(65537,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 5)
    · exact (by norm_num1 : Nat.Prime 17)
    · exact seed_prime_65537
  · intro k; change npowRecAuto k ((23 : ℕ) : ZMod 4278255361) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_8831418697 : Nat.Prime 8831418697 := by
  apply certify_seed_prime (g:=15) [(2,3),(3,2),(41,1),(2991673,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 41)
    · exact seed_prime_2991673
  · intro k; change npowRecAuto k ((15 : ℕ) : ZMod 8831418697) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
private lemma seed_prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply certify_seed_prime (g:=3) [(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1 : Nat.Prime 2)
    · exact (by norm_num1 : Nat.Prime 3)
    · exact (by norm_num1 : Nat.Prime 7)
    · exact (by norm_num1 : Nat.Prime 43)
    · exact (by norm_num1 : Nat.Prime 127)
    · exact (by norm_num1 : Nat.Prime 337)
    · exact (by norm_num1 : Nat.Prime 5419)
  · intro k; change npowRecAuto k ((3 : ℕ) : ZMod 2932031007403) = _; rw [npowRec_eq_npowBinRec]
  · decide +kernel
  · decide +kernel

private def seedRow : ℕ → Finset (ℕ × ℕ)
  | 5 => {(3,1),(11,1)}
  | 6 => {(5,1),(13,1)}
  | 7 => {(3,1),(43,1)}
  | 8 => {(257,1)}
  | 9 => {(3,3),(19,1)}
  | 10 => {(5,2),(41,1)}
  | 11 => {(3,1),(683,1)}
  | 12 => {(17,1),(241,1)}
  | 13 => {(3,1),(2731,1)}
  | 14 => {(5,1),(29,1),(113,1)}
  | 15 => {(3,2),(11,1),(331,1)}
  | 16 => {(65537,1)}
  | 17 => {(3,1),(43691,1)}
  | 18 => {(5,1),(13,1),(37,1),(109,1)}
  | 19 => {(3,1),(174763,1)}
  | 20 => {(17,1),(61681,1)}
  | 21 => {(3,2),(43,1),(5419,1)}
  | 22 => {(5,1),(397,1),(2113,1)}
  | 23 => {(3,1),(2796203,1)}
  | 24 => {(97,1),(257,1),(673,1)}
  | 25 => {(3,1),(11,1),(251,1),(4051,1)}
  | 26 => {(5,1),(53,1),(157,1),(1613,1)}
  | 27 => {(3,4),(19,1),(87211,1)}
  | 28 => {(17,1),(15790321,1)}
  | 29 => {(3,1),(59,1),(3033169,1)}
  | 30 => {(5,2),(13,1),(41,1),(61,1),(1321,1)}
  | 31 => {(3,1),(715827883,1)}
  | 32 => {(641,1),(6700417,1)}
  | 33 => {(3,2),(67,1),(683,1),(20857,1)}
  | 34 => {(5,1),(137,1),(953,1),(26317,1)}
  | 35 => {(3,1),(11,1),(43,1),(281,1),(86171,1)}
  | 36 => {(17,1),(241,1),(433,1),(38737,1)}
  | 37 => {(3,1),(1777,1),(25781083,1)}
  | 38 => {(5,1),(229,1),(457,1),(525313,1)}
  | 39 => {(3,2),(2731,1),(22366891,1)}
  | 40 => {(257,1),(4278255361,1)}
  | 41 => {(3,1),(83,1),(8831418697,1)}
  | 42 => {(5,1),(13,1),(29,1),(113,1),(1429,1),(14449,1)}
  | 43 => {(3,1),(2932031007403,1)}
  | 44 => {(17,1),(353,1),(2931542417,1)}
  | 45 => {(3,3),(11,1),(19,1),(331,1),(18837001,1)}
  | _ => ∅

private abbrev seedPool : Finset ℕ := {3,5,11,13,17,19,29,37,41,43,53,59,61,67,83,97,109,113,137,157,229,241,251,257,281,331,353,397,433,457,641,673,683,953,1321,1429,1613,1777,2113,2731,4051,5419,14449,20857,26317,38737,43691,61681,65537,86171,87211,174763,525313,2796203,3033169,6700417,15790321,18837001,22366891,25781083,715827883,2931542417,4278255361,8831418697,2932031007403}

private abbrev seedGroup0 : Finset ℕ := {3,5,11,13,17,19,29,37,41,43}
private lemma seed_group_prime_0 {p : ℕ} (m : p∈seedGroup0) : p.Prime := by
  simp only [seedGroup0,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private abbrev seedGroup1 : Finset ℕ := {53,59,61,67,83,97,109,113,137,157}
private lemma seed_group_prime_1 {p : ℕ} (m : p∈seedGroup1) : p.Prime := by
  simp only [seedGroup1,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private abbrev seedGroup2 : Finset ℕ := {229,241,251,257,281,331,353,397,433,457}
private lemma seed_group_prime_2 {p : ℕ} (m : p∈seedGroup2) : p.Prime := by
  simp only [seedGroup2,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private abbrev seedGroup3 : Finset ℕ := {641,673,683,953,1321,1429,1613,1777,2113,2731}
private lemma seed_group_prime_3 {p : ℕ} (m : p∈seedGroup3) : p.Prime := by
  simp only [seedGroup3,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private abbrev seedGroup4 : Finset ℕ := {4051,5419,14449,20857,26317,38737,43691,61681,65537,86171}
private lemma seed_group_prime_4 {p : ℕ} (m : p∈seedGroup4) : p.Prime := by
  simp only [seedGroup4,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact seed_prime_14449
  · exact seed_prime_20857
  · exact seed_prime_26317
  · exact seed_prime_38737
  · exact seed_prime_43691
  · exact seed_prime_61681
  · exact seed_prime_65537
  · exact seed_prime_86171

private abbrev seedGroup5 : Finset ℕ := {87211,174763,525313,2796203,3033169,6700417,15790321,18837001,22366891,25781083}
private lemma seed_group_prime_5 {p : ℕ} (m : p∈seedGroup5) : p.Prime := by
  simp only [seedGroup5,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_prime_87211
  · exact seed_prime_174763
  · exact seed_prime_525313
  · exact seed_prime_2796203
  · exact seed_prime_3033169
  · exact seed_prime_6700417
  · exact seed_prime_15790321
  · exact seed_prime_18837001
  · exact seed_prime_22366891
  · exact seed_prime_25781083

private abbrev seedGroup6 : Finset ℕ := {715827883,2931542417,4278255361,8831418697,2932031007403}
private lemma seed_group_prime_6 {p : ℕ} (m : p∈seedGroup6) : p.Prime := by
  simp only [seedGroup6,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact seed_prime_715827883
  · exact seed_prime_2931542417
  · exact seed_prime_4278255361
  · exact seed_prime_8831418697
  · exact seed_prime_2932031007403

private lemma listed_seed_prime {p : ℕ} (m : p∈seedPool) : p.Prime := by
  have parts := (by decide +kernel : ∀q∈seedPool,q∈seedGroup0 ∨ q∈seedGroup1 ∨ q∈seedGroup2 ∨ q∈seedGroup3 ∨ q∈seedGroup4 ∨ q∈seedGroup5 ∨ q∈seedGroup6) p m
  rcases parts with m | m | m | m | m | m | m
  · exact seed_group_prime_0 m
  · exact seed_group_prime_1 m
  · exact seed_group_prime_2 m
  · exact seed_group_prime_3 m
  · exact seed_group_prime_4 m
  · exact seed_group_prime_5 m
  · exact seed_group_prime_6 m

set_option maxHeartbeats 1600000 in
private lemma seed_rows_checked : ∀a∈Finset.Icc 5 45,
    2^a+1=(∏t∈seedRow a,t.1^t.2) ∧ (∀t∈seedRow a,t.1∈seedPool) ∧
    ∀t∈seedRow a,∀s∈seedRow a,t.1=s.1 → t=s := by decide +kernel

private abbrev listedBlocks (a : ℕ) := (seedRow a).image (fun t => t.1^t.2)

private abbrev smallSeedPrimes (a : ℕ) :=
  (Finset.range 32).filter (fun p => p.Prime ∧ p∣2^a+1)

private lemma seed_sieve (a : ℕ) :
    (2^a+1:ℕ).primeFactors.card ≤ (smallSeedPrimes a).card+(a+1)/5 := by
  let S := (2^a+1:ℕ).primeFactors
  let L := S.filter (fun p => 32≤p)
  let B := S.filter (fun p => ¬32≤p)
  have sub : B⊆smallSeedPrimes a := by
    intro p m; obtain ⟨f,cut⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors f,Nat.dvd_of_mem_primeFactors f⟩
  have bc := Finset.card_le_card sub
  have dd := Finset.prod_primes_dvd (2^a+1) (s:=L) (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have low : 2^(5*L.card)≤2^a+1 := calc
    _ = ∏_p∈L,32 := by rw [pow_mul,Finset.prod_const]; norm_num
    _ ≤ ∏p∈L,p := Finset.prod_le_prod' fun p m => (Finset.mem_filter.mp m).2
    _ ≤ _ := Nat.le_of_dvd (Nat.succ_pos _) dd
  have top : 2^a+1≤2^(a+1) := by rw [pow_succ]; have := Nat.one_le_pow a 2 (by decide); omega
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans top)
  have count : L.card+B.card=S.card := Finset.card_filter_add_card_filter_not ..
  change S.card≤_
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private lemma sieve_excludes_high : ∀ a∈Finset.Icc 46 75,
    2*((smallSeedPrimes a).card+(a+1)/5)+26<a+1 := by decide +kernel

private lemma binary_cap_forty_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : (seedQuotient n).primeFactors.card≤2) : n.factorization 2≤45 := by
  let a := n.factorization 2
  let U := (seedQuotient n).primeFactors
  have cap : a≤75 := binary_cap_with_two h few
  by_contra! big
  change 45<a at big
  have count := two_small_primes_in_seed_quotient h (show 8≤a by omega)
  have all : U.filter (fun p => p<128*(a+1))=U := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (few.trans count)
  have bound (p : ℕ) (m : p∈U) : (p+1).factorization 2≤13 := by
    have cut : p<128*(a+1) := (Finset.mem_filter.mp (show p∈U.filter (fun q => q<128*(a+1)) by rw [all]; exact m)).2
    have pw := Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2)
    change 2^((p+1).factorization 2)≤p+1 at pw
    have lt : 2^((p+1).factorization 2)<2^14 := pw.trans_lt (by norm_num; omega)
    have ord := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
    omega
  have sum : (∑p∈U,(p+1).factorization 2)≤26 := (Finset.sum_le_sum bound).trans
    (by simpa using Nat.mul_le_mul_right 13 few)
  have bud := binary_weight_from_seed_quotient h (show 0<a by omega)
  change a+1≤2*(2^a+1:ℕ).primeFactors.card+∑p∈U,(p+1).factorization 2 at bud
  have sieve := seed_sieve a
  have ex := sieve_excludes_high a (Finset.mem_Icc.mpr ⟨big,cap⟩)
  omega

private def seedBlocks (a : ℕ) : Finset ℕ :=
  let z : ℕ := 2^a+1
  z.primeFactors.image (fun p => p^z.factorization p)

private lemma seed_blocks_listed (a : ℕ) (valid : a∈Finset.Icc 5 45) : seedBlocks a⊆listedBlocks a := by
  classical
  obtain ⟨prod,pr,distinct⟩ := seed_rows_checked a valid
  intro x xm
  obtain ⟨p,pf,rfl⟩ := Finset.mem_image.mp xm
  have pp := Nat.prime_of_mem_primeFactors pf
  have dv := Nat.dvd_of_mem_primeFactors pf
  rw [prod] at dv
  obtain ⟨t,tm,pd⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
  have base := (Nat.prime_dvd_prime_iff_eq pp (listed_seed_prime (pr t tm))).mp (pp.dvd_of_dvd_pow pd)
  have fact : (2^a+1:ℕ).factorization p=t.2 := by
    rw [prod,Nat.factorization_prod (fun q qm => pow_ne_zero _ (listed_seed_prime (pr q qm)).ne_zero),Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem t tm (fun q qm ne => Nat.factorization_eq_zero_of_not_dvd (by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (listed_seed_prime (pr q qm))).mp (pp.dvd_of_dvd_pow d)
      exact ne (distinct q qm t tm (eq.symm.trans base))))]
    rw [base,Nat.factorization_pow_self (listed_seed_prime (pr t tm))]
  exact Finset.mem_image.mpr ⟨t,tm,by rw [fact,base]⟩

private def cofactorCandidates (a : ℕ) : Finset ℕ :=
  (listedBlocks a).powerset.biUnion fun T =>
    let r := (2*(2:ℚ)^a/(2^a+1))*(∏p∈T,(p:ℚ)/(p+1))
    (componentProducts 2 3 r).image (fun u => 2^a*(∏p∈T,p)*u)

private lemma remove_known_components (b x y z : ℚ) (bp : 0<b)
    (balance : (1+1/b)*(x*y)=2) (recip : x*z=1) : y=(2*b/(b+1))*z := by
  have bn := ne_of_gt bp
  have bs : b+1≠0 := by linarith
  field_simp [bn,bs] at balance ⊢
  linear_combination z*balance-y*(b+1)*recip

set_option maxHeartbeats 350000 in
private lemma cofactor_candidates_complete {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (valid : n.factorization 2∈Finset.Icc 5 45) (few : (seedQuotient n).primeFactors.card≤2) :
    n∈cofactorCandidates (n.factorization 2) := by
  classical
  let a := n.factorization 2
  let z : ℕ := 2^a+1
  let U := (seedQuotient n).primeFactors
  let O := oddBases n
  let I := O.filter (fun p => p∉U)
  let J := O.filter (fun p => ¬p∉U)
  let w := component n
  let T := I.image w
  let V := J.image w
  let f := fun x : ℕ => 1+1/(x:ℚ)
  let g := fun x : ℕ => (x:ℚ)/(x+1)
  have ha : 0<n.factorization 2 := by have lo := (Finset.mem_Icc.mp valid).1; omega
  obtain ⟨form,up,_,_⟩ := quotient_data h ha
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr ha,h.2.ne'⟩
  have sub : T⊆seedBlocks a := by
    intro x xm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm
    obtain ⟨om,out⟩ := Finset.mem_filter.mp pm
    obtain ⟨pp,p2,_,_⟩ := oddbase_data h om
    have seed := oddbase_seed h ha om out
    have no : ¬p∣2^a := fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
    have noU : ¬p∣seedQuotient n := fun dv => out (Nat.mem_primeFactors.mpr ⟨pp,dv,up.ne'⟩)
    have fact := congrArg (fun m : ℕ => m.factorization p) form
    change n.factorization p=(2^a*z*seedQuotient n).factorization p at fact
    rw [Nat.factorization_mul (by dsimp [z]; positivity) up.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd noU,add_zero,Nat.factorization_mul (pow_ne_zero _ (by decide)) (Nat.succ_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at fact
    exact Finset.mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,seed,Nat.succ_ne_zero _⟩,congrArg (p^·) fact.symm⟩
  have decomp (v : ℕ→ℚ) : (∏x∈T,v x)*(∏x∈V,v x)=∏p∈O,v (w p) := by
    have inj := OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n
    have imI : ∏x∈T,v x=∏p∈I,v (w p) := Finset.prod_image (fun p pm q qm eq =>
      inj (Finset.mem_erase.mp (Finset.mem_filter.mp pm).1).2 (Finset.mem_erase.mp (Finset.mem_filter.mp qm).1).2 eq)
    have imJ : ∏x∈V,v x=∏p∈J,v (w p) := Finset.prod_image (fun p pm q qm eq =>
      inj (Finset.mem_erase.mp (Finset.mem_filter.mp pm).1).2 (Finset.mem_erase.mp (Finset.mem_filter.mp qm).1).2 eq)
    rw [imI,imJ]; exact Finset.prod_filter_mul_prod_filter_not ..
  have all := (OMA.R_Erdos1052_erdos_1052_R4.mem_good h (le_refl _)).1.2.2
  rw [Finset.prod_image (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n),←Finset.mul_prod_erase _ _ two] at all
  change (1+1/((2^a:ℕ):ℚ))*(∏p∈O,f (w p))=2 at all
  push_cast at all
  rw [←decomp f] at all
  have fg : (∏x∈T,f x)*(∏x∈T,g x)=1 := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro x xm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm
    have xp : 0<(w p:ℚ) := by exact_mod_cast pow_pos (oddbase_data h (Finset.mem_filter.mp pm).1).1.pos _
    dsimp only [f,g]; field_simp
  have target : (∏x∈V,f x)=(2*(2:ℚ)^a/(2^a+1))*(∏x∈T,g x) :=
    remove_known_components _ _ _ _ (by positivity) all fg
  have count : V.card≤2 := Finset.card_image_le.trans ((Finset.card_le_card
    (show J⊆U from fun _ m => not_not.mp (Finset.mem_filter.mp m).2)).trans few)
  have dat (x : ℕ) (xm : x∈V) : 3≤x ∧ x%2=1 := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm
    obtain ⟨pp,p2,le,odd⟩ := oddbase_data h (Finset.mem_filter.mp pm).1
    exact ⟨(show 3≤p by have := pp.two_le; omega).trans le,Nat.odd_iff.mp odd⟩
  let r := (2*(2:ℚ)^a/(2^a+1))*(∏x∈T,g x)
  have opt := componentProducts_sound 2 3 r V count (fun x m => by have := (dat x m).1; omega)
    (fun x m => (dat x m).1) (fun x m => (dat x m).2) target
  unfold cofactorCandidates
  refine Finset.mem_biUnion.mpr ⟨T,Finset.mem_powerset.mpr (sub.trans (seed_blocks_listed a valid)),?_⟩
  change n∈(componentProducts 2 3 r).image (fun v => 2^a*(∏x∈T,x)*v)
  refine Finset.mem_image.mpr ⟨∏x∈V,x,opt,?_⟩
  have prod := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq h.2.ne'
  rw [←Finset.mul_prod_erase _ _ two] at prod
  change 2^a*(∏p∈O,w p)=n at prod
  have zprod : (∏x∈T,x)*(∏x∈V,x)=∏p∈O,w p := by
    apply Nat.cast_injective (R:=ℚ)
    push_cast
    exact decomp (fun x => (x:ℚ))
  rw [mul_assoc,zprod,prod]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
private lemma cofactor_enumeration : ∀a∈Finset.Icc 5 45,
    cofactorCandidates a⊆({3168,47520,87360,544896}:Finset ℕ) := by decide +kernel

/-- Complete classification when the odd part after dividing out the
binary seed has at most two distinct prime factors. Their values and their
multiplicities are unrestricted. -/
theorem classify_two_prime_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : (seedQuotient n).primeFactors.card≤2) : n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  by_cases low : n.factorization 2≤4
  · rcases classify_binary_exponent_at_most_four h low with t|t|t <;> tauto
  have hi := binary_cap_forty_five h few
  have inRange : n.factorization 2∈Finset.Icc 5 45 := Finset.mem_Icc.mpr ⟨by omega,hi⟩
  have cand := cofactor_enumeration _ inRange (cofactor_candidates_complete h inRange few)
  have b := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  simp only [Finset.mem_insert,Finset.mem_singleton] at cand
  rcases cand with rfl|rfl|rfl|rfl
  · exact ((by decide +kernel : ¬(∏p∈(3168:ℕ).primeFactors,(1+p^(3168:ℕ).factorization p))=2*3168) b).elim
  · exact ((by decide +kernel : ¬(∏p∈(47520:ℕ).primeFactors,(1+p^(47520:ℕ).factorization p))=2*47520) b).elim
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact ((by decide +kernel : ¬(∏p∈(544896:ℕ).primeFactors,(1+p^(544896:ℕ).factorization p))=2*544896) b).elim

/-- The optimal bound for the binary exponent on the two-prime cofactor
family is six, attained by 87360. -/
theorem binary_exponent_le_six_of_two_prime_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : (seedQuotient n).primeFactors.card≤2) : n.factorization 2≤6 := by
  rcases classify_two_prime_seed_quotient h few with rfl|rfl|rfl|rfl <;> decide +kernel

/-- Exact characterization including the converse and the attainment of the
binary-exponent bound. -/
theorem two_prime_seed_quotient_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      (n/(2^n.factorization 2*(2^n.factorization 2+1))).primeFactors.card≤2) ↔
      n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨h,few⟩; exact classify_two_prime_seed_quotient h few
  · intro cases
    refine ⟨((unitary_perfect_in_square_classes_through_29_iff n).mpr cases).1,?_⟩
    rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

private abbrev nonseedWeight (n : ℕ) :=
  ∑p∈(oddBases n).filter (fun p => ¬p∣2^n.factorization 2+1),(shifted n p).factorization 2

private lemma positive_binary_component {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 0<n.factorization 2 := by
  by_contra! z
  rcases classify_binary_exponent_at_most_four h (by omega) with rfl|rfl|rfl <;>
    revert z <;> decide +kernel

private lemma nonseed_weight_comparison {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    nonseedWeight n≤n.factorization 2+1 ∧ n.factorization 2+1 ≤
      2*(2^n.factorization 2+1:ℕ).primeFactors.card+nonseedWeight n := by
  let a := n.factorization 2
  let I := (oddBases n).filter (fun p => p∣2^a+1)
  let b := fun p => (shifted n p).factorization 2
  have idn := odd_weight_identity h (positive_binary_component h)
  have split : (∑p∈I,b p)+nonseedWeight n=a+1 :=
    (Finset.sum_filter_add_sum_filter_not (oddBases n) (fun p => p∣2^a+1) b).trans idn
  have sub : I⊆(2^a+1:ℕ).primeFactors := by
    intro p pm; obtain ⟨om,dv⟩ := Finset.mem_filter.mp pm
    exact Nat.mem_primeFactors.mpr ⟨(oddbase_data h om).1,dv,Nat.succ_ne_zero _⟩
  have limit : (∑p∈I,b p)≤2*(2^a+1:ℕ).primeFactors.card := calc
    _ ≤ ∑_p∈I,2 := Finset.sum_le_sum fun p pm => by
      obtain ⟨om,dv⟩ := Finset.mem_filter.mp pm
      exact seed_weight_le_two (oddbase_data h om).1 (oddbase_data h om).2.1 dv
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_card sub)
  change nonseedWeight n≤a+1 ∧ a+1≤2*(2^a+1:ℕ).primeFactors.card+nonseedWeight n
  omega

private lemma seed_prime_scale (a k : ℕ) :
    k*(2^a+1:ℕ).primeFactors.card≤k*2^k+(a+1) := by
  let S := (2^a+1:ℕ).primeFactors
  let I := S.filter (fun p => 2^k≤p)
  let J := S.filter (fun p => ¬2^k≤p)
  have sub : J⊆Finset.range (2^k) := fun _ m => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp m).2)
  have small : J.card≤2^k := by simpa using Finset.card_le_card sub
  have dv := Finset.prod_primes_dvd (2^a+1) (s:=I) (fun p m => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp m).1).prime)
    (fun p m => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp m).1)
  have pw : 2^(k*I.card)≤2^(a+1) := calc
    _ = ∏_p∈I,2^k := by rw [pow_mul,Finset.prod_const]
    _ ≤ ∏p∈I,p := Finset.prod_le_prod' fun p m => (Finset.mem_filter.mp m).2
    _ ≤ 2^a+1 := Nat.le_of_dvd (Nat.succ_pos _) dv
    _ ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.one_le_pow a 2 (by decide); omega
  have large := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw
  have counts : I.card+J.card=S.card := Finset.card_filter_add_card_filter_not ..
  change k*S.card≤_
  rw [←counts,Nat.mul_add]
  have s := Nat.mul_le_mul_left k small
  omega

/-- For every d, primes outside the binary seed must supply at least the
fraction d/(d+1) of the full 2-adic valuation budget once a is large enough.
This holds with no restriction on the prime factors of n. -/
theorem binary_weight_concentrates_outside_seed (d : ℕ) :
    ∃ A : ℕ, ∀{n : ℕ}, Erdos1052.IsUnitaryPerfect n → A≤n.factorization 2 →
      d*(n.factorization 2+1)≤(d+1)*nonseedWeight n := by
  let k := 4*(d+1)
  refine ⟨k*2^k,?_⟩
  intro n h big
  let a := n.factorization 2
  let c := (2^a+1:ℕ).primeFactors.card
  have scale := seed_prime_scale a k
  change k*c≤k*2^k+(a+1) at scale
  change k*2^k≤a at big
  have small : 2*((d+1)*c)≤a+1 := by
    have xx : k*c=4*((d+1)*c) := by dsimp [k]; ring
    omega
  have cmp := (nonseed_weight_comparison h).2
  change a+1≤2*c+nonseedWeight n at cmp
  have mult := Nat.mul_le_mul_left (d+1) cmp
  change d*(a+1)≤(d+1)*nonseedWeight n
  nlinarith only [small,mult]

/-- A uniform bound for the actual 2-adic contribution of just the primes
outside 2^a+1 is equivalent to a uniform bound on a. -/
theorem binary_bound_iff_nonseed_weight_bound :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H2 ↔
      ∃K : ℕ, ∀n : ℕ,Erdos1052.IsUnitaryPerfect n → nonseedWeight n≤K := by
  constructor
  · rintro ⟨K,bound⟩
    refine ⟨K+1,fun n h => (nonseed_weight_comparison h).1.trans ?_⟩
    rw [Nat.factorization_def n Nat.prime_two]; exact Nat.succ_le_succ (bound n h)
  · rintro ⟨K,bound⟩
    obtain ⟨A,main⟩ := binary_weight_concentrates_outside_seed 1
    refine ⟨max A (2*K),?_⟩
    intro n h
    rw [←Nat.factorization_def n Nat.prime_two]
    by_cases large : A≤n.factorization 2
    · have m := main h large
      have v := bound n h
      omega
    · omega

/-- The unrestricted finiteness conjecture is equivalent to a uniform bound
on the contribution from odd prime powers whose bases do not divide 2^a+1. -/
theorem finite_unitary_perfect_iff_nonseed_weight_bound :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔ ∃ K : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n →
        (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬p∣2^n.factorization 2+1),
          (p^n.factorization p+1).factorization 2) ≤ K := by
  constructor
  · intro fin
    obtain ⟨K,bound⟩ := (fin.image nonseedWeight).bddAbove
    exact ⟨K,fun n h => bound ⟨n,h,rfl⟩⟩
  · intro bound
    obtain ⟨K,cap⟩ := binary_bound_iff_nonseed_weight_bound.mpr bound
    apply finite_unitary_perfect_iff_dyadic_bands.mpr
    refine ⟨K+2,?_⟩
    intro n h
    let O := n.primeFactors.filter (fun p => p≠2)
    have sub : n.primeFactors⊆insert 2 O := by
      intro p m
      by_cases eq : p=2
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,eq⟩)
    have card := (Finset.card_le_card sub).trans (Finset.card_insert_le 2 O)
    have odd : O.card≤padicValNat 2 n+1 := odd_card_bound h
    exact Finset.card_image_le.trans (by have := cap n h; omega)

private noncomputable abbrev twoOrder (p : ℕ) := orderOf (2 : ZMod p)

private lemma order_data {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (ord : twoOrder p=r) :
    0<r ∧ r∣p-1 ∧ p∣2^r-1 ∧
      ∀ j : ℕ, (2^j)%p=1 ↔ r∣j := by
  have : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)
  have div : r∣p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have rp := Nat.pos_of_dvd_of_pos div (Nat.sub_pos_of_lt pp.one_lt)
  have cycle (j : ℕ) : 2^j%p=1 ↔ r∣j := by
    rw [←ord,orderOf_dvd_iff_pow_eq_one]
    have eq := ZMod.natCast_eq_natCast_iff' (2^j) 1 p
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.mod_eq_of_lt pp.one_lt] using eq.symm
  have one := (cycle r).mpr (dvd_refl _)
  have dvd : p∣2^r-1 := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n:=r) : 1≤2^r)).mp (by
    change 1%p=2^r%p; rw [Nat.mod_eq_of_lt pp.one_lt,one])
  exact ⟨rp,div,dvd,cycle⟩

private lemma order_count {S : Finset ℕ} {r j : ℕ} (jr : 2^j≤r)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ twoOrder p=r) (rp : 0<r) : j*S.card≤r := by
  have dv := Finset.prod_primes_dvd (2^r-1) (s:=S) (fun p m => (data p m).1.prime)
    (fun p m => (order_data (data p m).1 (data p m).2.1 (data p m).2.2).2.2.1)
  have nz : 0<2^r-1 := by have := Nat.one_lt_two_pow rp.ne'; omega
  have prod : 2^(j*S.card)≤2^r := calc
    _ = ∏_p∈S,2^j := by rw [pow_mul,Finset.prod_const]
    _ ≤ ∏p∈S,p := Finset.prod_le_prod' fun p m => by
      have dat := data p m
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt dat.1.one_lt) (order_data dat.1 dat.2.1 dat.2.2).2.1
      omega
    _ ≤ 2^r-1 := Nat.le_of_dvd nz dv
    _ ≤ 2^r := Nat.sub_le .. 
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp prod

/-- Primes with one exact order r have reciprocal sum at most 1/j whenever
2^j ≤ r. Neither the size of the primes nor their number is fixed. -/
theorem reciprocal_primes_of_one_order (S : Finset ℕ) {r j : ℕ} (jp : 0<j) (jr : 2^j≤r)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ orderOf (2 : ZMod p)=r) :
    (∑p∈S,(1:ℚ)/p)≤1/j := by
  have rp : 0<r := (pow_pos (by decide : 0<2) j).trans_le jr
  have cr := order_count jr data rp
  calc
    _ ≤ ∑_p∈S,(1:ℚ)/r := Finset.sum_le_sum fun p m => by
      have dat := data p m
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt dat.1.one_lt) (order_data dat.1 dat.2.1 dat.2.2).2.1
      exact one_div_le_one_div_of_le (by exact_mod_cast rp) (by exact_mod_cast (show r≤p by omega))
    _ = (S.card:ℚ)/r := by simp [div_eq_mul_inv]
    _ ≤ _ := by apply (div_le_div_iff₀ (by exact_mod_cast rp) (by exact_mod_cast jp)).mpr
                simpa [mul_comm] using (show (j:ℚ)*S.card≤r by exact_mod_cast cr)

/-- Bounding the number of distinct multiplicative orders of 2 among the
odd prime divisors gives a finite family, allowing arbitrarily many prime
divisors of the same order and arbitrary exponents. -/
theorem finite_of_two_order_count (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      ((n.primeFactors.erase 2).image (fun p => orderOf (2 : ZMod p))).card≤k}.Finite := by
  classical
  let I := fun (_ r p : ℕ) => p.Prime ∧ p≠2 ∧ twoOrder p=r
  have upper (d r p : ℕ) (_ : 0<d) (m : I d r p) : p≤2^r := by
    have z := order_data m.1 m.2.1 m.2.2
    have big := Nat.one_lt_two_pow z.1.ne'
    exact (Nat.le_of_dvd (by omega) z.2.2.1).trans (Nat.sub_le ..)
  have light (η : ℚ) (ηp : 0<η) : ∃ D : ℕ, 0<D ∧ ∀{n : ℕ}, True → Erdos1052.IsUnitaryPerfect n →
      ∀d r : ℕ, D≤d → D≤r → ∀ S ⊆ n.primeFactors, (∀p∈S,I d r p) → (∑p∈S,(1:ℚ)/p)≤η := by
    obtain ⟨j,hi⟩ := exists_nat_gt (1/η)
    have jp : 0<(j:ℚ) := (by positivity : (0:ℚ)<1/η).trans hi
    refine ⟨2^j,by positivity,?_⟩
    intro n _ _ d r _ jr S _ dat
    apply (reciprocal_primes_of_one_order S (by exact_mod_cast jp) jr dat).trans
    exact (div_le_iff₀ jp).mpr (by have := (div_lt_iff₀ ηp).mp hi; linarith)
  obtain ⟨d,B,dp,cap⟩ := bounded_of_low_mass_cover (fun _ => True) I (fun r => 2^r)
    (fun _ _ _ _ _ _ h => h) upper light k 2
  apply (Set.finite_Iic B).subset
  rintro n ⟨h,ct⟩
  apply cap trivial h _ ct
  intro p pm
  by_cases p2 : p=2
  · exact Or.inl (by omega)
  · exact Or.inr ⟨twoOrder p,Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨p2,pm⟩),
      Nat.prime_of_mem_primeFactors pm,p2,rfl⟩

theorem finite_unitary_perfect_iff_two_orders :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      ∃ k : ℕ, ∀n : ℕ, Erdos1052.IsUnitaryPerfect n →
        ((n.primeFactors.erase 2).image (fun p => orderOf (2 : ZMod p))).card≤k := by
  constructor
  · intro fin
    obtain ⟨k,ub⟩ := (fin.image (fun n : ℕ => ((n.primeFactors.erase 2).image twoOrder).card)).bddAbove
    exact ⟨k,fun n h => ub ⟨n,h,rfl⟩⟩
  · rintro ⟨k,cap⟩; exact (finite_of_two_order_count k).subset (fun n h => ⟨h,cap n h⟩)

private abbrev listedOrders : Finset ℕ := {1,2,3,4,8,10,11,12,18}
private abbrev principalOrders : Finset ℕ := {2,3,4,10,12}

private def smallOrderRow : ℕ → Finset ℕ
  | 2 => {3}
  | 3 => {7}
  | 4 => {5}
  | 8 => {17}
  | 10 => {11}
  | 11 => {23,89}
  | 12 => {13}
  | 18 => {19}
  | _ => ∅

private def orderTest (r p : ℕ) : Prop :=
  2^r%p=1 ∧ (r%2=0 → 2^(r/2)%p≠1)

private instance (r p : ℕ) : Decidable (orderTest r p) := by unfold orderTest; infer_instance

private lemma order_test_of_order {p r : ℕ} (pr : p.Prime) (p2 : p≠2) (ord : twoOrder p=r) :
    orderTest r p := by
  obtain ⟨rp,_,_,cycle⟩ := order_data pr p2 ord
  refine ⟨(cycle r).mpr (dvd_refl _),?_⟩
  intro even eq
  have dvd := (cycle (r/2)).mp eq
  have bad := Nat.le_of_dvd (by omega : 0<r/2) dvd
  omega

private lemma small_order_row_correct : ∀r∈listedOrders,∀p∈(2^r-1:ℕ).primeFactors,
    r∣p-1 → orderTest r p → p∈smallOrderRow r := by decide +kernel

private lemma in_small_order_row {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (ord : twoOrder p=r)
    (small : r∈listedOrders) : p∈smallOrderRow r := by
  obtain ⟨rp,div,dv,_⟩ := order_data pp p2 ord
  have nz := Nat.one_lt_two_pow rp.ne'
  exact small_order_row_correct r small p (Nat.mem_primeFactors.mpr ⟨pp,dv,by omega⟩) div
    (order_test_of_order pp p2 ord)

private def orderTrials (r : ℕ) :=
  ((Finset.Icc 1 24).image (fun t => r*t+1)).filter (orderTest r)

private def trialLoss (r : ℕ) : ℚ := ∑p∈orderTrials r,1/((p:ℚ)+1)

private def trialOK (r : ℕ) : Prop := r∉listedOrders → trialLoss r+1/(24*(r.log2:ℚ))≤1/18
private instance (r : ℕ) : Decidable (trialOK r) := by unfold trialOK; infer_instance

private lemma order_trials_2 : ∀r∈Finset.Icc 2 11,trialOK r := by decide +kernel
private lemma order_trials_12 : ∀r∈Finset.Icc 12 21,trialOK r := by decide +kernel
private lemma order_trials_22 : ∀r∈Finset.Icc 22 31,trialOK r := by decide +kernel
private lemma order_trials_32 : ∀r∈Finset.Icc 32 41,trialOK r := by decide +kernel
private lemma order_trials_42 : ∀r∈Finset.Icc 42 51,trialOK r := by decide +kernel
private lemma order_trials_52 : ∀r∈Finset.Icc 52 61,trialOK r := by decide +kernel
private lemma order_trials_62 : ∀r∈Finset.Icc 62 71,trialOK r := by decide +kernel
private lemma order_trials_72 : ∀r∈Finset.Icc 72 81,trialOK r := by decide +kernel
private lemma order_trials_82 : ∀r∈Finset.Icc 82 91,trialOK r := by decide +kernel
private lemma order_trials_92 : ∀r∈Finset.Icc 92 101,trialOK r := by decide +kernel
private lemma order_trials_102 : ∀r∈Finset.Icc 102 111,trialOK r := by decide +kernel
private lemma order_trials_112 : ∀r∈Finset.Icc 112 121,trialOK r := by decide +kernel
private lemma order_trials_122 : ∀r∈Finset.Icc 122 127,trialOK r := by decide +kernel

private lemma trial_estimate {r : ℕ} (hr : r∈Finset.Icc 2 127) : trialOK r := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
  by_cases b2 : r≤11
  · exact order_trials_2 _ (Finset.mem_Icc.mpr ⟨by omega,b2⟩)
  by_cases b12 : r≤21
  · exact order_trials_12 _ (Finset.mem_Icc.mpr ⟨by omega,b12⟩)
  by_cases b22 : r≤31
  · exact order_trials_22 _ (Finset.mem_Icc.mpr ⟨by omega,b22⟩)
  by_cases b32 : r≤41
  · exact order_trials_32 _ (Finset.mem_Icc.mpr ⟨by omega,b32⟩)
  by_cases b42 : r≤51
  · exact order_trials_42 _ (Finset.mem_Icc.mpr ⟨by omega,b42⟩)
  by_cases b52 : r≤61
  · exact order_trials_52 _ (Finset.mem_Icc.mpr ⟨by omega,b52⟩)
  by_cases b62 : r≤71
  · exact order_trials_62 _ (Finset.mem_Icc.mpr ⟨by omega,b62⟩)
  by_cases b72 : r≤81
  · exact order_trials_72 _ (Finset.mem_Icc.mpr ⟨by omega,b72⟩)
  by_cases b82 : r≤91
  · exact order_trials_82 _ (Finset.mem_Icc.mpr ⟨by omega,b82⟩)
  by_cases b92 : r≤101
  · exact order_trials_92 _ (Finset.mem_Icc.mpr ⟨by omega,b92⟩)
  by_cases b102 : r≤111
  · exact order_trials_102 _ (Finset.mem_Icc.mpr ⟨by omega,b102⟩)
  by_cases b112 : r≤121
  · exact order_trials_112 _ (Finset.mem_Icc.mpr ⟨by omega,b112⟩)
  exact order_trials_122 _ (Finset.mem_Icc.mpr ⟨by omega,hi⟩)

private lemma order_row_loss (S : Finset ℕ) {r : ℕ} (rp : 0<r)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ twoOrder p=r) (unusual : r∉principalOrders) :
    (∑p∈S,1/((p:ℚ)+1))≤1/18 := by
  classical
  by_cases listed : r∈listedOrders
  · have sub : S⊆smallOrderRow r := fun p m => in_small_order_row (data p m).1
      (data p m).2.1 (data p m).2.2 listed
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
      ((by decide +kernel : ∀v∈listedOrders,v∉principalOrders →
        (∑p∈smallOrderRow v,1/((p:ℚ)+1))≤1/18) r listed unusual)
  have r2 : 2≤r := by
    by_contra! h
    have eq : r=1 := by omega
    exact listed (eq ▸ (by decide : 1∈listedOrders))
  let j := r.log2
  have jp : 0<j := (Nat.le_log2 (by omega : r≠0)).mpr (by simpa using r2)
  have ct := order_count (Nat.log2_self_le (by omega : r≠0)) data rp
  let L := S.filter (fun p => p≤24*r+1)
  let T := S.filter (fun p => ¬p≤24*r+1)
  let f := fun p : ℕ => 1/((p:ℚ)+1)
  have split : (∑p∈L,f p)+(∑p∈T,f p)=∑p∈S,f p := Finset.sum_filter_add_sum_filter_not ..
  have sub : L⊆orderTrials r := by
    intro p m
    obtain ⟨sm,le⟩ := Finset.mem_filter.mp m
    obtain ⟨pp,p2,ord⟩ := data p sm
    obtain ⟨t,eq⟩ := (order_data pp p2 ord).2.1
    have pe : p=r*t+1 := by have := pp.two_le; omega
    have pos : 0<t := by
      by_contra! h
      have eqt : t=0 := by omega
      rw [eqt,mul_zero] at pe
      have := pp.two_le
      omega
    have max : t≤24 := Nat.le_of_mul_le_mul_left (by omega : r*t≤r*24) rp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨pos,max⟩,pe.symm⟩,
      order_test_of_order pp p2 ord⟩
  have tail : (∑p∈T,f p)≤1/(24*(j:ℚ)) := calc
    _ ≤ ∑_p∈T, (1:ℚ)/(24*r) := Finset.sum_le_sum fun p m => by
      have z := (Finset.mem_filter.mp m).2
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 24*r≤p+1 by omega)
    _ = (T.card:ℚ)/(24*r) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      have le : j*T.card≤r := (Nat.mul_le_mul_left j (show T.card≤S.card from Finset.card_filter_le ..)).trans ct
      have lr : (j:ℚ)*T.card≤r := by exact_mod_cast le
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
  change (∑p∈S,f p)≤_
  rw [←split]
  by_cases small : r≤127
  · have near : (∑p∈L,f p)≤trialLoss r := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [f]; positivity)
    exact (add_le_add near tail).trans (trial_estimate (Finset.mem_Icc.mpr ⟨r2,small⟩) listed)
  · let K := Finset.Icc 1 24
    let F := fun t : ℕ => r*t+1
    have near : (∑p∈L,f p)≤1/32 := calc
      _ ≤ ∑p∈K.image F,f p := Finset.sum_le_sum_of_subset_of_nonneg (sub.trans (Finset.filter_subset ..))
        (fun _ _ _ => by dsimp [f]; positivity)
      _ = ∑t∈K,f (F t) := Finset.sum_image fun x _ y _ eq =>
        Nat.eq_of_mul_eq_mul_left rp (Nat.add_right_cancel eq)
      _ ≤ ∑t∈K,1/(((128*t+1:ℕ):ℚ)+1) := Finset.sum_le_sum fun t _ => by
        apply one_div_le_one_div_of_le (by positivity)
        have le := Nat.mul_le_mul_right t (show 128≤r by omega)
        dsimp [F]; exact_mod_cast (show 128*t+1+1≤r*t+1+1 by omega)
      _ ≤ _ := by decide +kernel
    have jj : 7≤j := (Nat.le_log2 (by omega : r≠0)).mpr (by norm_num; omega)
    have te := tail.trans (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<24*7) (by exact_mod_cast (Nat.mul_le_mul_left 24 jj)))
    linarith

private def orderFloor (r : ℕ) : ℚ :=
  if r∈principalOrders then ∏p∈smallOrderRow r,(p:ℚ)/(p+1) else 17/18

private lemma order_floor_range (r : ℕ) : 0≤orderFloor r ∧ orderFloor r≤1 := by
  unfold orderFloor
  split_ifs
  · exact ⟨Finset.prod_nonneg (fun _ _ => by positivity),Finset.prod_le_one (fun _ _ => by positivity)
      (fun p _ => (div_le_one (by positivity)).mpr (by linarith))⟩
  · norm_num

private lemma floor_bounds_row (S : Finset ℕ) (w : ℕ → ℕ) (r : ℕ)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ twoOrder p=r ∧ p≤w p) :
    orderFloor r ≤ ∏p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  by_cases special : r∈principalOrders
  · have listed : r∈listedOrders := (by decide : principalOrders⊆listedOrders) special
    have sub : S⊆smallOrderRow r := fun p m => in_small_order_row (data p m).1 (data p m).2.1 (data p m).2.2.1 listed
    rw [orderFloor,if_pos special]
    apply (Finset.prod_le_prod_of_subset_of_le_one (f:=fun p : ℕ => (p:ℚ)/(p+1)) sub (fun _ _ => by positivity)
      (fun p _ _ => (div_le_one (by positivity)).mpr (by linarith))).trans
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro p m
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have le : (p:ℚ)≤w p := by exact_mod_cast (data p m).2.2.2
    linarith
  · rw [orderFloor,if_neg special]
    rcases S.eq_empty_or_nonempty with empty|⟨p,pm⟩
    · rw [empty,Finset.prod_empty]; norm_num
    have rp := (order_data (data p pm).1 (data p pm).2.1 (data p pm).2.2.1).1
    have row := order_row_loss S rp (fun q m => ⟨(data q m).1,(data q m).2.1,(data q m).2.2.1⟩) special
    have bound := (Finset.sum_le_sum (s:=S) (fun q m => one_div_le_one_div_of_le
      (by positivity : (0:ℚ)<q+1) (show (q:ℚ)+1≤(w q:ℚ)+1 by exact_mod_cast Nat.succ_le_succ (data q m).2.2.2))).trans row
    have loss := inverse_product_loss S w
    linarith

private lemma floors_control (S A : Finset ℕ) (w : ℕ → ℕ)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ p≤w p) (cover : ∀p∈S,twoOrder p∈A) :
    (∏r∈A,orderFloor r) ≤ ∏p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  rw [←Finset.prod_fiberwise_of_maps_to cover]
  apply Finset.prod_le_prod (fun r _ => (order_floor_range r).1)
  intro r _
  apply floor_bounds_row
  intro p m
  obtain ⟨pm,eq⟩ := Finset.mem_filter.mp m
  exact ⟨(data p pm).1,(data p pm).2.1,eq,(data p pm).2.2⟩

private lemma four_order_products (A : Finset ℕ) (ct : A.card≤4) :
    385/768 ≤ ∏r∈A,orderFloor r ∧ (¬A⊆principalOrders → 33/64 < ∏r∈A,orderFloor r) := by
  classical
  let E := A.filter (fun r => r∈principalOrders)
  let V := A.filter (fun r => r∉principalOrders)
  have sub : E⊆principalOrders := fun _ m => (Finset.mem_filter.mp m).2
  have size : E.card+V.card=A.card := Finset.card_filter_add_card_filter_not ..
  have exp : V.card≤4-E.card := by omega
  have tail : (17/18:ℚ)^(4-E.card)≤(17/18)^V.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) exp
  have split : (∏r∈A,orderFloor r)=(∏r∈E,orderFloor r)*(17/18)^V.card := by
    rw [←Finset.prod_filter_mul_prod_filter_not A (fun r => r∈principalOrders) orderFloor]
    congr 1
    calc
      _ = ∏_r∈V,(17/18:ℚ) := Finset.prod_congr rfl (fun r m => if_neg (Finset.mem_filter.mp m).2)
      _ = _ := Finset.prod_const ..
  have bd := mul_le_mul_of_nonneg_left tail (Finset.prod_nonneg (s:=E) (fun r _ => (order_floor_range r).1))
  rw [←split] at bd
  have cert := (by decide +kernel : ∀T∈principalOrders.powerset,T.card≤4 →
    385/768≤(∏r∈T,orderFloor r)*(17/18)^(4-T.card) ∧
    (T.card≤3 → 33/64<(∏r∈T,orderFloor r)*(17/18)^(4-T.card))) E (Finset.mem_powerset.mpr sub) (by omega)
  refine ⟨cert.1.trans bd,?_⟩
  intro outside
  have ne : V.Nonempty := by
    by_contra! none
    apply outside
    intro r m
    by_contra miss
    have mem : r∈V := Finset.mem_filter.mpr ⟨m,miss⟩
    simp [none] at mem
  exact (cert.2 (by have := Finset.card_pos.mpr ne; omega)).trans_le bd

/-- Exact classification allowing at most four distinct multiplicative orders
of two among the odd prime divisors. -/
theorem classify_four_two_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : ((n.primeFactors.erase 2).image (fun p => orderOf (2 : ZMod p))).card≤4) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  classical
  by_cases low : n.factorization 2≤4
  · rcases classify_binary_exponent_at_most_four h low with e|e|e <;> tauto
  let O := n.primeFactors.erase 2
  let A := O.image twoOrder
  let w := fun p : ℕ => p^n.factorization p
  have props (p : ℕ) (m : p∈O) : p.Prime ∧ p≠2 ∧ p≤w p := by
    obtain ⟨p2,pf⟩ := Finset.mem_erase.mp m
    have pp := Nat.prime_of_mem_primeFactors pf
    have e := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    exact ⟨pp,p2,Nat.le_self_pow e.ne' _⟩
  have principal : A⊆principalOrders := by
    by_contra miss
    have forced := ((four_order_products A few).2 miss).trans_le (floors_control O A w props (fun p m => Finset.mem_image_of_mem _ m))
    have upper := (odd_inverse_product_bounds h).1
    have pow : (32:ℚ)≤2^n.factorization 2 := (by norm_num : (32:ℚ)=2^5) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
    have small := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32) pow
    change 33/64<∏p∈O,(w p:ℚ)/((w p:ℚ)+1) at forced
    change (∏p∈O,(w p:ℚ)/((w p:ℚ)+1))≤(1+1/(2:ℚ)^n.factorization 2)/2 at upper
    linarith
  apply classify_odd_exponents_up_to_twentynine h
  intro p pf hi
  have om : p∈O := Finset.mem_erase.mpr ⟨by omega,pf⟩
  have m := principal (Finset.mem_image_of_mem _ om)
  have row := in_small_order_row (props p om).1 (props p om).2.1 rfl ((by decide : principalOrders⊆listedOrders) m)
  have le := (by decide +kernel : ∀r∈principalOrders,∀p∈smallOrderRow r,p≤13) _ m p row
  omega

theorem four_two_orders_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ ((n.primeFactors.erase 2).image
      (fun p => orderOf (2 : ZMod p))).card≤4) ↔ n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨h,c⟩; exact classify_four_two_orders h c
  · intro cases
    refine ⟨((unitary_perfect_in_square_classes_through_29_iff n).mpr cases).1,Finset.card_image_le.trans ?_⟩
    rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

private lemma odd_prime_component_data {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (m : p∈n.primeFactors.erase 2) : p.Prime ∧ p≠2 ∧ p≤p^n.factorization p := by
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp m
  have pp := Nat.prime_of_mem_primeFactors pf
  have e := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  exact ⟨pp,p2,Nat.le_self_pow e.ne' _⟩

/-- The reciprocal contribution outside any four chosen orders has an
explicit lower bound, approaching 1/385 as the binary exponent grows. -/
theorem mass_outside_four_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (A : Finset ℕ) (small : A.card≤4) :
    1-384/(2:ℚ)^n.factorization 2 ≤ 385*∑p∈(n.primeFactors.erase 2).filter
      (fun p => orderOf (2 : ZMod p)∉A),1/(((p^n.factorization p:ℕ):ℚ)+1) := by
  classical
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => twoOrder p∈A)
  let T := O.filter (fun p => twoOrder p∉A)
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  have floor : 385/768≤∏p∈S,f p := ((four_order_products A small).1).trans (floors_control S A w
    (fun p m => odd_prime_component_data h (Finset.mem_filter.mp m).1) (fun p m => (Finset.mem_filter.mp m).2))
  have pos : 0≤∏p∈T,f p := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have comp := mul_le_mul_of_nonneg_right floor pos
  have split : (∏p∈S,f p)*(∏p∈T,f p)=∏p∈O,f p := Finset.prod_filter_mul_prod_filter_not ..
  rw [split] at comp
  have cap := comp.trans (odd_inverse_product_bounds h).1
  have loss := inverse_product_loss T w
  change 1-(∑p∈T,1/((w p:ℚ)+1))≤∏p∈T,f p at loss
  change 1-384/(2:ℚ)^n.factorization 2≤385*∑p∈T,1/((w p:ℚ)+1)
  rw [show 384/(2:ℚ)^n.factorization 2=384*(1/2^n.factorization 2) by ring]
  linarith only [cap,loss]

/-- Five distinct orders already occur among components of size at most
1540(a+1), for every unitary perfect number with a at least nine. -/
theorem five_small_two_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 9≤n.factorization 2) :
    5≤(((n.primeFactors.erase 2).filter (fun p => p^n.factorization p+1≤1540*(n.factorization 2+1))).image
      (fun p => orderOf (2 : ZMod p))).card := by
  classical
  let a := n.factorization 2
  let O := n.primeFactors.erase 2
  let w := fun p : ℕ => p^n.factorization p
  let B := O.filter (fun p => w p+1≤1540*(a+1))
  let A := B.image twoOrder
  let T := O.filter (fun p => twoOrder p∉A)
  change 5≤A.card
  by_contra! small
  have mass := mass_outside_four_orders h A (by omega)
  change 1-384/(2:ℚ)^a≤385*∑p∈T,1/((w p:ℚ)+1) at mass
  have pw : (512:ℚ)≤2^a := (by norm_num : (512:ℚ)=2^9) ▸ pow_le_pow_right₀ (by norm_num) ha
  have frac := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤384) (by norm_num : (0:ℚ)<512) pw
  have lower : (1:ℚ)/1540≤∑p∈T,1/((w p:ℚ)+1) := by linarith
  have ne : T.Nonempty := by
    by_contra! nil
    rw [nil,Finset.sum_empty] at lower
    norm_num at lower
  have all (p : ℕ) (m : p∈T) : 1540*(a+1)<w p+1 := by
    by_contra! le
    exact (Finset.mem_filter.mp m).2 (Finset.mem_image_of_mem twoOrder
      (show p∈B from Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,le⟩))
  have count := odd_card_bound h
  rw [←Nat.factorization_def n Nat.prime_two] at count
  have card : T.card≤a+1 := (Finset.card_le_card (show T⊆n.primeFactors.filter (fun p => p≠2) from
    fun p m => by obtain ⟨p2,pf⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp m).1; exact Finset.mem_filter.mpr ⟨pf,p2⟩)).trans count
  have upper : (∑p∈T,1/((w p:ℚ)+1))<1/1540 := calc
    _ < ∑_p∈T,(1:ℚ)/(1540*(a+1)) := Finset.sum_lt_sum_of_nonempty ne fun p m =>
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast all p m)
    _ = (T.card:ℚ)/(1540*(a+1)) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      have le : (T.card:ℚ)≤a+1 := by exact_mod_cast card
      linarith
  exact (not_lt_of_ge lower) upper

/-- The order of 2 at a prime dividing 2^a+1 has the form 2a/c for an
odd divisor c of a. It contains the entire binary factor of 2a. -/
private lemma seed_order_index {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (ha : 0<a)
    (dv : p∣2^a+1) :
    (∃ c∈(ordCompl[2] a).divisors, twoOrder p=2*a/c) ∧
      2^(a.factorization 2+1)∣twoOrder p := by
  let r := twoOrder p
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left z
  have nn : (-1:ZMod p)≠1 := by
    intro eq
    have zero : (2:ZMod p)=0 := by linear_combination -eq
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have dr : r∣2*a := orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm,pow_mul,neg]; norm_num)
  have no : ¬r∣a := fun e => nn (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp e))
  obtain ⟨c,eq⟩ := dr
  have cp : 0<c := by by_contra! hc; have zero : c=0 := Nat.eq_zero_of_le_zero hc; simp [zero] at eq; omega
  have odd : ¬2∣c := by
    rintro ⟨j,hj⟩
    apply no
    exact ⟨j,by rw [hj] at eq; nlinarith only [eq]⟩
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have cd : c∣a := co.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left c r)
  have cm := Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd cd odd,(Nat.ordCompl_pos _ ha.ne').ne'⟩
  have binary : 2^(a.factorization 2+1)∣2*a := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd a 2)
  refine ⟨⟨c,cm,by change r=2*a/c; rw [eq,Nat.mul_div_cancel _ cp]⟩,?_⟩
  exact (co.pow_left _).dvd_of_dvd_mul_right (eq ▸ binary)

private lemma seed_and_outside_order_count (S : Finset ℕ) {a : ℕ} (ha : 0<a)
    (odd : ∀p∈S,p.Prime ∧ p≠2) :
    (S.image twoOrder).card ≤ (ordCompl[2] a).divisors.card+
      ((S.filter (fun p => ¬p∣2^a+1)).image twoOrder).card := by
  classical
  let V := (S.filter (fun p => ¬p∣2^a+1)).image twoOrder
  let D := (ordCompl[2] a).divisors
  have sub : S.image twoOrder⊆(D.image (fun c => 2*a/c))∪V := by
    intro r m
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp m
    by_cases dv : p∣2^a+1
    · obtain ⟨c,cm,eq⟩ := (seed_order_index (odd p pm).1 (odd p pm).2 ha dv).1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,cm,eq.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨pm,dv⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_image_le (s:=D)) V.card))

private lemma all_odd_order_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((n.primeFactors.erase 2).image twoOrder).card≤(ordCompl[2] (n.factorization 2)).divisors.card+
      (((n.primeFactors.erase 2).filter (fun p => ¬p∣2^n.factorization 2+1)).image twoOrder).card := by
  have ha : 0<n.factorization 2 := by
    by_contra! z
    rcases classify_binary_exponent_at_most_four h (by omega) with rfl|rfl|rfl <;> revert z <;> decide +kernel
  exact seed_and_outside_order_count _ ha (fun p m => ⟨(odd_prime_component_data h m).1,(odd_prime_component_data h m).2.1⟩)

/-- A cap on the odd-part divisor count of a and on the number of orders
away from the seed gives a finite family. -/
theorem finite_of_seed_divisors_and_outside_orders (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      (ordCompl[2] (n.factorization 2)).divisors.card+
      (((n.primeFactors.erase 2).filter (fun p => ¬p∣2^n.factorization 2+1)).image
        (fun p => orderOf (2 : ZMod p))).card≤k}.Finite := by
  classical
  apply (finite_of_two_order_count k).subset
  rintro n ⟨h,bound⟩
  exact ⟨h,(all_odd_order_count h).trans bound⟩

/-- The first four solutions are the complete list when the number of
divisors of the odd part of a, plus the number of distinct outside
orders, is at most four. -/
theorem four_seed_divisors_and_outside_orders_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (ordCompl[2] (n.factorization 2)).divisors.card+
      (((n.primeFactors.erase 2).filter (fun p => ¬p∣2^n.factorization 2+1)).image
        (fun p => orderOf (2 : ZMod p))).card≤4) ↔ n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨h,cap⟩; exact classify_four_two_orders h ((all_odd_order_count h).trans cap)
  · intro cases
    refine ⟨((unitary_perfect_in_square_classes_through_29_iff n).mpr cases).1,
      (Nat.add_le_add_left Finset.card_image_le _).trans ?_⟩
    rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

/-- For a large binary exponent, the orders already visible on small
off-seed components, together with the possible seed orders, number at
least five. -/
theorem five_small_outside_orders_and_seed_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 9≤n.factorization 2) :
    let a := n.factorization 2
    let B := (n.primeFactors.erase 2).filter (fun p => p^n.factorization p+1≤1540*(a+1))
    5≤(ordCompl[2] a).divisors.card+((B.filter (fun p => ¬p∣2^a+1)).image (fun p => orderOf (2 : ZMod p))).card := by
  dsimp only
  apply (five_small_two_orders h ha).trans
  apply seed_and_outside_order_count _ (by omega)
  intro p pm
  have dat := odd_prime_component_data h (Finset.mem_filter.mp pm).1
  exact ⟨dat.1,dat.2.1⟩

/-- If 4 divides a and p divides 2^a+1, the square root of two modulo
p contributes an additional factor of two to the spacing of p. -/
theorem seed_prime_spacing {a p : ℕ} (ha : 0<a) (a4 : 4∣a) (pp : p.Prime) (p2 : p≠2)
    (dv : p∣2^a+1) : 2^(a.factorization 2+2)∣p-1 := by
  have : Fact p.Prime := ⟨pp⟩
  let r := twoOrder p
  have rdiv := (seed_order_index pp p2 ha dv).2
  have rd := (order_data pp p2 (rfl : twoOrder p=r)).2.1
  have t : 2≤a.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp a4
  have eight : 8∣p-1 := ((Nat.pow_dvd_pow 2 (by omega : 3≤a.factorization 2+1)).trans rdiv).trans rd
  obtain ⟨y,eq⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inl (by have := pp.two_le; omega))
  have yn : y≠0 := by
    rintro rfl
    simp only [mul_zero] at eq
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have ord : r∣(p-1)/2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    change (2:ZMod p)^((p-1)/2)=1
    rw [eq,←pow_two,←pow_mul,show 2*((p-1)/2)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one yn)
  have full := Nat.mul_dvd_mul_left 2 (rdiv.trans ord)
  rw [show 2*((p-1)/2)=p-1 by omega] at full
  simpa [pow_succ'] using full

/-- Odd prime divisors of n which do not divide the binary seed. -/
private abbrev outsideBasesBySeed (n : ℕ) :=
  (n.primeFactors.erase 2).filter (fun q => ¬q∣2^n.factorization 2+1)
/-- The part of 1 + p^vₚ(n) supported on odd primes outside the seed. -/
private def outsideRow (n p : ℕ) :=
  ∏q∈outsideBasesBySeed n,q^(1+p^n.factorization p).factorization q

private theorem modeq_one_prod (S : Finset ℕ) (f : ℕ→ℕ) (M : ℕ) (ok : ∀q∈S,f q ≡ 1 [MOD M]) :
    (∏q∈S,f q) ≡ 1 [MOD M] :=
  Finset.prod_induction f (fun z => z ≡ 1 [MOD M]) (fun _ _ x y => by simpa using x.mul y) (Nat.ModEq.refl _) ok

private lemma row_reduces_to_odd_half {n p M : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors.erase 2)
    (inside : ∀q : ℕ,q.Prime → q≠2 → q∣2^n.factorization 2+1 → q ≡ 1 [MOD M])
    (halfOdd : ¬2∣(1+p^n.factorization p)/2) :
    outsideRow n p ≡ (1+p^n.factorization p)/2 [MOD M] := by
  classical
  let a := n.factorization 2
  let e := n.factorization p
  obtain ⟨pp,p2,_⟩ := odd_prime_component_data h pm
  have even : 2∣1+p^e := by have po := (pp.odd_of_ne_two p2).pow (n:=e); obtain ⟨k,eq⟩ := po; omega
  let y := (1+p^e)/2
  have eq : 2*y=1+p^e := Nat.mul_div_cancel' even
  have yp : 0<y := by have := pow_pos pp.pos e; omega
  have yodd : ¬2∣y := halfOdd
  let U := outsideBasesBySeed n
  let g := fun q : ℕ => q^y.factorization q
  let B := y.primeFactors.filter (fun q => ¬q∣2^a+1)
  let C := y.primeFactors.filter (fun q => ¬¬q∣2^a+1)
  have bal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have yd : y∣2*n := (dvd_mul_left y 2).trans (eq ▸ (bal ▸ Finset.dvd_prod_of_mem
    (fun b => 1+b^n.factorization b) (Finset.mem_erase.mp pm).2))
  have sub : B⊆U := by
    intro q m
    obtain ⟨qm,miss⟩ := Finset.mem_filter.mp m
    have qd := Nat.dvd_of_mem_primeFactors qm
    have pr := Nat.prime_of_mem_primeFactors qm
    have q2 : q≠2 := fun eq => yodd (eq ▸ qd)
    have dn := (pr.dvd_mul.mp (qd.trans yd)).resolve_left (fun dv => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pr,dn,h.2.ne'⟩⟩,miss⟩
  have actual : (∏q∈B,g q)=outsideRow n p := calc
    _ = ∏q∈U,g q := Finset.prod_subset sub (fun q qm miss => by
      have no : q∉y.primeFactors := fun m => miss (Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp qm).2⟩)
      rw [show g q=q^y.factorization q by rfl,(show y.factorization q=0 from Finsupp.notMem_support_iff.mp no),pow_zero])
    _ = _ := Finset.prod_congr rfl (fun q qm => by
      have q2 := (Finset.mem_erase.mp (Finset.mem_filter.mp qm).1).1
      change q^y.factorization q=q^(1+p^e).factorization q
      rw [←eq,Nat.factorization_mul (by decide) yp.ne',Finsupp.add_apply,Nat.prime_two.factorization]
      simp [Ne.symm q2])
  have cp : (∏q∈C,g q) ≡ 1 [MOD M] := by
    apply modeq_one_prod
    intro q m
    obtain ⟨qm,sd⟩ := Finset.mem_filter.mp m
    have pr := Nat.prime_of_mem_primeFactors qm
    have q2 : q≠2 := fun eq => yodd (eq ▸ Nat.dvd_of_mem_primeFactors qm)
    have red := inside q pr q2 (not_not.mp sd)
    simpa [g] using red.pow (y.factorization q)
  have split : (∏q∈B,g q)*(∏q∈C,g q)=y :=
    (Finset.prod_filter_mul_prod_filter_not y.primeFactors (fun q => ¬q∣2^a+1) g).trans
      (Nat.prod_primeFactors_pow_factorization yp.ne').symm
  rw [actual] at split
  have transfer := (Nat.ModEq.refl (outsideRow n p)).mul cp
  rw [split,mul_one] at transfer
  exact transfer.symm

/-- For 4 dividing the binary exponent, the product supplied to outside
primes by each individual seed component is 1 modulo twice the binary
part of the exponent. The number and multiplicities of the recipients
are arbitrary. -/
theorem outside_input_row_congruence {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a4 : 4∣n.factorization 2) (pm : p∈n.primeFactors.erase 2) (seed : p∣2^n.factorization 2+1) :
    outsideRow n p ≡ 1 [MOD 2^((n.factorization 2).factorization 2+1)] := by
  classical
  let a := n.factorization 2
  let M := 2^(a.factorization 2+1)
  let e := n.factorization p
  have ha : 0<a := by
    by_contra! z
    rcases classify_binary_exponent_at_most_four h (by omega : a≤4) with rfl|rfl|rfl <;> revert z <;> decide +kernel
  have source (q : ℕ) (pr : q.Prime) (q2 : q≠2) (dv : q∣2^a+1) : q ≡ 1 [MOD 2*M] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' pr.one_lt.le).mpr
    simpa only [M,pow_succ' 2 (a.factorization 2+1)] using seed_prime_spacing ha a4 pr q2 dv
  obtain ⟨pp,p2,_⟩ := odd_prime_component_data h pm
  have power : p^e ≡ 1 [MOD 2*M] := by simpa using (source p pp p2 seed).pow e
  have plus := power.add_left 1
  have even : 2∣1+p^e := by have po := (pp.odd_of_ne_two p2).pow (n:=e); obtain ⟨k,eq⟩ := po; omega
  let y := (1+p^e)/2
  have eq : 2*y=1+p^e := Nat.mul_div_cancel' even
  have yr : y ≡ 1 [MOD M] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (by simpa [eq] using
    (show 1+p^e ≡ 1+1 [MOD 2*M] from plus) : 2*y ≡ 2*1 [MOD 2*M])
  have m2 : 2∣M := dvd_pow_self _ (Nat.succ_ne_zero _)
  have yodd : ¬2∣y := by
    have dd := m2.trans yr.symm.dvd'
    omega
  exact (row_reduces_to_odd_half h pm (fun q pr q2 d =>
    (source q pr q2 d).of_dvd (dvd_mul_left M 2)) yodd).trans yr

private theorem even_seed_row_half {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a2 : 2∣n.factorization 2) (pm : p∈n.primeFactors.erase 2) (seed : p∣2^n.factorization 2+1) :
    p%4=1 ∧ p^n.factorization p%4=1 ∧ outsideRow n p%4=(1+p^n.factorization p)/2%4 := by
  let a := n.factorization 2
  let e := n.factorization p
  have ha : 0<a := positive_binary_component h
  have t : 1≤a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha.ne').mp a2
  have inside (q : ℕ) (pr : q.Prime) (q2 : q≠2) (d : q∣2^a+1) : q ≡ 1 [MOD 4] := by
    have rd := (seed_order_index pr q2 ha d).2.trans (order_data pr q2 rfl).2.1
    have four := (Nat.pow_dvd_pow 2 (by omega : 2≤a.factorization 2+1)).trans rd
    exact ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr four).symm
  obtain ⟨pp,p2,_⟩ := odd_prime_component_data h pm
  have base := inside p pp p2 seed
  have pow4 : p^e ≡ 1 [MOD 4] := by simpa using base.pow e
  change p^e%4=1%4 at pow4
  have halfOdd : ¬2∣(1+p^e)/2 := by omega
  have row := row_reduces_to_odd_half h pm inside halfOdd
  change outsideRow n p % 4 = (1+p^e)/2%4 at row
  exact ⟨base,pow4,row⟩

/-- For every even binary exponent, the outside contribution in a seed
row is 3 modulo 4 precisely when its base is 5 modulo 8 and its
exponent is odd. In every other case the contribution is 1 modulo 4. -/
theorem outside_input_row_mod_four {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a2 : 2∣n.factorization 2) (pm : p∈n.primeFactors.erase 2) (seed : p∣2^n.factorization 2+1) :
    outsideRow n p % 4 = if p%8=5 ∧ n.factorization p%2=1 then 3 else 1 := by
  let e := n.factorization p
  obtain ⟨base,_,row⟩ := even_seed_row_half h a2 pm seed
  rw [row]
  change (1+p^e)/2%4 = if p%8=5 ∧ e%2=1 then 3 else 1
  change p%4=1%4 at base
  by_cases five : p%8=5
  · have b5 : p ≡ 5 [MOD 8] := five
    have cyc : p^2 ≡ 1 [MOD 8] := (b5.pow 2).trans (by decide)
    have sq (k : ℕ) : p^(2*k) ≡ 1 [MOD 8] := by rw [pow_mul]; simpa using cyc.pow k
    obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' e
    · have x := sq k
      change p^(2*k)%8=1%8 at x
      rw [hk]
      simp only [five,true_and]
      split <;> omega
    · have x := (sq k).mul b5
      change (p^(2*k)*p)%8=(1*5)%8 at x
      rw [hk,pow_succ]
      simp only [five,true_and]
      split <;> omega
  · have b1 : p ≡ 1 [MOD 8] := by change p%8=1%8; omega
    have x : p^e ≡ 1 [MOD 8] := by simpa using b1.pow e
    change p^e%8=1%8 at x
    simp only [five,false_and,if_false]
    omega

private lemma multiply_seed_residues (S : Finset ℕ) (P I : ℕ→ℕ)
    (rows : ∀p∈S, Odd (I p) ∧ P p ≡ 2*I p+7 [MOD 8]) :
    Odd (∏p∈S,I p) ∧ (∏p∈S,P p) ≡ 2*(∏p∈S,I p)+7 [MOD 8] := by
  have combine (x y : ℕ) (hx : Odd x) (hy : Odd y) :
      (2*x+7)*(2*y+7) ≡ 2*(x*y)+7 [MOD 8] := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    change _%8=_%8
    ring_nf
    omega
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨by decide,by decide⟩
  | @insert x S miss ih =>
    obtain ⟨xo,xr⟩ := rows x (Finset.mem_insert_self ..)
    obtain ⟨so,sr⟩ := ih (fun p m => rows p (Finset.mem_insert_of_mem m))
    simp only [Finset.prod_insert miss]
    exact ⟨xo.mul so,(xr.mul sr).trans (combine _ _ xo so)⟩

/-- For any even binary exponent, the seed part of the original number
modulo eight determines the total outside input modulo four. -/
theorem even_seed_product_determines_outside_input {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a2 : 2∣n.factorization 2) :
    let S := (n.primeFactors.erase 2).filter (fun p => p∣2^n.factorization 2+1)
    (∏p∈S,p^n.factorization p) ≡ 2*(∏p∈S,outsideRow n p)+7 [MOD 8] := by
  dsimp only
  apply (multiply_seed_residues _ _ _ ?_).2
  intro p m
  obtain ⟨_,b,r⟩ := even_seed_row_half h a2 (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2
  constructor
  · exact Nat.odd_iff.mpr (by omega)
  · change p^n.factorization p%8 = (2*outsideRow n p+7)%8
    omega

/-- When the total outside input is 3 modulo 4 at an even binary
exponent of at least four, a prime 5 modulo 8 must occur both in the
seed and to odd multiplicity in the quotient beyond the seed. -/
theorem outside_input_three_forces_shared_prime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a2 : 2∣n.factorization 2) (large : 3≤n.factorization 2)
    (three : (∏p∈(n.primeFactors.erase 2).filter (fun p => p∣2^n.factorization 2+1),outsideRow n p)%4=3) :
    ∃p∈(2^n.factorization 2+1:ℕ).primeFactors, p%8=5 ∧ Odd ((seedQuotient n).factorization p) := by
  classical
  let a := n.factorization 2
  let z := 2^a+1
  let u := seedQuotient n
  let S := (n.primeFactors.erase 2).filter (fun p => p∣z)
  obtain ⟨form,up,_,_⟩ := quotient_data h (positive_binary_component h)
  have zd : z∣n := form ▸ dvd_mul_of_dvd_left (dvd_mul_left z (2^a)) u
  have eight : 8∣2^a := Nat.pow_dvd_pow 2 large
  have z8 : z ≡ 1 [MOD 8] := by change (2^a+1)%8=1%8; omega
  have support : S=z.primeFactors := by
    ext p
    constructor
    · intro m
      obtain ⟨om,dv⟩ := Finset.mem_filter.mp m
      exact Nat.mem_primeFactors.mpr ⟨(odd_prime_component_data h om).1,dv,Nat.succ_ne_zero _⟩
    · intro m
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
      have p2 : p≠2 := by intro eq; change p∣2^a+1 at dv; subst p; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,dv.trans zd,h.2.ne'⟩⟩,dv⟩
  have eq : (∏p∈S,p^n.factorization p)=z*(∏p∈S,p^u.factorization p) := calc
    _ = ∏p∈S,(p^z.factorization p*p^u.factorization p) := by
      apply Finset.prod_congr rfl
      intro p m
      obtain ⟨pr,p2,_⟩ := odd_prime_component_data h (Finset.mem_filter.mp m).1
      have no : ¬p∣2^a := fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
      have fact := congrArg (fun v : ℕ => v.factorization p) form
      change n.factorization p=(2^a*z*u).factorization p at fact
      rw [Nat.factorization_mul (by dsimp [z]; positivity) up.ne',Finsupp.add_apply,
        Nat.factorization_mul (pow_ne_zero _ (by decide)) (Nat.succ_ne_zero _),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd no,zero_add] at fact
      rw [fact,pow_add]
    _ = _ := by rw [Finset.prod_mul_distrib,support,←Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero (2^a))]
  by_contra! none
  have surplus : (∏p∈S,p^u.factorization p) ≡ 1 [MOD 8] := by
    apply modeq_one_prod
    intro p m
    obtain ⟨pm,sd⟩ := Finset.mem_filter.mp m
    obtain ⟨p4,_,_⟩ := even_seed_row_half h a2 pm sd
    by_cases five : p%8=5
    · have en := Nat.not_odd_iff_even.mp (none p (support ▸ m) five)
      obtain ⟨k,hk⟩ := en
      have cyc : p^2 ≡ 1 [MOD 8] := ((show p ≡ 5 [MOD 8] from five).pow 2).trans (by decide)
      change p^u.factorization p ≡ 1 [MOD 8]
      change u.factorization p=k+k at hk
      rw [hk,←two_mul,pow_mul]
      simpa using cyc.pow k
    · have one : p ≡ 1 [MOD 8] := by change p%8=1%8; omega
      simpa using one.pow (u.factorization p)
  have g := even_seed_product_determines_outside_input h a2
  change (∏p∈S,p^n.factorization p) ≡ 2*(∏p∈S,outsideRow n p)+7 [MOD 8] at g
  rw [eq] at g
  have total := (z8.mul surplus).symm.trans g
  change (1*1)%8=(2*(∏p∈S,outsideRow n p)+7)%8 at total
  change (∏p∈S,outsideRow n p)%4=3 at three
  omega

/-- The input product of PR 65732 and the cross-branch transfer theorem
satisfies the same congruence as each of its individual seed rows. -/
theorem outside_input_product_congruence {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a4 : 4∣n.factorization 2) :
    (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => p∣2^n.factorization 2+1),
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬q∣2^n.factorization 2+1),
        q^(1+p^n.factorization p).factorization q) ≡ 1 [MOD 2^((n.factorization 2).factorization 2+1)] := by
  apply modeq_one_prod
  intro p m
  exact outside_input_row_congruence h a4 (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2

/-- A seed row supported on just one outside prime to an odd power forces
that prime itself to be 1 modulo twice the binary part of a. -/
theorem odd_prime_power_outside_row {n p q j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a4 : 4∣n.factorization 2) (pm : p∈n.primeFactors.erase 2) (seed : p∣2^n.factorization 2+1)
    (qOdd : Odd q) (jOdd : Odd j) (only : outsideRow n p=q^j) :
    q ≡ 1 [MOD 2^((n.factorization 2).factorization 2+1)] := by
  let t := (n.factorization 2).factorization 2
  let M := 2^(t+1)
  have row : q^j ≡ 1 [MOD M] := only ▸ outside_input_row_congruence h a4 pm seed
  have tq := (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨v,eq⟩ := qOdd; omega : ¬2∣q)).symm
  have tj := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨v,eq⟩ := jOdd; omega : ¬2∣j)
  have euler := Nat.ModEq.pow_totient (tq.pow_right (t+1))
  have tot : M.totient=2^t := by simp [M,Nat.totient_prime_pow_succ Nat.prime_two]
  have reduce (u : ℕ) (eq : q^u ≡ 1 [MOD M]) : orderOf (q : ZMod M)∣u := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ M).mpr eq
  have d := Nat.dvd_gcd (reduce M.totient euler) (reduce j row)
  rw [tot,(tj.pow_left t).gcd_eq_one] at d
  have cast := pow_orderOf_eq_one (q : ZMod M)
  rw [Nat.dvd_one.mp d,pow_one] at cast
  exact (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa using cast)

private theorem residue_three_partner {y q : ℕ} (yr : y ≡ 1 [MOD 4]) (qm : q∈y.primeFactors)
    (q3 : q%4=3) (qo : Odd (y.factorization q)) :
    ∃ s∈y.primeFactors,s≠q ∧ s%4=3 ∧ Odd (y.factorization s) := by
  classical
  by_contra! others
  have yn := (Nat.mem_primeFactors.mp qm).2.2
  have oddY : ¬2∣y := by change y%4=1%4 at yr; omega
  let g := fun s : ℕ => s^y.factorization s
  have red (s : ℕ) (s3 : s%4=3) : (s:ZMod 4)=-1 := by
    have eq : s ≡ 3 [MOD 4] := s3
    exact ((ZMod.natCast_eq_natCast_iff s 3 4).mpr eq).trans (by decide)
  have other : (∏s∈y.primeFactors.erase q,g s) ≡ 1 [MOD 4] := by
    apply modeq_one_prod
    intro s sm
    obtain ⟨ne,pf⟩ := Finset.mem_erase.mp sm
    have so : ¬2∣s := fun d => oddY (d.trans (Nat.dvd_of_mem_primeFactors pf))
    by_cases t : s%4=3
    · have ev := Nat.not_odd_iff_even.mp (others s pf ne t)
      apply (ZMod.natCast_eq_natCast_iff (g s) 1 4).mp
      dsimp [g]
      rw [Nat.cast_pow,red s t,ev.neg_one_pow,Nat.cast_one]
    · have one : s ≡ 1 [MOD 4] := by change s%4=1%4; omega
      simpa [g] using one.pow (y.factorization s)
  have all := (Nat.prod_primeFactors_pow_factorization yn).symm
  rw [←Finset.mul_prod_erase _ _ qm] at all
  change g q*(∏s∈y.primeFactors.erase q,g s)=y at all
  have comb := (Nat.ModEq.refl (g q)).mul other
  rw [all,mul_one] at comb
  have eq := (ZMod.natCast_eq_natCast_iff (g q) 1 4).mpr (comb.symm.trans yr)
  dsimp [g] at eq
  rw [Nat.cast_pow,red q q3,qo.neg_one_pow,Nat.cast_one] at eq
  exact (by decide : (-1:ZMod 4)≠1) eq

/-- In each individual input row a prime 3 mod 4 with odd multiplicity
must have a different prime 3 mod 4 with odd multiplicity in that row. -/
theorem outside_row_has_partner {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a4 : 4∣n.factorization 2) (pm : p∈n.primeFactors.erase 2) (seed : p∣2^n.factorization 2+1)
    (qm : q∈(outsideRow n p).primeFactors) (q3 : q%4=3) (odd : Odd ((outsideRow n p).factorization q)) :
    ∃s∈(outsideRow n p).primeFactors,s≠q ∧ s%4=3 ∧ Odd ((outsideRow n p).factorization s) := by
  have pos := positive_binary_component h
  have t := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp (show 2^2∣n.factorization 2 from a4)
  have m4 : 4∣2^((n.factorization 2).factorization 2+1) := Nat.pow_dvd_pow 2 (by omega : 2≤(n.factorization 2).factorization 2+1)
  have row := outside_input_row_congruence h a4 pm seed
  exact residue_three_partner (row.of_dvd m4) qm q3 odd

private lemma outside_row_factors {n p q : ℕ} (qm : q∈outsideBasesBySeed n) :
    (outsideRow n p).factorization q=(1+p^n.factorization p).factorization q := by
  let U := outsideBasesBySeed n
  let x := 1+p^n.factorization p
  have pr (r : ℕ) (m : r∈U) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  change (∏r∈U,r^x.factorization r).factorization q=x.factorization q
  rw [Nat.factorization_prod (fun r m => pow_ne_zero _ (pr r m).ne_zero),Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem q qm (fun r rm ne => Nat.factorization_eq_zero_of_not_dvd (by
    intro dv
    exact ne ((Nat.prime_dvd_prime_iff_eq (pr q qm) (pr r rm)).mp ((pr q qm).dvd_of_dvd_pow dv)).symm))]
  exact Nat.factorization_pow_self (pr q qm)

private lemma prime_of_outside_row {n p s : ℕ} (sm : s∈(outsideRow n p).primeFactors) : s∈outsideBasesBySeed n := by
  have pr := Nat.prime_of_mem_primeFactors sm
  have dv := Nat.dvd_of_mem_primeFactors sm
  obtain ⟨r,rm,rd⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp rm).1).2
  exact ((Nat.prime_dvd_prime_iff_eq pr rp).mp (pr.dvd_of_dvd_pow rd)) ▸ rm

/-- For an outside prime 3 modulo 4 of odd exponent, either another outside
component of size at least 2q-1 supplies q, or a single seed component
supplies two distinct outside primes 3 modulo 4 to odd multiplicity. -/
theorem outside_supplier_or_paired_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a4 : 4∣n.factorization 2) (qm : q∈outsideBasesBySeed n) (q3 : q%4=3) (qo : Odd (n.factorization q)) :
    ∃p∈n.primeFactors.erase 2,p≠q ∧ Odd ((1+p^n.factorization p).factorization q) ∧
      ((p∈outsideBasesBySeed n ∧ 2*q≤1+p^n.factorization p) ∨
       (p∣2^n.factorization 2+1 ∧ ∃s∈outsideBasesBySeed n,s≠q ∧ s%4=3 ∧
         Odd ((1+p^n.factorization p).factorization s))) := by
  classical
  let x := fun p : ℕ => 1+p^n.factorization p
  obtain ⟨om,off⟩ := Finset.mem_filter.mp qm
  obtain ⟨q2,qf⟩ := Finset.mem_erase.mp om
  have qp := Nat.prime_of_mem_primeFactors qf
  have eq : (∑p∈n.primeFactors,(x p).factorization q)=n.factorization q := by
    rw [←Nat.factorization_prod_apply (fun p _ => by dsimp [x]; omega : ∀p∈n.primeFactors,x p≠0)]
    rw [show (∏p∈n.primeFactors,x p)=2*n from OMA.R_Erdos1052_erdos_1052_R4.balance_eq h,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization]
    simp [Ne.symm q2]
  have supplier : ∃p∈n.primeFactors, Odd ((x p).factorization q) := by
    by_contra! none
    exact (Nat.not_even_iff_odd.mpr qo) (eq ▸ Finset.even_sum _ (fun p m => Nat.not_odd_iff_even.mp (none p m)))
  obtain ⟨p,pf,odd⟩ := supplier
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := odd.pos
  have dv := Nat.dvd_of_factorization_pos pos.ne'
  have p2 : p≠2 := by rintro rfl; exact off (by simpa [x,add_comm] using dv)
  have ne : p≠q := by
    intro same
    subst p
    have e := qp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qf)
    have dd := dvd_pow_self q e.ne'
    change q∣1+q^n.factorization q at dv
    exact qp.not_dvd_one ((Nat.dvd_add_left dd).mp dv)
  refine ⟨p,Finset.mem_erase.mpr ⟨p2,pf⟩,ne,odd,?_⟩
  by_cases seed : p∣2^n.factorization 2+1
  · have vr := outside_row_factors (p:=p) qm
    have ro : Odd ((outsideRow n p).factorization q) := vr ▸ odd
    have mem : q∈(outsideRow n p).primeFactors := by
      exact Finsupp.mem_support_iff.mpr ro.pos.ne'
    obtain ⟨s,sm,diff,s3,so⟩ := outside_row_has_partner h a4 (Finset.mem_erase.mpr ⟨p2,pf⟩) seed mem q3 ro
    have out := prime_of_outside_row sm
    exact Or.inr ⟨seed,s,out,diff,s3,(outside_row_factors (p:=p) out) ▸ so⟩
  · refine Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,pf⟩,seed⟩,?_⟩
    have po := (pp.odd_of_ne_two p2).pow (n:=n.factorization p)
    have even : 2∣x p := by obtain ⟨v,ev⟩ := po; dsimp [x]; omega
    have co : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := qp.odd_of_ne_two q2; obtain ⟨v,ev⟩ := this; omega)
    exact Nat.le_of_dvd (by dsimp [x]; omega : 0<x p) (co.mul_dvd_of_dvd_of_dvd even dv)

private lemma outside_nonempty_at_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (a4 : 4∣n.factorization 2) :
    (outsideBasesBySeed n).Nonempty := by
  let a := n.factorization 2
  let S := (2^a+1:ℕ).primeFactors
  have ha := positive_binary_component h
  have t := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp (show 2^2∣n.factorization 2 from a4)
  change 2≤a.factorization 2 at t
  by_contra! nil
  have weight : nonseedWeight n=0 := by change (∑p∈outsideBasesBySeed n,_) = 0; rw [nil,Finset.sum_empty]
  have cmp := (nonseed_weight_comparison h).2
  rw [weight,add_zero] at cmp
  change a+1≤2*S.card at cmp
  have prod := Finset.prod_primes_dvd (2^a+1) (s:=S) (fun p m => (Nat.prime_of_mem_primeFactors m).prime)
    (fun p m => Nat.dvd_of_mem_primeFactors m)
  have pw : 2^(3*S.card)≤2^(a+1) := calc
    _ = ∏_p∈S,8 := by rw [pow_mul,Finset.prod_const]; norm_num
    _ ≤ ∏p∈S,p := Finset.prod_le_prod' fun p m => by
      have pp := Nat.prime_of_mem_primeFactors m
      have dv := Nat.dvd_of_mem_primeFactors m
      have p2 : p≠2 := by
        intro eq
        have even : 2∣2^a := dvd_pow_self _ ha.ne'
        change p∣2^a+1 at dv; subst p; omega
      have big := seed_prime_spacing ha a4 pp p2 dv
      have eight := (Nat.pow_dvd_pow 2 (by omega : 3≤a.factorization 2+2)).trans big
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) eight
      norm_num at le; omega
    _ ≤ 2^a+1 := Nat.le_of_dvd (Nat.succ_pos _) prod
    _ ≤ 2^(a+1) := by have := Nat.one_le_two_pow (n:=a); rw [pow_succ]; omega
  have count := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw
  omega

/-- If every outside prime is simple and 3 modulo 4, the largest of them
and a second outside prime must be supplied by the same seed component.
Both occur there exactly once. -/
theorem forced_pair_from_one_seed {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (a4 : 4∣n.factorization 2)
    (simple : ∀q∈outsideBasesBySeed n,n.factorization q=1 ∧ q%4=3) :
    ∃p∈n.primeFactors.erase 2,p∣2^n.factorization 2+1 ∧
      ∃q∈outsideBasesBySeed n, (∀u∈outsideBasesBySeed n,u≤q) ∧
        ∃s∈outsideBasesBySeed n,s<q ∧
          (1+p^n.factorization p).factorization q=1 ∧ (1+p^n.factorization p).factorization s=1 := by
  classical
  let U := outsideBasesBySeed n
  have ne := outside_nonempty_at_four h a4
  let q := U.max' ne
  have qm : q∈U := Finset.max'_mem U ne
  have largest (u) (m : u∈U) : u≤q := Finset.le_max' U u m
  obtain ⟨qe,q3⟩ := simple q qm
  have qp := (odd_prime_component_data h (Finset.mem_filter.mp qm).1).1
  obtain ⟨p,pm,_,odd,off|⟨sd,s,sm,diff,_,so⟩⟩ := outside_supplier_or_paired_seed h a4 qm q3 (by rw [qe]; decide)
  · have pe := (simple p off.1).1
    have big := off.2
    rw [pe,pow_one] at big
    have le := largest p off.1
    have := qp.two_le
    omega
  · have once (u : ℕ) (m : u∈U) (od : Odd ((1+p^n.factorization p).factorization u)) :
        (1+p^n.factorization p).factorization u=1 := by
      have dv : 1+p^n.factorization p∣2*n := (OMA.R_Erdos1052_erdos_1052_R4.balance_eq h) ▸
        Finset.dvd_prod_of_mem (fun b => 1+b^n.factorization b) (Finset.mem_erase.mp pm).2
      have le := (Nat.factorization_le_iff_dvd (by omega : 1+p^n.factorization p≠0) (Nat.mul_ne_zero (by decide) h.2.ne' : 2*n≠0)).mpr dv u
      have u2 := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).1
      rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization] at le
      simp [Ne.symm u2,(simple u m).1] at le
      have := od.pos
      omega
    exact ⟨p,pm,sd,q,qm,largest,s,sm,lt_of_le_of_ne (largest s sm) diff,once q qm odd,once s sm so⟩


/-- In the largest known example, the input from seed components to outside
primes exceeds even the full binary component 2^18. -/
theorem known_example_outside_input :
    let n : ℕ := 146361946186458562560000
    Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=18 ∧
      (∏p∈(n.primeFactors.erase 2).filter (fun p => p∣2^n.factorization 2+1),outsideRow n p)=457919 ∧
      2^n.factorization 2<457919 := by
  dsimp only
  refine ⟨perfect_of_balance (by decide) (by decide +kernel),?_⟩
  decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H2 := by
  rintro ⟨A,simple⟩ ⟨B,repeated⟩
  have fin := finite_unitary_perfect_iff_dyadic_bands.mpr (show ∃ k : ℕ, ∀ n : ℕ,
      Erdos1052.IsUnitaryPerfect n → (n.primeFactors.image Nat.log2).card≤k from by
    refine ⟨A+B,?_⟩
    intro n h
    have eq := Finset.filter_union_filter_not_eq (fun p => n.factorization p=1) n.primeFactors
    have ub := Finset.card_union_le ((n.primeFactors.filter (fun p => n.factorization p=1)).image Nat.log2)
      ((n.primeFactors.filter (fun p => ¬n.factorization p=1)).image Nat.log2)
    rw [← Finset.image_union,eq] at ub
    exact ub.trans (Nat.add_le_add (simple n h) (repeated n h)))
  obtain ⟨K,bound⟩ := (fin.image (padicValNat 2)).bddAbove
  exact ⟨K,fun n h => bound ⟨n,h,rfl⟩⟩

end
end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3
