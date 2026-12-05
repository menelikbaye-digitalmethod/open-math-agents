import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

-- Credit: @Denyven

/-!
# Higher-carry survival above a fixed power of T in Erdős 396

For any chosen error denominator V, all tested primes through C together cost at
most T/V starts when (2C)^K ≤ T, with K = 2 ceil(log₂(8V(k+1))) + 9.
This estimate holds uniformly for affine progressions n = Mt+s and eligible
primes coprime to M. The exact no-carry digit count retains a factor 1/p for
the prescribed units digits. The primorial bound controls the number of primes
in each dyadic block, and the proof checks more digits in the small-prime blocks.

For @Narden91's parent #68441 the two hypotheses are positive lower density
of the smooth tuples and a uniform relative carry-survival estimate above the
largest C whose fixed power fits. An index set of density at least 1/d can absorb
the error with V = 2cd. The registered sibling H1 already supplies the first
hypothesis (supply_of_registered).

Ford and Konyagin, Divisibility of the central binomial coefficient, Proposition 1,
treat the small-prime part of n in ordinary integer prefixes (arXiv:1909.03903).
See @artemmaksov's Lean proof #52639 for a related fixed 18-site valuation estimate.
Related cofactor digit counting appears in #68226 and notes 299215 and 299217
by @denversasha. PR #82559 for this parent rewrites divisibility as a residue.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2

open Finset
open scoped Classical

private theorem lower_residue {p L a b j : ℕ} (hj : j≤L) :
    (a+p^L*b)%p^j = a%p^j := by
  obtain ⟨u,hu⟩ := pow_dvd_pow p hj
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- The units place can hold any digit from zero through k. Each higher
place has exactly h+1 choices in the odd base 2h+1. -/
private theorem quiet_window_count {h k : ℕ} (low : k≤h) (D : ℕ) :
    ((range ((2*h+1)^(D+1))).filter (fun n => n%(2*h+1)≤k ∧
      ∀ j ∈ Icc 1 (D+1), 2*(n%(2*h+1)^j)<(2*h+1)^j)).card =
      (k+1)*(h+1)^D := by
  classical
  let Quiet (p L m : ℕ) : Prop := ∀ j ∈ Icc 1 L, 2*(m%p^j) < p^j
  let quietWindow (p k L : ℕ) : Finset ℕ :=
    (range (p^L)).filter (fun n => n%p≤k ∧ Quiet p L n)
  have quiet_step {h p L a b : ℕ} (base : p=2*h+1) (len : 1≤L)
      (ha : a<p^L) (hb : b<p) : Quiet p (L+1) (a+p^L*b) ↔ Quiet p L a ∧ b≤h := by
    have sz : a+p^L*b < p^(L+1) := by
      have step := Nat.mul_le_mul_left (p^L) (show b+1≤p by omega)
      rw [Nat.mul_add,mul_one] at step
      rw [pow_succ]
      omega
    have total : p^(L+1) = 2*(p^L*h) + p^L := by
      rw [pow_succ]
      conv_lhs => rhs; rw [base]
      ring
    constructor
    · intro q
      have last := q (L+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
      rw [Nat.mod_eq_of_lt sz,total] at last
      refine ⟨?_,?_⟩
      · intro j hj
        have sub := q j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩)
        rwa [lower_residue (mem_Icc.mp hj).2] at sub
      · by_contra! exceeds
        have high := Nat.mul_le_mul_left (p^L) (show h+1≤b by omega)
        rw [Nat.mul_add,mul_one] at high
        omega
    · rintro ⟨q,low⟩ j hj
      rcases (mem_Icc.mp hj).2.lt_or_eq with before | top
      · have jl : j≤L := by omega
        rw [lower_residue jl]
        exact q _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,jl⟩)
      · subst j
        have aHalf := q L (mem_Icc.mpr ⟨len,le_rfl⟩)
        rw [Nat.mod_eq_of_lt ha] at aHalf
        rw [Nat.mod_eq_of_lt sz,total]
        have high := Nat.mul_le_mul_left (p^L) low
        omega
  have mem_quietWindow {n p k L : ℕ} :
      n∈quietWindow p k L ↔ n < p^L ∧ n%p≤k ∧ Quiet p L n := by
    simp only [quietWindow,mem_filter,mem_range]

  have quiet_window_one {h k p : ℕ} (base : p=2*h+1) (low : k≤h) :
      quietWindow p k 1=range (k+1) := by
    ext n
    rw [mem_quietWindow,mem_range,pow_one]
    constructor
    · rintro ⟨np,small,_⟩
      rw [Nat.mod_eq_of_lt np] at small
      omega
    · intro nk
      have small : n<p := by omega
      refine ⟨small,by rw [Nat.mod_eq_of_lt small]; omega,?_⟩
      intro j hj
      have eq : j=1 := by obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
      rw [eq,pow_one,Nat.mod_eq_of_lt small]
      omega

  have quiet_window_step {h p k L : ℕ} (base : p=2*h+1) (len : 1≤L) :
      (quietWindow p k (L+1)).card=(quietWindow p k L).card*(h+1) := by
    let M := p^L
    have pp : 0<p := by omega
    have pos : 0<M := pow_pos pp L
    have residue (a b : ℕ) : (a+M*b)%p=a%p := by
      have d : p∣M := dvd_pow_self p (by omega : L≠0)
      obtain ⟨z,hz⟩ := d
      rw [hz,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have forward {a b : ℕ} (ha : a∈quietWindow p k L) (hb : b < h+1) :
        a+M*b∈quietWindow p k (L+1) := by
      obtain ⟨alow,small,q⟩ := mem_quietWindow.mp ha
      have digit : b<p := by omega
      have step := Nat.mul_le_mul_left M (show b+1≤p by omega)
      rw [Nat.mul_add,mul_one] at step
      apply mem_quietWindow.mpr
      refine ⟨?_,(residue a b) ▸ small,(quiet_step base len alow digit).2 ⟨q,by omega⟩⟩
      rw [pow_succ]
      change a+M*b < M*p
      change a<M at alow
      omega
    have back {n : ℕ} (hn : n∈quietWindow p k (L+1)) :
        n%M∈quietWindow p k L ∧ n/M < h+1 := by
      obtain ⟨bound,small,q⟩ := mem_quietWindow.mp hn
      rw [pow_succ] at bound
      have digit : n/M<p := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm] using bound)
      have rem := Nat.mod_lt n pos
      have eq : n%M+M*(n/M)=n := Nat.mod_add_div n M
      have parts := (quiet_step (a:=n%M) (b:=n/M) base len rem digit).1 (by rw [eq]; exact q)
      have tail := residue (n%M) (n/M)
      rw [eq] at tail
      exact ⟨mem_quietWindow.mpr ⟨rem,tail ▸ small,parts.1⟩,by omega⟩
    calc
      _ = ((quietWindow p k L) ×ˢ range (h+1)).card := by
        apply Finset.card_bij' (fun n _ => (n%M,n/M)) (fun ab _ => ab.1+M*ab.2)
        · intro n hn
          exact mem_product.mpr ⟨(back hn).1,mem_range.mpr (back hn).2⟩
        · intro ab hab
          exact forward (mem_product.mp hab).1 (mem_range.mp (mem_product.mp hab).2)
        · intro n _
          exact Nat.mod_add_div n M
        · rintro ⟨a,b⟩ hab
          have bound : a<M := (mem_quietWindow.mp (mem_product.mp hab).1).1
          apply Prod.ext
          · exact (Nat.add_mul_mod_self_left a M b).trans (Nat.mod_eq_of_lt bound)
          · simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt bound]
      _ = _ := by rw [card_product,card_range]

  have quiet_window_count {h k : ℕ} (low : k≤h) (D : ℕ) :
      (quietWindow (2*h+1) k (D+1)).card=(k+1)*(h+1)^D := by
    induction D with
    | zero => rw [quiet_window_one rfl low,card_range,pow_zero,mul_one]
    | succ D ih => rw [quiet_window_step rfl (by omega),ih,pow_succ,mul_assoc]
  rw [←quiet_window_count low D]
  apply congrArg Finset.card
  ext n
  simp only [quietWindow,Quiet,Finset.mem_filter]

theorem affine_residue_count {P M : ℕ} (pos : 0<P) (cop : P.Coprime M)
    (shift : ℕ) (R : Finset ℕ) (sub : R⊆range P) :
    ((range P).filter (fun t => (M*t+shift)%P∈R)).card = R.card := by
  let f := fun t : ℕ => (M*t+shift)%P
  have inj : Set.InjOn f ((range P) : Set ℕ) := by
    intro t ht u hu eq
    have same : M*t+shift ≡ M*u+shift [MOD P] := eq
    have bare := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' shift same)
    change t%P=u%P at bare
    simpa only [Nat.mod_eq_of_lt (mem_range.mp ht),Nat.mod_eq_of_lt (mem_range.mp hu)] using bare
  have covered : (range P).image f=range P := Finset.eq_of_subset_of_card_le (by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.mod_lt _ pos)) (by rw [Finset.card_image_of_injOn inj])
  let E := (range P).filter (fun t => f t∈R)
  have matchR : E.image f=R := by
    ext r
    constructor
    · intro hr
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp ht).2
    · intro hr
      have present : r∈(range P).image f := by rw [covered]; exact sub hr
      obtain ⟨t,ht,eq⟩ := mem_image.mp present
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,eq ▸ hr⟩,eq⟩
  have injE : Set.InjOn f (E : Set ℕ) := inj.mono (fun _ h => (mem_filter.mp h).1)
  change E.card=R.card
  rw [←Finset.card_image_of_injOn injE,matchR]

theorem prefix_period_bound {P : ℕ} (pos : 0<P) (T : ℕ) (good : ℕ → Prop) [DecidablePred good]
    (period : ∀ t, good t → good (t%P)) :
    ((range T).filter good).card ≤ (T/P+1)*((range P).filter good).card := by
  let E := (range T).filter good
  let B := (range (T/P+1)) ×ˢ ((range P).filter good)
  let f := fun t : ℕ => (t/P,t%P)
  have sub : E.image f ⊆ B := by
    intro pair hit
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
    obtain ⟨lt,h⟩ := mem_filter.mp ht
    have bound : t/P ≤ T/P := Nat.div_le_div_right (mem_range.mp lt).le
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),period t h⟩⟩
  have inj : Set.InjOn f (E : Set ℕ) := by
    intro a _ b _ eq
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    change a/P=b/P at left
    change a%P=b%P at right
    calc
      a = a%P+P*(a/P) := (Nat.mod_add_div a P).symm
      _ = b%P+P*(b/P) := by rw [left,right]
      _ = b := Nat.mod_add_div b P
  have card := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injOn inj,B,Finset.card_product,Finset.card_range] using card

/-- Each pair of higher digits shrinks the no-carry fraction by at least one half. -/
theorem geometric_digit_decay {h : ℕ} (positive : 1≤h) (L : ℕ) :
    (2^L)*(h+1)^(2*L) ≤ (2*h+1)^(2*L) := by
  have sq : 1 ≤ h*h := by simpa using Nat.mul_le_mul positive positive
  have base : 2*(h+1)^2 ≤ (2*h+1)^2 := by nlinarith only [sq]
  simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left base L

/-- The actual single-prime loss retains the reciprocal factor from the units place. -/
theorem fixed_higher_weighted {h k M : ℕ} (positive : 1≤h) (low : k≤h)
    (cop : (2*h+1).Coprime M) (shift A L : ℕ) (depth : 2*A*(k+1) ≤ 2^L) :
    let p := 2*h+1
    ∀ T≥p^(2*L+1), ∀ X : Finset ℕ, X⊆range T →
      (∀ t∈X, (M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j) →
      (A*p)*X.card≤T := by
  classical
  let Quiet (p L m : ℕ) : Prop := ∀ j ∈ Icc 1 L, 2*(m%p^j) < p^j
  let quietWindow (p k L : ℕ) : Finset ℕ :=
    (range (p^L)).filter (fun n => n%p≤k ∧ Quiet p L n)
  have higher_failure_window {p k D n : ℕ} (small : 2*k<p) :
      n%p^(D+1)∈quietWindow p k (D+1) ↔
        n%p≤k ∧ ∀ j∈Icc 2 (D+1), 2*(n%p^j)<p^j := by
    have pp : 0<p := by omega
    have first : (n%p^(D+1))%p=n%p := Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega))
    simp only [quietWindow,mem_filter,mem_range,Nat.mod_lt n (pow_pos pp (D+1)),true_and,first]
    constructor
    · rintro ⟨hit,quiet⟩
      refine ⟨hit,?_⟩
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      have atJ := quiet j (mem_Icc.mpr ⟨by omega,hi⟩)
      rwa [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)] at atJ
    · rintro ⟨hit,blocks⟩
      refine ⟨hit,?_⟩
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)]
      by_cases unit : j=1
      · rw [unit,pow_one]
        omega
      · exact blocks j (mem_Icc.mpr ⟨by omega,hi⟩)
  intro p
  let P := p^(2*L+1)
  let R := quietWindow p k (2*L+1)
  let f := fun t : ℕ => (M*t+shift)%P
  have pp : 0<p := by dsimp [p]; omega
  have p3 : 2≤p := by dsimp [p]; omega
  have bound : 2*k<p := by dsimp [p]; omega
  have pP : 0<P := pow_pos pp _
  have sub : R⊆range P := Finset.filter_subset _ _
  have words := affine_residue_count pP (cop.pow_left (2*L+1)) shift R sub
  have number : R.card = (k+1)*(h+1)^(2*L) := by
    rw [←quiet_window_count low (2*L)]
    apply congrArg Finset.card
    ext n
    simp only [R,p,quietWindow,Quiet,Finset.mem_filter]
  have cap : 2*(A*p)*R.card ≤ P := by
    rw [number]
    calc
      _ = p*((2*A*(k+1))*(h+1)^(2*L)) := by ring
      _ ≤ p*((2^L)*(h+1)^(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ depth)
      _ ≤ p*p^(2*L) := Nat.mul_le_mul_left p (geometric_digit_decay positive L)
      _ = P := by change p*p^(2*L)=p^(2*L+1); rw [pow_succ,mul_comm]
  intro T large X subs failures
  let E := (range T).filter (fun t => f t∈R)
  have incl : X⊆E := by
    intro t ht
    obtain ⟨offset,all⟩ := failures t ht
    exact mem_filter.mpr ⟨subs ht,(higher_failure_window bound).2 ⟨offset,fun j hj => all j (mem_Icc.mp hj).1⟩⟩
  have periodic (t : ℕ) (ht : f t∈R) : f (t%P)∈R := by
    have eq : f (t%P)=f t := ((Nat.mod_modEq t P).mul_left M).add_right shift
    rwa [eq]
  have blocks := prefix_period_bound pP T (fun t => f t∈R) periodic
  change E.card≤(T/P+1)*((range P).filter (fun t => (M*t+shift)%P∈R)).card at blocks
  rw [words] at blocks
  have one : 1≤T/P := (Nat.le_div_iff_mul_le pP).mpr (by simpa using large)
  calc
    (A*p)*X.card ≤ (A*p)*((T/P+1)*R.card) := Nat.mul_le_mul_left (A*p) ((Finset.card_le_card incl).trans blocks)
    _ ≤ (A*p)*((2*(T/P))*R.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (T/P)*(2*(A*p)*R.card) := by ring
    _ ≤ (T/P)*P := Nat.mul_le_mul_left _ cap
    _ ≤ T := Nat.div_mul_le_self _ _

/-- Count primes in a dyadic block by weighting every prime in its primorial. -/
theorem dyadic_prime_card {Q : Finset ℕ} {j : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1)) : j*Q.card ≤ 4*2^j := by
  let top := 2^(j+1)
  have sub : Q ⊆ (range (top+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,_,less⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt less),pr⟩
  have prod : (∏p∈Q,p) ≤ primorial top := Finset.prod_le_prod_of_subset_of_one_le' sub
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have bound : (2^j)^Q.card ≤ ∏p∈Q,p := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (data p hp).2.1)
  have exp : 2^(j*Q.card) ≤ 2^(4*2^j) := calc
    _ = (2^j)^Q.card := pow_mul .. 
    _ ≤ 4^top := (bound.trans prod).trans (primorial_le_four_pow top)
    _ = (2^2)^top := rfl
    _ = 2^(4*2^j) := by rw [←pow_mul]; dsimp [top]; rw [pow_succ]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp

/-- The count of the chosen primes and the individual losses combine without summing rational numbers. -/
theorem dyadic_weighted_loss {Q : Finset ℕ} {F : ℕ → ℕ} {A j T : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1))
    (localBound : ∀ p∈Q,(A*p)*F p≤T) : (A*j)*(∑p∈Q,F p) ≤ 4*T := by
  have point (p : ℕ) (hp : p∈Q) : (A*2^j)*F p≤T :=
    (Nat.mul_le_mul_right (F p) (Nat.mul_le_mul_left A (data p hp).2.1)).trans (localBound p hp)
  have mass : (A*2^j)*(∑p∈Q,F p)≤Q.card*T := calc
    _ = ∑p∈Q,(A*2^j)*F p := Finset.mul_sum ..
    _ ≤ ∑_p∈Q,T := Finset.sum_le_sum point
    _ = _ := by simp
  have size := dyadic_prime_card data
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<2) j)
  calc
    (2^j)*((A*j)*(∑p∈Q,F p)) = j*((A*2^j)*(∑p∈Q,F p)) := by ring
    _ ≤ j*(Q.card*T) := Nat.mul_le_mul_left j mass
    _ = (j*Q.card)*T := by ring
    _ ≤ (4*2^j)*T := Nat.mul_le_mul_right T size
    _ = (2^j)*(4*T) := by ring

/-- Cost of an adaptively deeper check for small primes inside a fixed power-size cutoff. -/
theorem dyadic_depth_budget {j J H : ℕ} (pj : 0<j) (lt : j<J) :
    (j+1)*(2*(H+(J/j+1))+1) ≤ (2*H+9)*J := by
  let s := J/j+1
  have qmul := Nat.div_mul_le_self J j
  have jbound : j*s ≤ 2*J := by
    dsimp [s]
    rw [Nat.mul_add,mul_one,Nat.mul_comm j (J/j)]
    omega
  have pair : (j+1)*s ≤ 4*J := calc
    _ ≤ (2*j)*s := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(j*s) := by ring
    _ ≤ 2*(2*J) := Nat.mul_le_mul_left 2 jbound
    _ = _ := by ring
  calc
    _ = (j+1)*(2*H+1) + 2*((j+1)*s) := by dsimp [s]; ring
    _ ≤ J*(2*H+1) + 2*(4*J) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 2 pair)
    _ = _ := by ring

theorem dyadic_polynomial_prime_band {k M shift V J T : ℕ} {Q X : Finset ℕ}
    (posJ : 0<J) (length : 2^((2*Nat.clog 2 (8*V*(k+1))+9)*J)≤T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p<2^J)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,(M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j) :
    V*X.card≤T := by
  classical
  let H := Nat.clog 2 (8*V*(k+1))
  let E := fun p => (range T).filter (fun t => (M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j)
  let block := fun j : ℕ => Q.filter (fun p => 2^j≤p ∧ p<2^(j+1))
  let family := fun j : ℕ => (block j).biUnion E
  have info {j p : ℕ} (hp : p∈block j) : p.Prime ∧ 2^j≤p ∧ p<2^(j+1) := by
    obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
    exact ⟨(data p mem).1,lo,hi⟩
  have cover : X⊆(range J).biUnion family := by
    intro t ht
    obtain ⟨p,hp,fail⟩ := bad t ht
    obtain ⟨pr,_,_,upper⟩ := data p hp
    let j := Nat.log 2 p
    have jless : j<J := Nat.log_lt_of_lt_pow pr.ne_zero upper
    have small : 2^j≤p := Nat.pow_log_le_self 2 pr.ne_zero
    have large : p<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) p
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jless,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,small,large⟩,mem_filter.mpr ⟨sub ht,fail⟩⟩⟩
  have perBlock (j : ℕ) (hj : j∈range J) : (V*J)*(family j).card≤T := by
    by_cases zero : j=0
    · subst j
      have empty : block 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨pr,_,hi⟩ := info hp
        have less : p<2 := by simpa using hi
        exact (Nat.not_lt_of_ge pr.two_le) less
      simp [family,empty]
    have pj : 0<j := Nat.pos_of_ne_zero zero
    have lt : j<J := mem_range.mp hj
    let s := J/j+1
    let A := 4*V*s
    let L := H+s
    have depth : 2*A*(k+1) ≤ 2^L := calc
      _ = (8*V*(k+1))*s := by dsimp [A]; ring
      _ ≤ (2^H)*(2^s) := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _) s.lt_two_pow_self.le
      _ = 2^L := (pow_add 2 H s).symm
    have localBound (p : ℕ) (hp : p∈block j) : (A*p)*(E p).card≤T := by
      obtain ⟨inQ,_,hi⟩ := mem_filter.mp hp
      obtain ⟨pr,above,avoid,_⟩ := data p inQ
      have fits : p^(2*L+1)≤T := calc
        _ ≤ (2^(j+1))^(2*L+1) := Nat.pow_le_pow_left hi.le _
        _ = 2^((j+1)*(2*L+1)) := (pow_mul ..).symm
        _ ≤ 2^((2*H+9)*J) := Nat.pow_le_pow_right (by decide) (dyadic_depth_budget (H:=H) pj lt)
        _ ≤ T := length
      obtain ⟨h,form⟩ := pr.odd_of_ne_two (by omega)
      have eq : p=2*h+1 := by omega
      clear form
      subst p
      apply fixed_higher_weighted (by omega : 1≤h) (by omega : k≤h)
        (pr.coprime_iff_not_dvd.mpr avoid) shift A L depth T fits (E _) (Finset.filter_subset _ _)
      intro t ht
      exact (Finset.mem_filter.mp ht).2
    have weighted := dyadic_weighted_loss (Q:=block j) (F:=fun p => (E p).card)
      (fun _ hp => info hp) localBound
    have covered : J ≤ s*j := by
      have rem := Nat.mod_lt J pj
      have eq := Nat.mod_add_div J j
      dsimp [s]
      rw [Nat.add_mul,one_mul,Nat.mul_comm (J/j) j]
      omega
    have enough : 4*(V*J)≤A*j := calc
      _ = (4*V)*J := by ring
      _ ≤ (4*V)*(s*j) := Nat.mul_le_mul_left (4*V) covered
      _ = A*j := by dsimp [A]; ring
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      4*((V*J)*(family j).card) = (4*(V*J))*(family j).card := by ring
      _ ≤ (A*j)*(∑p∈block j,(E p).card) := Nat.mul_le_mul enough Finset.card_biUnion_le
      _ ≤ 4*T := weighted
  have total : J*(V*X.card) ≤ J*T := calc
    _ = (V*J)*X.card := by ring
    _ ≤ (V*J)*(∑j∈range J,(family j).card) := Nat.mul_le_mul_left _
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑j∈range J,(V*J)*(family j).card := Finset.mul_sum ..
    _ ≤ ∑_j∈range J,T := Finset.sum_le_sum perBlock
    _ = J*T := by simp
  exact Nat.le_of_mul_le_mul_left total posJ

/-- For fixed tuple length k and tolerated loss 1/V, an actual polynomial prefix
length in C restores every eligible prime at most C. -/
theorem polynomial_prime_band {k M shift V C T : ℕ} {Q X : Finset ℕ}
    (pos : 0<C) (length : (2*C)^(2*Nat.clog 2 (8*V*(k+1))+9)≤T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p≤C)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,(M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j) :
    V*X.card≤T := by
  let J := Nat.log 2 C+1
  have above : C<2^J := Nat.lt_pow_succ_log_self (by decide) C
  have fits : 2^((2*Nat.clog 2 (8*V*(k+1))+9)*J)≤T := calc
    _ = (2^J)^(2*Nat.clog 2 (8*V*(k+1))+9) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (2*C)^(2*Nat.clog 2 (8*V*(k+1))+9) := by
      apply Nat.pow_le_pow_left
      dsimp [J]
      rw [pow_succ,Nat.mul_comm 2 C]
      exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 pos.ne')
    _ ≤ T := length
  apply dyadic_polynomial_prime_band (J:=J) (by dsimp [J]; omega) fits _ sub bad
  intro p hp
  obtain ⟨pr,large,cop,pc⟩ := data p hp
  exact ⟨pr,large,cop,lt_of_le_of_lt pc above⟩

/-- Restoring all primes from B through a moving cutoff C loses at most T/V indices on a polynomial-length prefix. -/
theorem restore_polynomial_prime_band {k B C M T V : ℕ} {X : Finset ℕ}
    (base : 2*k+2≤B) (pos : 0<C) (large : k+1<M)
    (factors : ∀ p : ℕ, p.Prime → p∣M → p≤B)
    (length : (2*C)^(2*Nat.clog 2 (8*V*(k+1))+9) ≤ T) (sub : X⊆range T) :
    let passes := fun (a t : ℕ) => let n := M*(t+1)-1
      ∀ p : ℕ, p.Prime → a < p → p^2 ≤ n → ∀ i≤k, p∣n-i →
        ∃ j : ℕ, 2≤j ∧ p^j ≤ 2*(n%p^j)
    (∀ t∈X, passes C t ∧ ¬passes B t) → V*X.card≤T := by
  classical
  intro passes difference
  let Q := (Ioc B C).filter Nat.Prime
  have data (p : ℕ) (hp : p∈Q) : p.Prime ∧ 2*k+2 < p ∧ ¬p∣M ∧ p≤C := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
    exact ⟨pr,by omega,fun bad => (Nat.not_le_of_gt lo) (factors p pr bad),hi⟩
  apply polynomial_prime_band (M:=M) (shift:=M-1) (Q:=Q) pos length data sub
  intro t ht
  obtain ⟨tail,fail⟩ := difference t ht
  dsimp only [passes] at fail tail
  push Not at fail
  obtain ⟨p,prime,above,inside,i,ik,div,quiet⟩ := fail
  have pc : p≤C := by
    by_contra! beyond
    obtain ⟨j,jlow,test⟩ := tail p prime beyond inside i ik div
    exact (Nat.not_lt_of_ge test) (quiet j jlow)
  have eq : M*(t+1)-1=M*t+(M-1) := by rw [Nat.mul_succ]; omega
  have ilt : i<p := by omega
  have ile : i≤M*(t+1)-1 := by
    have m := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have same : i ≡ M*(t+1)-1 [MOD p] := (Nat.modEq_iff_dvd' ile).mpr div
  change i%p=(M*(t+1)-1)%p at same
  rw [Nat.mod_eq_of_lt ilt,eq] at same
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,pc⟩,prime⟩,?_⟩
  refine ⟨by omega,?_⟩
  intro j hj
  simpa only [eq] using quiet j hj

/-- An additive loss of zero density costs at most a factor two in a relative estimate on a positive-density family. -/
theorem absorb_relative_error {T A U V E c d : ℕ} (pd : 0<d)
    (density : T≤d*A) (tail : A≤c*U) (loss : U≤V+E) (small : (2*c*d)*E≤T) :
    A≤(2*c)*V := by
  have tiny : 2*(c*E)≤A := by
    apply Nat.le_of_mul_le_mul_left _ pd
    calc
      d*(2*(c*E)) = (2*c*d)*E := by ring
      _ ≤ d*A := small.trans density
  have total := tail.trans (Nat.mul_le_mul_left c loss)
  rw [Nat.mul_add] at total
  rw [Nat.mul_assoc]
  omega

/-- For positive-density smooth starts, restoring all primes through a fixed
power of T costs at most a factor of two in the relative estimate. -/
private theorem compare_power_tail {k B C M T c d : ℕ} (base : 2*k+2 ≤ B) (pos : 0 < C)
    (large : k+1 < M) (factors : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (period : (2*C)^(2*Nat.clog 2 (8*(2*c*d)*(k+1))+9) ≤ T) (pd : 0 < d) :
    let n := fun t : ℕ => M*(t+1)-1
    let smooth := fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n t - i → p^2 ≤ 2*n t
    let passes := fun (a t : ℕ) => ∀ p : ℕ, p.Prime → a < p → p^2 ≤ n t →
      ∀ i≤k, p∣n t-i → ∃ j : ℕ, 2≤j ∧ p^j ≤ 2*(n t%p^j)
    let S := (range T).filter smooth
    let G := (range T).filter (fun t => smooth t ∧ passes C t)
    let F := (range T).filter (fun t => smooth t ∧ passes B t)
    T ≤ d*S.card → S.card ≤ c*G.card → S.card ≤ (2*c)*F.card := by
  classical
  intro n smooth passes S G F density tail
  let E := G \ F
  have sub : E ⊆ range T :=
    (Finset.sdiff_subset : E ⊆ G).trans (Finset.filter_subset _ _)
  have difference (t : ℕ) (ht : t ∈ E) : passes C t ∧ ¬passes B t := by
    obtain ⟨hg,hf⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htT,sm,high⟩ := Finset.mem_filter.mp (show t ∈ G from hg)
    exact ⟨high,fun full => hf (Finset.mem_filter.mpr ⟨htT,sm,full⟩)⟩
  have error := restore_polynomial_prime_band (V:=2*c*d) base pos large factors period sub difference
  have incl : G ⊆ F ∪ E := by
    intro t ht
    by_cases hf : t ∈ F
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hf⟩)
  exact absorb_relative_error pd density tail
    ((Finset.card_le_card incl).trans (Finset.card_union_le _ _))
    error

/-- Positive lower density for each smooth progression. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B₁ : ℕ, 2*k+2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k+1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ d T₁ : ℕ, 0 < d ∧ ∀ T : ℕ, T₁ ≤ T →
        T ≤ d * ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)).card

/-- Relative survival above a positive power of T for each fixed density denominator. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c B₂ : ℕ, 1 ≤ c ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∀ d : ℕ, 0 < d → ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        let C := Nat.findGreatest (fun x : ℕ => (2*x)^(2*Nat.clog 2 (8*(2*c*d)*(k+1))+9) ≤ T) T
        T ≤ d * ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → C < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

/-- The stronger numerator estimate already registered as sibling H1 of #68441
supplies the first child. Its existing work can be used without strengthening it. -/
theorem supply_of_registered
    (s : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1) : H1 := by
  intro k
  obtain ⟨B₁,base,h⟩ := s k 1 (by decide)
  refine ⟨B₁,base,?_⟩
  intro B hB M hM primes
  have pos : 0 < B := by omega
  obtain ⟨T₁,large⟩ := h B hB M hM primes
  refine ⟨B,T₁,pos,?_⟩
  intro T ht
  let S := (range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
  have stock : (k+1) * (T/B + Nat.sqrt (M*T) + 1) < S.card := by
    simpa only [one_mul,S] using large T ht
  have lt : T/B < S.card := calc
    T/B < T/B + Nat.sqrt (M*T) + 1 := by omega
    _ ≤ (k+1) * (T/B + Nat.sqrt (M*T) + 1) := Nat.le_mul_of_pos_left _ (by omega)
    _ < S.card := stock
  have strict := (Nat.div_lt_iff_lt_mul pos).mp lt
  change T ≤ B*S.card
  simpa only [Nat.mul_comm S.card B] using strict.le

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H2 := by
  intro supply survive k
  obtain ⟨B₁,h₁,lower⟩ := supply k
  obtain ⟨c,B₂,pc,h₂,upper⟩ := survive k
  refine ⟨2*c,max B₁ B₂,by omega,h₁.trans (le_max_left _ _),?_⟩
  intro B hB M hM primes
  have le₁ := (le_max_left B₁ B₂).trans hB
  have le₂ := (le_max_right B₁ B₂).trans hB
  obtain ⟨d,T₁,pd,dense⟩ := lower B le₁ M hM primes
  obtain ⟨T₂,tail⟩ := upper B le₂ M hM primes d pd
  let U := B+1
  let period := fun x : ℕ => (2*x)^(2*Nat.clog 2 (8*(2*c*d)*(k+1))+9)
  refine ⟨max (max T₁ T₂) (max U (period U)),?_⟩
  intro T ht
  let C := Nat.findGreatest (fun x => period x ≤ T) T
  have uT : U ≤ T := by omega
  have pT : period U ≤ T := by omega
  have reached : U ≤ C := Nat.le_findGreatest (P:=fun x => period x ≤ T) uT pT
  have fits : period C ≤ T := Nat.findGreatest_spec (P:=fun x => period x ≤ T) uT pT
  have posU : 1 ≤ U := by dsimp [U]; omega
  have density := dense T (by omega)
  exact compare_power_tail (k:=k) (C:=C) (h₁.trans le₁) (by omega) hM primes fits pd
    density (tail T (by omega) density)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R2
