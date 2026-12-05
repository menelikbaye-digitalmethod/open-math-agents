import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

/-!
# Boundedly many starts and two disjoint paths in the entire five-divisor branch

Use the prime-power components of the original unitary-perfect number.
Its simple odd components are exactly the odd prime factors different from
257. Count ordinary starts in their full graph, across both source sets.
The first hypothesis bounds these starts. At bounded start count the second
bounds the shorter of two disjoint ordinary paths. No bound on the 257 allocation
charge or on the longest path is assumed.

A global theorem in this file proves finiteness for supports of any prescribed
positive rational abundancy when all but a bounded number of their arbitrary
positive integer components lie on one ordinary prime path. Finite-state
reversibility first separates odd-numerator, even-denominator rationals from
single-path masses. Peeling the first prime lowers the dyadic valuation of a
rational target. This gives a one-sided gap for every rational, including after
multiplication by boundedly many arbitrary abundancy factors. The gap bounds
the number of components of every exact support. We then apply Subbarao and
Warren's fixed-cardinality theorem as formalized by @adammcarter. The supplier
tracing argument adapts the previously registered terminal_cover method.
The related normalized source splitting is due to @RGerhardt-Pressmind (#45660).
CurioSAI Lab, @parton69, Codex, gpt-6.2-astra.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R3
open Finset Filter Topology
open scoped Pointwise Classical

/-- Uniformly bound the number of ordinary starts amongst all simple odd primes. -/
def H1 : Prop := by
  classical
  exact ∃M : ℕ,∀n,Erdos1052.IsUnitaryPerfect n →
      (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n%16=8 → Even (n.factorization 257) → 5∣n →
    let X:=(n.primeFactors.erase 2).erase 257
    (X.filter (fun q => ∀p∈X,¬∃s : ℕ,0<s ∧ q+1=2^s*p)).card ≤ M

/-- Bound the shorter of two disjoint simple odd-prime paths at bounded start count. -/
def H2 : Prop := by
  classical
  exact ∀M : ℕ,∃D : ℕ,∀n,Erdos1052.IsUnitaryPerfect n →
      (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n%16=8 → Even (n.factorization 257) → 5∣n →
    let X:=(n.primeFactors.erase 2).erase 257
    (X.filter (fun q => ∀p∈X,¬∃s : ℕ,0<s ∧ q+1=2^s*p)).card ≤ M →
    ∀ (v w : ℕ→ℕ) (r u : ℕ),
      (∀i≤r,v i∈X) → (∀i<r,∃s : ℕ,0<s ∧ v (i+1)+1=2^s*v i) →
      (∀i≤u,w i∈X) → (∀i<u,∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) →
      Disjoint ((range (r+1)).image v) ((range (u+1)).image w) → min r u≤D

theorem odd_order {u s : ℕ} (hu : Odd u) :
    (2^s*u).factorization 2=s := by
  have d : ¬2∣u := by
    obtain ⟨v,hv⟩:=hu
    omega
  have u0 : u ≠ 0 := fun h => d (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) u0,Finsupp.add_apply,Nat.prime_two.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd d]
  simp

theorem undo {d s p : ℕ→ℕ} {B r : ℕ} [Fact (p 0).Prime]
    (odd : ∀i ≤ r,Odd (d i)) (p2 : p 0 ≠ 2)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i)
    {i j : ℕ} (hi : i < r) (hj : j < r)
    (hd : d (i+1)=d (j+1))
    (hm : (p (i+1):ZMod (p 0))=p (j+1)) :
    d i=d j ∧ (p i:ZMod (p 0))=p j := by
  have de : 2^(s i)*d i=2^(s j)*d j := by rw [←lhs i hi,hd,lhs j hj]
  have se := congrArg (fun n : ℕ => n.factorization 2) de
  rw [odd_order (odd i hi.le),odd_order (odd j hj.le)] at se
  rw [se] at de
  have two : (2:ZMod (p 0)) ≠ 0 := by
    have hn : ¬p 0∣2 := fun h => p2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out : (p 0).Prime).ne_one)
    simpa only [Nat.cast_two] using mt (ZMod.natCast_eq_zero_iff 2 (p 0)).mp hn
  have pl := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power i hi)
  have pr := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power j hj)
  push_cast at pl pr
  rw [se,hm] at pl
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) de,
    mul_left_cancel₀ (pow_ne_zero _ two) (pl.symm.trans pr)⟩

theorem state_bound {p s d : ℕ→ℕ} {B M r : ℕ}
    (prime : ∀i ≤ r,(p i).Prime) (p2 : p 0 ≠ 2) (distinct : ∀i,0 < i → i ≤ r → p 0 ≠ p i)
    (odd : ∀i ≤ r,Odd (d i)) (bound : ∀i ≤ r,d i ≤ M)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i) :
    r+1 ≤ (M+1)*p 0 := by
  classical
  let _ : Fact (p 0).Prime := ⟨prime 0 (Nat.zero_le _)⟩
  have clash (i : ℕ) : ∀ j, i < j → j ≤ r → d i=d j → (p i:ZMod (p 0))=p j → False := by
    induction i with
    | zero =>
      intro j j0 jr _ eq
      have zero : (p j : ZMod (p 0))=0 := eq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _))
      exact distinct j j0 jr ((Nat.prime_dvd_prime_iff_eq (prime 0 (by omega)) (prime j jr)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp zero))
    | succ i ih =>
      rintro (_|j) less jr dd eq
      · omega
      · obtain ⟨de,pe⟩:=undo odd p2 power lhs (i:=i) (j:=j) (by omega) (by omega) dd eq
        exact ih j (by omega) (by omega) de pe
  let state (i : ℕ) : ℕ×ZMod (p 0) := (d i,p i)
  have inj : (Finset.range (r+1) : Set ℕ).InjOn state := by
    intro i mi j mj eq
    have ir := Finset.mem_range.mp mi
    have jr := Finset.mem_range.mp mj
    have hde := congrArg Prod.fst eq
    have hpe := congrArg Prod.snd eq
    dsimp [state] at hde hpe
    rcases lt_trichotomy i j with h|h|h
    · exact (clash i j h (by omega) hde hpe).elim
    · exact h
    · exact (clash j i h (by omega) hde.symm hpe.symm).elim
  have card := Finset.card_le_card_of_injOn (s:=Finset.range (r+1))
    (t:=(Finset.range (M+1)) ×ˢ (Finset.univ : Finset (ZMod (p 0)))) state (by
      intro i mi
      have ir := Finset.mem_range.mp mi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := bound i (by omega);dsimp [state];omega),
        Finset.mem_univ _⟩) inj
  simpa [ZMod.card] using card

theorem common_gap {ι : Type*} (I : Finset ι) {δ : ι→ℝ} (pos : ∀i∈I,0<δ i) :
    ∃ε : ℝ,0<ε ∧ ∀i∈I,ε≤δ i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a S ha ih =>
    obtain ⟨u,up,ub⟩:=ih (fun i h => pos i (mem_insert_of_mem h))
    refine ⟨min u (δ a),lt_min up (pos a (by simp)),?_⟩
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ub i h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem finiteOnePathSupports (m N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
    {X : Finset ℕ | (∀p∈X,0<p) ∧ (∏p∈X,(1+(p:ℝ)⁻¹))=(N:ℝ)/D ∧
      ∃ (r : ℕ) (p s : ℕ→ℕ), (∀i≤r,(p i).Prime ∧ Odd (p i)) ∧
        (∀i<r,0<s i) ∧ (∀i<r,p (i+1)+1=2^(s i)*p i) ∧
        (range r).image (fun i => p (i+1))⊆X ∧
        (X\(range r).image (fun i => p (i+1))).card ≤ m}.Finite := by
  classical
  let Path := {w : ℕ×(ℕ→ℕ)×(ℕ→ℕ) //
    (∀i≤w.1,(w.2.1 i).Prime ∧ Odd (w.2.1 i)) ∧
    (∀i<w.1,0<w.2.2 i) ∧
    (∀i<w.1,w.2.1 (i+1)+1=2^(w.2.2 i)*w.2.1 i)}
  let pathLen (w : Path) := w.val.1
  let value (w : Path) := w.val.2.1
  let shift (w : Path) := w.val.2.2
  have isPrime (w : Path) (i : ℕ) (hi : i≤pathLen w) : (value w i).Prime ∧ Odd (value w i) := w.property.1 i hi
  have positiveShift (w : Path) (i : ℕ) (hi : i<pathLen w) : 0<shift w i := w.property.2.1 i hi
  have successor (w : Path) (i : ℕ) (hi : i<pathLen w) : value w (i+1)+1=2^(shift w i)*value w i := w.property.2.2 i hi
  let elapsed (s : ℕ→ℕ) (i : ℕ) := ∑j∈range i,s j
  let pathTime (w : Path) (i : ℕ) : ℕ := elapsed (shift w) i
  have time_zero (w : Path) : (pathTime w) 0=0 := by simp [pathTime,elapsed]
  have time_succ (w : Path) (i : ℕ) : (pathTime w) (i+1)=(pathTime w) i+(shift w) i := Finset.sum_range_succ ..
  let pathNorm (w : Path) : ℝ := ((value w) (pathLen w):ℝ)/2^((pathTime w) (pathLen w))
  let pathWeight (w : Path) : ℝ := ((value w) 0:ℝ)/(pathNorm w)
  have norm_pos (w : Path) : 0<(pathNorm w) := div_pos
    (by exact_mod_cast ((isPrime w) _ le_rfl).1.pos) (by positivity)
  have atLeastTwo (w : Path) (i : ℕ) (hi : i<(pathLen w)) : 2≤2^((shift w) i) := by
    calc 2=2^1 := rfl
         _ ≤ _ := Nat.pow_le_pow_right (by decide) ((positiveShift w) i hi)
  have increasing (w : Path) (i : ℕ) (hi : i<(pathLen w)) : (value w) i<(value w) (i+1) := by
    have h:=(successor w) i hi
    have lo:=((isPrime w) i hi.le).1.two_le
    nlinarith only [Nat.mul_le_mul_right ((value w) i) ((atLeastTwo w) i hi),h,lo]
  have distinct_start (w : Path) (i : ℕ) : 0 < i → i≤(pathLen w) → (value w) 0≠(value w) i := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hi
      have grow (j : ℕ) (h : j≤(pathLen w)) : (value w) 0≤(value w) j := by
        induction j with
        | zero => rfl
        | succ j ih => exact (ih (by omega)).trans ((increasing w) j (by omega)).le
      exact ((grow i (by omega)).trans_lt ((increasing w) i (by omega))).ne
  let pathTail (w : Path) (i : ℕ) : ℝ := (value w) i-2^((pathTime w) i)*(pathNorm w)
  have tail_last (w : Path) : (pathTail w) (pathLen w)=0 := by
    dsimp [pathTail,pathNorm];field_simp;ring
  have tail_step (w : Path) (i : ℕ) (hi : i<(pathLen w)) :
      (2:ℝ)^((shift w) i)*(pathTail w) i=(pathTail w) (i+1)+1 := by
    have h:=congrArg (Nat.cast : ℕ→ℝ) ((successor w) i hi)
    push_cast at h
    dsimp [pathTail];rw [(time_succ w),pow_add]
    linear_combination -h
  have tail_bounds (w : Path) (i : ℕ) (hi : i≤(pathLen w)) : 0≤(pathTail w) i ∧ (pathTail w) i≤1 := by
    refine Nat.decreasingInduction (motive:=fun j _ => 0≤(pathTail w) j ∧ (pathTail w) j≤1) ?_ ?_ hi
    · intro j hj ih
      have h:=(tail_step w) j hj
      have t : (2:ℝ)≤2^((shift w) j) := by exact_mod_cast (atLeastTwo w) j hj
      have p : (0:ℝ)<2^((shift w) j) := by positivity
      exact ⟨nonneg_of_mul_nonneg_right (h ▸ (by linarith : 0≤(pathTail w) (j+1)+1)) p,
        by by_contra! bad;nlinarith only [mul_le_mul_of_nonneg_right t (by linarith : 0≤(pathTail w) j),ih.2,h,bad]⟩
    · simp [tail_last]
  have weight_bounds (w : Path) : 1≤(pathWeight w) ∧ (pathWeight w)≤1+1/(((value w) 0:ℝ)-1) := by
    have t:=(tail_bounds w) 0 (Nat.zero_le _)
    dsimp only [pathTail] at t
    rw [time_zero,pow_zero,one_mul] at t
    have n:=(norm_pos w)
    have p : (2:ℝ)≤(value w) 0 := by exact_mod_cast ((isPrime w) 0 (Nat.zero_le _)).1.two_le
    unfold pathWeight
    constructor
    · apply (le_div_iff₀ n).mpr;linarith [t.1]
    · have p1 : 0 < ((value w) 0:ℝ)-1 := by linarith
      calc
        _ ≤ ((value w) 0:ℝ)/(((value w) 0:ℝ)-1) := div_le_div_of_nonneg_left (by positivity) p1 (by linarith [t.2])
        _ = _ := by field_simp [p1.ne'];ring
  let horizon (B q : ℕ) := (4*B)*((B+1)*q)
  have nat_pow_le {x u : ℕ} (h : x≤u) : (2:ℝ)^x≤2^u := pow_le_pow_right₀ (by norm_num) h
  have norm_gap (w : Path) {A B : ℕ} (ha : Even A) (hb : Odd B) :
      1/((2:ℝ)*2^(horizon B ((value w) 0))) ≤ |(B:ℝ)*(pathNorm w)-A| := by
    by_contra! near
    let K := (B+1)*(value w) 0
    let H := horizon B ((value w) 0)
    let er : ℝ := (B:ℝ)*(pathNorm w)-A
    let D (i : ℕ) : ℤ := (B:ℤ)*(value w) i-(A:ℤ)*2^((pathTime w) i)
    have bsign : 0<B := by obtain ⟨v,hv⟩:=hb;omega
    have oddD (i : ℕ) (hi : i≤(pathLen w)) : Odd (D i) := by
      obtain ⟨v,hv⟩:= hb.mul ((isPrime w) i hi).2
      obtain ⟨a,aa⟩:= ha
      have hw : (B:ℤ)*(value w) i=2*(v:ℤ)+1 := by exact_mod_cast hv
      have ha' : (A:ℤ)=(a:ℤ)+a := by exact_mod_cast aa
      refine ⟨(v:ℤ)-a*2^((pathTime w) i),?_⟩
      dsimp [D];rw [hw,ha'];ring
    have diff (i : ℕ) : (D i:ℝ)=(B:ℝ)*(pathTail w) i+2^((pathTime w) i)*er := by
      dsimp [D,pathTail,er];push_cast;ring
    have tiny (i : ℕ) (hi : (pathTime w) i≤H) : |(2:ℝ)^((pathTime w) i)*er|<1/2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^((pathTime w) i))]
      have ne : |er|<1/((2:ℝ)*2^H) := near
      have ppos : (0:ℝ)<2*2^H := by positivity
      have m:=(lt_div_iff₀ ppos).mp ne
      nlinarith only [mul_le_mul_of_nonneg_right (nat_pow_le hi) (abs_nonneg er),m]
    have rangeD (i : ℕ) (hi : i≤(pathLen w)) (ht : (pathTime w) i≤H) : 1≤D i ∧ D i≤B := by
      have h := abs_lt.mp (tiny i ht)
      have t := (tail_bounds w) i hi
      have r := diff i
      have neg : (-1:ℝ)<D i := by nlinarith only [r,h.1,mul_nonneg (Nat.cast_nonneg B) t.1]
      have pos : (D i:ℝ)<(B:ℝ)+1 := by
        nlinarith only [r,h.2,mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg B : (0:ℝ)≤B)]
      have lo : (-1:ℤ)<D i := by exact_mod_cast neg
      have hi' : D i<(B:ℤ)+1 := by exact_mod_cast pos
      obtain ⟨v,hv⟩:=oddD i hi
      omega
    have small_step (i : ℕ) (hi : i<(pathLen w)) (ht : (pathTime w) i≤H) : (shift w) i≤4*B := by
      have rd:=rangeD i hi.le ht
      have low : (1:ℝ)≤D i := by exact_mod_cast rd.1
      have t:=abs_lt.mp (tiny i ht)
      have δ : (1:ℝ)/2<(B:ℝ)*(pathTail w) i := by linarith [diff i,t.2]
      have cap : (2:ℝ)^((shift w) i)*(pathTail w) i≤2 := by rw [(tail_step w) i hi];linarith [((tail_bounds w) (i+1) (by omega)).2]
      have r : (2:ℝ)^((shift w) i)≤4*B := by
        nlinarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg B : (0:ℝ)≤B),
          mul_le_mul_of_nonneg_left δ.le (show (0:ℝ)≤2^((shift w) i) by positivity)]
      have np : 2^((shift w) i)≤4*B := by exact_mod_cast r
      exact (Nat.le_of_lt Nat.lt_two_pow_self).trans np
    have times (i : ℕ) : i≤(pathLen w) → i≤K → (pathTime w) i≤(4*B)*i := by
      induction i with
      | zero => simp [time_zero]
      | succ i ih =>
        intro len cap
        have ti:=ih (by omega) (by omega)
        have small : (pathTime w) i≤H := ti.trans (Nat.mul_le_mul_left _ (by omega : i≤K))
        rw [(time_succ w),Nat.mul_succ]
        exact Nat.add_le_add ti (small_step i (by omega) small)
    have all (i : ℕ) (l : i≤(pathLen w)) (k : i≤K) : (pathTime w) i≤H :=
      (times i l k).trans (Nat.mul_le_mul_left _ k)
    have len : (pathLen w)<K := by
      by_contra! bad
      let d (i : ℕ) := (D i).toNat
      have dn (i : ℕ) (hi : i≤K) : (d i:ℤ)=D i := Int.toNat_of_nonneg
        (by have := (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).1;omega)
      have od (i : ℕ) (hi : i≤K) : Odd (d i) := by
        have := oddD i (hi.trans bad)
        rw [←dn i hi] at this
        exact_mod_cast this
      have bound (i : ℕ) (hi : i≤K) : d i≤B := by
        have h:= (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).2
        rw [←dn i hi] at h
        exact_mod_cast h
      have step (i : ℕ) (hi : i<K) : d (i+1)+B=2^((shift w) i)*d i := by
        zify
        rw [dn (i+1) (by omega),dn i hi.le]
        have h := congrArg (Nat.cast : ℕ→ℤ) ((successor w) i (by omega))
        push_cast at h
        dsimp [D];rw [(time_succ w),pow_add]
        linear_combination (B:ℤ)*h
      have p2 : (value w) 0≠2 := by obtain ⟨v,hv⟩:=((isPrime w) 0 (by omega)).2;omega
      have fin:=state_bound (fun i h => ((isPrime w) i (h.trans bad)).1) p2
        (fun i hi h => (distinct_start w) i hi (h.trans bad)) od bound
        (fun i hi => (successor w) i (hi.trans_le bad)) step
      dsimp [K] at fin
      omega
    have good := all (pathLen w) le_rfl len.le
    have lo:= (rangeD (pathLen w) le_rfl good).1
    have real : (1:ℝ)≤D (pathLen w) := by exact_mod_cast lo
    rw [diff (pathLen w),(tail_last w),mul_zero,zero_add] at real
    linarith [(abs_lt.mp (tiny (pathLen w) good)).2]
  let pathMasses : Set ℝ := closure (Set.range pathWeight)
  have odds_excluded {N D : ℕ} (hN : Odd N) (hD : Even D) (Dpos : 0<D) :
      (N:ℝ)/D ∉ pathMasses := by
    have dpos : (0:ℝ)<D := by exact_mod_cast Dpos
    by_cases order : N<D
    · have sub : pathMasses⊆Set.Ici (1:ℝ) := closure_minimal (by rintro _ ⟨w,rfl⟩;exact (weight_bounds w).1) isClosed_Ici
      intro h
      have hn : (N:ℝ)<D := by exact_mod_cast order
      exact (not_lt_of_ge (sub h)) ((div_lt_one dpos).mpr hn)
    have nd : D+1≤N := by obtain ⟨u,hu⟩:=hN;obtain ⟨v,hv⟩:=hD;omega
    let C:=D+2
    let T:ℝ:=1+1/(D+1:ℝ)
    let E:ℝ:=1/(2*2^(horizon N C))
    have cl : pathMasses⊆Set.Iic T ∪ {x : ℝ | E≤C*|(N:ℝ)-D*x|} := by
      apply closure_minimal _ (isClosed_Iic.union (isClosed_le continuous_const
        (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)).abs)))
      rintro _ ⟨w,rfl⟩
      by_cases large : C≤(value w) 0
      · left
        have hp : (D:ℝ)+1≤((value w) 0:ℝ)-1 := by
          have := (show (D:ℝ)+2≤(value w) 0 by exact_mod_cast large)
          linarith
        exact (weight_bounds w).2.trans (by dsimp [T];gcongr)
      · right
        have hq : (value w) 0≤C := by omega
        have hor : horizon N ((value w) 0)≤horizon N C :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
        have ε : E ≤ 1/((2:ℝ)*2^(horizon N ((value w) 0))) := by
          dsimp [E]
          gcongr; norm_num
        have gap:=(norm_gap w) (hD.mul_right ((value w) 0)) hN
        have gw:=gap.trans (le_mul_of_one_le_right (abs_nonneg _) (weight_bounds w).1)
        have pos:=(norm_pos w)
        have id : ((N:ℝ)*(pathNorm w)-(D*(value w) 0:ℕ))*(pathWeight w) = ((value w) 0:ℝ)*(N-D*(pathWeight w)) := by
          unfold pathWeight;push_cast;field_simp
        rw [←abs_of_nonneg (zero_le_one.trans (weight_bounds w).1),←abs_mul,id,abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)] at gw
        change E≤(C:ℝ)*|(N:ℝ)-D*(pathWeight w)|
        exact (ε.trans gw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : ((value w) 0:ℝ)≤(C:ℝ)) (abs_nonneg _))
    intro inside
    rcases cl inside with far|gap
    · change (N:ℝ)/D≤T at far
      have hn : (D:ℝ)+1≤N := by exact_mod_cast nd
      have hi : T<(N:ℝ)/D := by
        apply (lt_div_iff₀ dpos).mpr
        dsimp [T]
        have dp : (0:ℝ)<D+1 := by positivity
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hn dp.le]
      exact far.not_gt hi
    · change E≤(C:ℝ)*|(N:ℝ)-D*(N/D)| at gap
      rw [mul_div_cancel₀ _ dpos.ne',sub_self,abs_zero,mul_zero] at gap
      exact (by dsimp [E];positivity : 0<E).not_ge gap
  let abundance (P : Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)
  let vertices (w : Path) : Finset ℕ := (range ((pathLen w)+1)).image (value w)
  let upperVertices (w : Path) : Finset ℕ := (range (pathLen w)).image (fun i => (value w) (i+1))
  have start_mem (w : Path) : (value w) 0∈(vertices w) := mem_image.mpr ⟨0,by simp,rfl⟩
  have vertices_eq (w : Path) : (vertices w)=insert ((value w) 0) (upperVertices w) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      cases i with
      | zero => simp
      | succ i => exact mem_insert_of_mem (mem_image.mpr ⟨i,by simpa using hi,rfl⟩)
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact (start_mem w)
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        exact mem_image.mpr ⟨i+1,by simpa using hi,rfl⟩
  have increase_on (w : Path) {i j : ℕ} (hi : i<j) (hj : j≤(pathLen w)) : (value w) i<(value w) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have inc:=(increasing w) j (by omega)
      by_cases h : i=j
      · exact h ▸ inc
      · exact (ih (by omega) (by omega)).trans inc
  have upper_abundance (w : Path) : abundance (upperVertices w)=(pathWeight w) := by
    let f (i : ℕ) := (value w) (i+1)
    have hinj : Set.InjOn f (range (pathLen w)) := by
      intro i hi j hj eq
      have ci:=mem_range.mp hi
      have cj:=mem_range.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (((increase_on w) (by omega : i+1 < j+1) (by omega)).ne eq)
      · exact h
      · exact False.elim (((increase_on w) (by omega : j+1 < i+1) (by omega)).ne eq.symm)
    have telescope (i : ℕ) (hi : i≤(pathLen w)) :
        (∏j∈range i,(1+((value w) (j+1):ℝ)⁻¹))*((value w) i)=2^((pathTime w) i)*((value w) 0) := by
      induction i with
      | zero => simp [time_zero]
      | succ i ih =>
        have pre:=ih (by omega)
        have pos : ((value w) (i+1):ℝ)≠0 := by exact_mod_cast ((isPrime w) _ hi).1.ne_zero
        have h:=congrArg (Nat.cast : ℕ→ℝ) ((successor w) i (by omega))
        push_cast at h
        rw [prod_range_succ,(time_succ w),pow_add]
        calc
          _ = (∏j∈range i,(1+((value w) (j+1):ℝ)⁻¹))*(((value w) (i+1):ℝ)+1) := by field_simp
          _ = _ := by rw [h];linear_combination (2:ℝ)^((shift w) i)*pre
    change (∏p∈(range (pathLen w)).image f,(1+(p:ℝ)⁻¹))=_
    rw [prod_image hinj]
    unfold pathWeight pathNorm
    field_simp
    apply (eq_div_iff (by exact_mod_cast ((isPrime w) (pathLen w) le_rfl).1.ne_zero)).mpr
    simpa [f,one_div,mul_comm] using telescope (pathLen w) le_rfl
  let drop (w : Path) (_hr : 0<pathLen w) : Path :=
    ⟨(pathLen w-1,fun i => value w (i+1),fun i => shift w (i+1)),
      fun i h => isPrime w _ (by omega),fun i h => positiveShift w _ (by omega),
      fun i h => successor w _ (by omega)⟩
  have upper_drop {w : Path} (hr : 0 < (pathLen w)) :
      (upperVertices w)=insert ((value w) 1) (upperVertices (drop w hr)) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      cases i with
      | zero => simp
      | succ i =>
        refine mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩)
        have := mem_range.mp hi
        change i<(pathLen w)-1
        omega
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact mem_image.mpr ⟨0,mem_range.mpr hr,rfl⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        have t:=mem_range.mp hi
        change i<(pathLen w)-1 at t
        exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have weight_drop {w : Path} (hr : 0 < (pathLen w)) :
      (pathWeight w)=(1+((value w) 1:ℝ)⁻¹)*(pathWeight (drop w hr)) := by
    have no : (value w) 1∉(upperVertices (drop w hr)) := by
      rintro h
      obtain ⟨i,hi,eq⟩:=mem_image.mp h
      have t:=mem_range.mp hi
      change i<(pathLen w)-1 at t
      exact ((increase_on w) (by omega : 1 < i+1+1) (by omega)).ne eq.symm
    rw [←(upper_abundance w),upper_drop hr,←upper_abundance (drop w hr)]
    exact Finset.prod_insert no
  have weight_le_first {w : Path} (hr : 0 < (pathLen w)) :
      (pathWeight w)≤1+2/(((value w) 1:ℝ)-1) := by
    have p : (2:ℝ)≤(value w) 1 := by exact_mod_cast ((isPrime w) _ hr).1.two_le
    have b:=(weight_bounds (drop w hr)).2
    change (pathWeight (drop w hr))≤1+1/(((value w) 1:ℝ)-1) at b
    rw [weight_drop hr]
    calc
      _ ≤ (1+((value w) 1:ℝ)⁻¹)*(1+1/(((value w) 1:ℝ)-1)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by field_simp [show ((value w) 1:ℝ)≠0 by linarith,show ((value w) 1:ℝ)-1≠0 by linarith];ring
  have weight_empty {w : Path} (h : (pathLen w)=0) : (pathWeight w)=1 := by
    rw [←(upper_abundance w)]
    simp [upperVertices,h,abundance]
  let BelowGap (S : Set ℝ) (R : ℝ) : Prop := ∃ ε : ℝ, 0<ε ∧ ∀x∈S,x<R → x≤R-ε
  have gap_of_not_mem_closure {S : Set ℝ} {R : ℝ} (h : R∉closure S) : BelowGap S R := by
    obtain ⟨ε,ep,sub⟩:=Metric.isOpen_iff.mp (isClosed_closure (s:=S)).isOpen_compl R h
    refine ⟨ε,ep,fun x xs below => ?_⟩
    by_contra! close
    have inball : x∈Metric.ball R ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)];linarith
    exact (sub inball) (subset_closure xs)
  have path_step {R : ℝ} (next : ∀p : ℕ,p.Prime → Odd p →
      BelowGap (Set.range pathWeight) (R/(1+(p:ℝ)⁻¹))) : BelowGap (Set.range pathWeight) R := by
    by_cases hi : 1<R
    · obtain ⟨C,large⟩:=exists_nat_gt (1+4/(R-1))
      let small:=(range C).filter (fun p => p.Prime ∧ Odd p)
      have pick (p : ℕ) : ∃ε : ℝ, 0<ε ∧ (p∈small → ∀y∈Set.range pathWeight,
          y<R/(1+(p:ℝ)⁻¹) → y≤R/(1+(p:ℝ)⁻¹)-ε) := by
        by_cases m : p∈small
        · obtain ⟨ε,pos,h⟩:=next p (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
          exact ⟨ε,pos,fun _ => h⟩
        · exact ⟨1,by norm_num,fun h => (m h).elim⟩
      choose δ hδ hb using pick
      obtain ⟨ε,pos,unif⟩:=common_gap small (fun p _ => hδ p)
      let gap:=min ((R-1)/2) ε
      refine ⟨gap,lt_min (by linarith) pos,?_⟩
      rintro x ⟨w,rfl⟩ lt
      have first : gap≤(R-1)/2 := min_le_left _ _
      by_cases empty : (pathLen w)=0
      · rw [weight_empty empty];linarith
      have hr : 0<(pathLen w) := Nat.pos_of_ne_zero empty
      let q:=(value w) 1
      by_cases big : C≤q
      · have qbig : 1+4/(R-1)<(q:ℝ) := large.trans_le (by exact_mod_cast big)
        have rp : 0<R-1 := by linarith
        have qp : (0:ℝ)<q-1 := by have := (div_pos (by norm_num : (0:ℝ)<4) rp);linarith
        have cut : 2/((q:ℝ)-1)≤(R-1)/2 := by
          apply (div_le_iff₀ qp).mpr
          have mul:= (div_lt_iff₀ rp).mp (by linarith : 4/(R-1)<q-1)
          linarith
        have lim := (weight_le_first (w:=w)) hr
        change (pathWeight w)≤1+2/((q:ℝ)-1) at lim
        linarith
      · have qs : q∈small := mem_filter.mpr ⟨mem_range.mpr (by omega),(isPrime w) 1 hr⟩
        let A:ℝ:=1+(q:ℝ)⁻¹
        have a1 : 1≤A := by dsimp [A];simp
        have a0 : 0<A := zero_lt_one.trans_le a1
        have split : (pathWeight w)=A*(pathWeight (drop w hr)):=(weight_drop (w:=w)) hr
        have yl : (pathWeight (drop w hr))<R/A := (lt_div_iff₀ a0).mpr (by rw [mul_comm,←split];exact lt)
        have yb:=hb q qs _ ⟨drop w hr,rfl⟩ yl
        change (pathWeight (drop w hr))≤R/A-δ q at yb
        have minus:=mul_le_mul_of_nonneg_left yb a0.le
        rw [mul_sub,mul_div_cancel₀ _ a0.ne',←split] at minus
        have gm : gap≤δ q := (min_le_right _ _).trans (unif q qs)
        have scale : δ q≤A*δ q := le_mul_of_one_le_left (hδ q).le a1
        linarith
    · refine ⟨1,by norm_num,?_⟩
      rintro _ ⟨w,rfl⟩ below
      linarith [(weight_bounds w).1]
  have path_rational_gap (N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
      BelowGap (Set.range pathWeight) ((N:ℝ)/D) := by
    have step (k : ℕ) : ∀u D : ℕ,Odd u → 0<D →
        BelowGap (Set.range pathWeight) (((2^k*u:ℕ):ℝ)/D) := by
      induction k with
      | zero =>
        intro u D odd pos
        simp only [pow_zero,one_mul]
        apply path_step
        intro p prim podd
        have hD : Even (D*(p+1)) := (podd.add_one).mul_left D
        have no:=odds_excluded (odd.mul podd) hD (Nat.mul_pos pos (Nat.succ_pos p))
        have eq : (u:ℝ)/D/(1+(p:ℝ)⁻¹)=((u*p:ℕ):ℝ)/((D*(p+1):ℕ):ℝ) := by
          have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
          push_cast;field_simp
        rw [eq];exact gap_of_not_mem_closure no
      | succ k ih =>
        intro u D odd pos
        apply path_step
        intro p prim podd
        obtain ⟨v,pv⟩:=podd
        have new:=ih (u*p) (D*(v+1)) (odd.mul ⟨v,pv⟩) (Nat.mul_pos pos (Nat.succ_pos v))
        have eq : (((2^(k+1)*u:ℕ):ℝ)/D)/(1+(p:ℝ)⁻¹)=((2^k*(u*p):ℕ):ℝ)/((D*(v+1):ℕ):ℝ) := by
          have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
          have e : (p:ℝ)+1=2*(v+1:ℝ) := by exact_mod_cast (show p+1=2*(v+1) by omega)
          push_cast;field_simp;rw [e,pow_succ];ring
        rw [eq];exact new
    obtain ⟨k,u,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd n0.ne'
    exact eq ▸ step k u D odd d0
  let atomN (x : ℕ) : ℝ := 1+(x:ℝ)⁻¹
  have atomN_one_le (x : ℕ) : 1≤atomN x := by simp [atomN]
  have atomN_pos (x : ℕ) : 0<atomN x := zero_lt_one.trans_le (atomN_one_le x)
  let mixedMass : ℕ→Set ℝ := Nat.rec (Set.range pathWeight) (fun _ S => S * Set.range atomN)
  have mixed_ge_one {m : ℕ} {x : ℝ} (h : x∈mixedMass m) : 1≤x := by
    induction m generalizing x with
    | zero => obtain ⟨w,rfl⟩:=h;exact (weight_bounds w).1
    | succ m ih =>
      obtain ⟨y,yh,z,⟨n,rfl⟩,rfl⟩:=h
      exact one_le_mul_of_one_le_of_one_le (ih yh) (atomN_one_le n)
  have mixed_mono {j m : ℕ} (h : j ≤ m) : mixedMass j⊆mixedMass m := by
    induction h with
    | refl => rfl
    | step h ih =>
      intro x hx
      have h1 : (1:ℝ)∈Set.range atomN := ⟨0,by simp [atomN]⟩
      simpa [mixedMass] using Set.mul_mem_mul (ih hx) h1
  have product_mixed (w : Path) (F : Finset ℕ) : (pathWeight w)*abundance F∈mixedMass F.card := by
    induction F using Finset.induction_on with
    | empty => simp [abundance,mixedMass]
    | insert p F hp ih =>
      rw [card_insert_of_notMem hp]
      have hmem:=Set.mul_mem_mul ih (Set.mem_range_self p : atomN p∈Set.range atomN)
      simpa [mixedMass,abundance,atomN,prod_insert hp,mul_left_comm,mul_assoc,mul_comm] using hmem
  have mixed_rational_gap (m N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
      BelowGap (mixedMass m) ((N:ℝ)/D) := by
    induction m generalizing N D with
    | zero => exact path_rational_gap N D n0 d0
    | succ m ih =>
      let R:ℝ:=(N:ℝ)/D
      have Rpos : 0<R := by dsimp [R];positivity
      obtain ⟨δ,δpos,hδ⟩:=ih N D n0 d0
      change ∀y∈mixedMass m,y<R → y≤R-δ at hδ
      obtain ⟨C,large⟩:=exists_nat_gt (2*R/δ)
      have each (p : ℕ) : BelowGap (mixedMass m) (R/atomN p) := by
        cases p with
        | zero => simpa [R,atomN] using ih N D n0 d0
        | succ n =>
          have np : ((n+1:ℕ):ℝ)≠0 := by positivity
          have eq : R/atomN (n+1)=((N*(n+1):ℕ):ℝ)/((D*(n+1+1):ℕ):ℝ) := by
            dsimp [R,atomN];push_cast at *;field_simp
          rw [eq];exact ih _ _ (by positivity) (by positivity)
      choose η ηpos bounds using each
      obtain ⟨ε,εpos,unif⟩:=common_gap (range C) (fun p _ => ηpos p)
      refine ⟨min ε (δ/2),lt_min εpos (by linarith),?_⟩
      rintro x ⟨y,yh,z,⟨p,rfl⟩,rfl⟩ lt
      change y*atomN p<R at lt
      change y*atomN p≤R-min ε (δ/2)
      have yp : 0<y := zero_lt_one.trans_le (mixed_ge_one yh)
      have yr : y<R := lt_of_le_of_lt (le_mul_of_one_le_right yp.le (atomN_one_le p)) lt
      by_cases hp : p<C
      · have hb:=bounds p y yh ((lt_div_iff₀ (atomN_pos p)).mpr lt)
        have scale:=mul_le_mul_of_nonneg_right hb (atomN_pos p).le
        rw [sub_mul,div_mul_cancel₀ _ (atomN_pos p).ne'] at scale
        have bigger:=le_mul_of_one_le_right (ηpos p).le (atomN_one_le p)
        have small: min ε (δ/2)≤η p := (min_le_left _ _).trans (unif p (mem_range.mpr hp))
        linarith
      · have lp : 2*R/δ<(p:ℝ) := large.trans_le (by exact_mod_cast (show C≤p by omega))
        have p0 : (0:ℝ)<p := (div_pos (by linarith) δpos).trans lp
        have yb:=hδ y yh yr
        have e : y/(p:ℝ)≤δ/2 := by
          apply (div_le_iff₀ p0).mpr
          linarith [(div_lt_iff₀ δpos).mp lp]
        have small : min ε (δ/2)≤δ/2 := min_le_right _ _
        dsimp [atomN];rw [mul_add,mul_one,←div_eq_mul_inv];linarith
  have path_exact_length {N D : ℕ} (np : 0<N) (dp : 0<D) (w : Path)
      (eq : (pathWeight w)=(N:ℝ)/D) : (pathLen w)≤N := by
    have den : ((value w) (pathLen w):ℝ)≠0 := by exact_mod_cast ((isPrime w) _ le_rfl).1.ne_zero
    unfold pathWeight pathNorm at eq
    field_simp at eq
    have intEq : 2^((pathTime w) (pathLen w))*((value w) 0*D)=N*(value w) (pathLen w) := by
      exact_mod_cast (by linear_combination eq : (2:ℝ)^((pathTime w) (pathLen w))*((value w) 0*D)=N*(value w) (pathLen w))
    have dv : 2^((pathTime w) (pathLen w))∣N*(value w) (pathLen w) := ⟨_,intEq.symm⟩
    have canc := (((isPrime w) (pathLen w) le_rfl).2.coprime_two_left.pow_left _).dvd_of_dvd_mul_right dv
    have time_bound (i : ℕ) (hi : i≤(pathLen w)) : i≤(pathTime w) i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => rw [(time_succ w)];have := ih (by omega);have := (positiveShift w) i (by omega);omega
    exact (time_bound _ le_rfl).trans ((Nat.lt_two_pow_self (n:=_)).le.trans (Nat.le_of_dvd np canc))
  have rational_path_length (m N D : ℕ) (np : 0<N) (dp : 0<D) :
      ∃B : ℕ,∀ (w : Path) (F : Finset ℕ), F.card ≤ m → (∀p∈F,0<p) →
        (pathWeight w)*abundance F=(N:ℝ)/D → (pathLen w)≤B := by
    classical
    induction m generalizing N D with
    | zero =>
      refine ⟨N,fun w F card pos eq => ?_⟩
      have hF : F=∅ := Finset.card_eq_zero.mp (by omega)
      rw [hF] at eq
      exact path_exact_length np dp w (by simpa [abundance] using eq)
    | succ m ih =>
      let R:ℝ:=(N:ℝ)/D
      have rp : 0<R := by dsimp [R];positivity
      obtain ⟨δ,δp,gap⟩:=mixed_rational_gap m N D np dp
      change ∀x∈mixedMass m,x<R → x≤R-δ at gap
      obtain ⟨C,large⟩:=exists_nat_gt (R/δ)
      have each (q : ℕ) : ∃B : ℕ,∀ (w : Path) (F : Finset ℕ), F.card ≤ m → (∀p∈F,0<p) →
          (pathWeight w)*abundance F=R/atomN (q+1) → (pathLen w)≤B := by
        have nq : ((q+1:ℕ):ℝ)≠0 := by positivity
        have eq : R/atomN (q+1)=((N*(q+1):ℕ):ℝ)/((D*(q+1+1):ℕ):ℝ) := by
          dsimp [R,atomN];push_cast at *;field_simp
        rw [eq];exact ih _ _ (by positivity) (by positivity)
      choose B hB using each
      refine ⟨max N ((range C).sup B),?_⟩
      intro w F card pos eq
      rcases F.eq_empty_or_nonempty with rfl|⟨p,pp⟩
      · exact (path_exact_length np dp w (by simpa [abundance] using eq)).trans (le_max_left _ _)
      have ppos:=pos p pp
      obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ppos.ne'
      change q+1∈F at pp
      let X:=F.erase (q+1)
      have size : X.card ≤ m := by have := card_erase_add_one pp;dsimp [X];omega
      have low:=mixed_mono size (product_mixed w X)
      have part : (pathWeight w)*abundance X*atomN (q+1)=R := by
        rw [mul_assoc, mul_comm (abundance X)]
        change (pathWeight w)*((1+((q+1:ℕ):ℝ)⁻¹)*∏x∈F.erase (q+1),(1+(x:ℝ)⁻¹))=R
        rw [mul_prod_erase F (fun x : ℕ => 1+(x:ℝ)⁻¹) pp];exact eq
      have part' := (eq_div_iff (atomN_pos _).ne').mpr part
      have apos : 1<atomN (q+1) := by
        exact lt_add_of_pos_right _ (by positivity : 0<((q+1:ℕ):ℝ)⁻¹)
      have cut := gap _ low (part' ▸ div_lt_self rp apos)
      rw [part'] at cut
      have qp : (0:ℝ)<q+1 := by positivity
      have arith : R-R/atomN (q+1)=R/(q+1+1:ℝ) := by
        dsimp [atomN];push_cast;field_simp;ring
      have small : (q:ℝ)+1+1≤R/δ := by
        apply (le_div_iff₀ δp).mpr
        have h : δ≤R/(q+1+1:ℝ) := by linarith
        have h' := (le_div_iff₀ (by positivity : (0:ℝ)<q+1+1)).mp h
        linarith
      have qlt : q<C := by exact_mod_cast (show (q:ℝ)<C by linarith)
      apply (hB q w X size (fun p hp => pos p (mem_of_mem_erase hp)) part').trans
      exact (le_sup (f:=B) (mem_range.mpr qlt)).trans (le_max_right _ _)
  have finite_rational_path_supports (m N D : ℕ) (np : 0<N) (dp : 0<D) :
      {X : Finset ℕ | (∀p∈X,0<p) ∧ abundance X=(N:ℝ)/D ∧
        ∃w : Path,(upperVertices w)⊆X ∧ (X\(upperVertices w)).card ≤ m}.Finite := by
    obtain ⟨B,hB⟩:=rational_path_length m N D np dp
    refine ((Set.finite_Iic (B+m)).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k ((N:ℝ)/D)).subset ?_
    rintro X ⟨pos,eq,w,sub,size⟩
    have prod : (pathWeight w)*abundance (X\(upperVertices w))=(N:ℝ)/D := by
      rw [←(upper_abundance w),mul_comm,←eq];exact prod_sdiff sub
    have len:=hB w _ size (fun p h => pos p (Finset.mem_sdiff.mp h).1) prod
    have last : (upperVertices w).card≤(pathLen w) := (card_image_le).trans (by simp)
    have card : X.card≤B+m := by have := card_sdiff_add_card_eq_card sub;omega
    exact Set.mem_iUnion₂.mpr ⟨X.card,Set.mem_Iic.mpr card,rfl,pos,eq⟩
  refine (finite_rational_path_supports m N D n0 d0).subset ?_
  rintro X ⟨pos,eq,r,p,s,pr,sh,edge,sub,size⟩
  exact ⟨pos,eq,⟨(r,p,s),pr,sh,edge⟩,sub,size⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem coverFromStarts {X : Finset ℕ} {M D : ℕ} (pr : ∀p∈X,p.Prime ∧ Odd p)
    (unique : ∀c∈X,∀p∈X,∀q∈X,c∣p+1 → c∣q+1 → p=q)
    (hstart : (X.filter (fun q => ∀p∈X,¬∃s : ℕ,0<s ∧ q+1=2^s*p)).card ≤ M)
    (second : ∀ (v w : ℕ→ℕ) (r u : ℕ),
      (∀i≤r,v i∈X) → (∀i<r,∃s : ℕ,0<s ∧ v (i+1)+1=2^s*v i) →
      (∀i≤u,w i∈X) → (∀i<u,∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) →
      Disjoint ((range (r+1)).image v) ((range (u+1)).image w) → min r u≤D) :
    ∃ (r : ℕ) (p s : ℕ→ℕ), (∀i≤r,(p i).Prime ∧ Odd (p i)) ∧
        (∀i<r,0<s i) ∧ (∀i<r,p (i+1)+1=2^(s i)*p i) ∧
        (range r).image (fun i => p (i+1))⊆X ∧
        (X\(range r).image (fun i => p (i+1))).card ≤ (D+1)*(M+1)+1 := by
  classical
  let Path := {w : ℕ×(ℕ→ℕ)×(ℕ→ℕ) //
    (∀i≤w.1,(w.2.1 i).Prime ∧ Odd (w.2.1 i)) ∧
    (∀i<w.1,0<w.2.2 i) ∧
    (∀i<w.1,w.2.1 (i+1)+1=2^(w.2.2 i)*w.2.1 i)}
  let pathLen (w : Path) := w.val.1
  let value (w : Path) := w.val.2.1
  let shift (w : Path) := w.val.2.2
  have isPrime (w : Path) (i : ℕ) (hi : i≤pathLen w) : (value w i).Prime ∧ Odd (value w i) := w.property.1 i hi
  have positiveShift (w : Path) (i : ℕ) (hi : i<pathLen w) : 0<shift w i := w.property.2.1 i hi
  have successor (w : Path) (i : ℕ) (hi : i<pathLen w) : value w (i+1)+1=2^(shift w i)*value w i := w.property.2.2 i hi
  have atLeastTwo (w : Path) (i : ℕ) (hi : i<(pathLen w)) : 2≤2^((shift w) i) := by
    calc 2=2^1 := rfl
         _ ≤ _ := Nat.pow_le_pow_right (by decide) ((positiveShift w) i hi)
  have increasing (w : Path) (i : ℕ) (hi : i<(pathLen w)) : (value w) i<(value w) (i+1) := by
    have h:=(successor w) i hi
    have lo:=((isPrime w) i hi.le).1.two_le
    nlinarith only [Nat.mul_le_mul_right ((value w) i) ((atLeastTwo w) i hi),h,lo]
  let vertices (w : Path) : Finset ℕ := (range ((pathLen w)+1)).image (value w)
  let upperVertices (w : Path) : Finset ℕ := (range (pathLen w)).image (fun i => (value w) (i+1))
  have start_mem (w : Path) : (value w) 0∈(vertices w) := mem_image.mpr ⟨0,by simp,rfl⟩
  have vertices_eq (w : Path) : (vertices w)=insert ((value w) 0) (upperVertices w) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      cases i with
      | zero => simp
      | succ i => exact mem_insert_of_mem (mem_image.mpr ⟨i,by simpa using hi,rfl⟩)
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact (start_mem w)
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        exact mem_image.mpr ⟨i+1,by simpa using hi,rfl⟩
  have increase_on (w : Path) {i j : ℕ} (hi : i<j) (hj : j≤(pathLen w)) : (value w) i<(value w) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have inc:=(increasing w) j (by omega)
      by_cases h : i=j
      · exact h ▸ inc
      · exact (ih (by omega) (by omega)).trans inc
  let link (p q : ℕ) : Prop := ∃s : ℕ, 0<s ∧ q+1=2^s*p
  let starts (X : Finset ℕ) : Finset ℕ := X.filter fun q => ∀p∈X,¬link p q
  have mem_starts {X : Finset ℕ} {q : ℕ} :
      q∈starts X ↔ q∈X ∧ ∀p∈X,¬link p q := by
    classical
    exact mem_filter
  have link_less {p q : ℕ} (p2 : 2≤p) (h : link p q) : p<q := by
    obtain ⟨s,hs,eq⟩:=h
    have big : 2≤2^s := by
      calc 2=2^1 := rfl
           _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
    nlinarith only [Nat.mul_le_mul_right p big,eq,p2]
  have path_cover {X : Finset ℕ} {D : ℕ}
      (pr : ∀p∈X, p.Prime ∧ Odd p)
      (uniq : ∀p∈X, ∀q∈X, ∀u∈X, link p q → link p u → q=u)
      (depth : ∀w : Path, (vertices w)⊆X → (pathLen w)≤D) :
      X.card≤(D+1)*(starts X).card := by
    classical
    let up (p : ℕ) := if h : ∃ q∈X,link p q then h.choose else 0
    have lift {c q : ℕ} (hc : c∈X) (hq : q∈X) (edge : link c q) : up c=q := by
      have ex : ∃v∈X,link c v := ⟨q,hq,edge⟩
      dsimp only [up];rw [dif_pos ex]
      exact uniq c hc _ ex.choose_spec.1 q hq ex.choose_spec.2 edge
    have reached : ∀p∈X, ∃ t∈starts X, ∃k : ℕ, up^[k] t=p ∧
        (∀i≤k,up^[i] t∈X) ∧ (∀i<k,link (up^[i] t) (up^[i+1] t)) := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        intro hp
        by_cases bottom : ∀c∈X,¬link c p
        · exact ⟨p,mem_starts.mpr ⟨hp,bottom⟩,0,rfl,fun i hi => by simpa [show i=0 by omega] using hp,
            fun i hi => by omega⟩
        · push Not at bottom
          obtain ⟨c,hc,hd⟩:=bottom
          obtain ⟨t,ht,k,he,hm,hs⟩:=ih c (link_less (pr c hc).1.two_le hd) hc
          have eq : up^[k+1] t=p := by rw [Function.iterate_succ_apply',he,lift hc hp hd]
          refine ⟨t,ht,k+1,eq,?_,?_⟩
          · intro i hi
            by_cases h : i≤k
            · exact hm i h
            · simpa [show i=k+1 by omega,eq] using hp
          · intro i hi
            by_cases h : i<k
            · exact hs i h
            · simpa only [show i=k by omega,eq,he] using hd
    have cover : X⊆(range (D+1)).biUnion (fun k => (starts X).image (up^[k])) := by
      intro p hp
      obtain ⟨t,ht,k,he,hm,hs⟩:=reached p hp
      let s (i : ℕ) := if h : i<k then (hs i h).choose else 0
      let w : Path := ⟨(k,fun i => up^[i] t,s),fun i h => pr _ (hm i h),
        fun i h => by simpa [s,h] using (hs i h).choose_spec.1,
        fun i h => by simpa [s,h] using (hs i h).choose_spec.2⟩
      have ws : (vertices w)⊆X := by
        intro a m
        obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        exact hm i (by have := mem_range.mp hi;change i<k+1 at this;omega)
      have bk:=depth w ws
      change k≤D at bk
      exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_image.mpr ⟨t,ht,he⟩⟩
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ k∈range (D+1),((starts X).image (up^[k])).card := card_biUnion_le
      _ ≤ ∑ _k∈range (D+1),(starts X).card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  have starts_erase_path {X : Finset ℕ} (w : Path) (sub : (vertices w)⊆X)
      (uniq : ∀p∈X, ∀q∈X, ∀u∈X, link p q → link p u → q=u) :
      (starts (X\(vertices w))).card≤(starts X).card+1 := by
    classical
    let extra := starts (X\(vertices w)) \ starts X
    have lost (q : ℕ) (hq : q∈extra) : link ((value w) (pathLen w)) q := by
      obtain ⟨res,no⟩:=Finset.mem_sdiff.mp hq
      obtain ⟨m,leaf⟩:=mem_starts.mp res
      have mem:=Finset.mem_sdiff.mp m
      have all : ¬∀c∈X,¬link c q := fun h => no (mem_starts.mpr ⟨mem.1,h⟩)
      push Not at all
      obtain ⟨c,hc,edge⟩:=all
      have cs : c∈(vertices w) := by by_contra miss;exact leaf c (Finset.mem_sdiff.mpr ⟨hc,miss⟩) edge
      obtain ⟨i,mi,rfl⟩:=mem_image.mp cs
      have idx : i≤(pathLen w) := by have := mem_range.mp mi;omega
      by_cases h : i=(pathLen w)
      · simpa [h] using edge
      · have lt : i<(pathLen w) := by omega
        have nm : (value w) (i+1)∈(vertices w) := mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
        have nx : link ((value w) i) ((value w) (i+1)) := ⟨(shift w) i,(positiveShift w) i lt,(successor w) i lt⟩
        exact (mem.2 ((uniq _ hc _ (sub nm) q mem.1 nx edge) ▸ nm)).elim
    have ex1 : extra.card≤1 := Finset.card_le_one.mpr (by
      intro q hq u hu
      have top:= sub (mem_image.mpr ⟨(pathLen w),mem_range.mpr (by omega),rfl⟩)
      exact uniq _ top q (Finset.mem_sdiff.mp (mem_starts.mp (Finset.mem_sdiff.mp hq).1).1).1 u
        (Finset.mem_sdiff.mp (mem_starts.mp (Finset.mem_sdiff.mp hu).1).1).1 (lost q hq) (lost u hu))
    have hcov : starts (X\(vertices w))⊆starts X ∪ extra := by
      intro q h
      by_cases hq : q∈starts X
      · exact mem_union_left _ hq
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hq⟩)
    exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ex1 _))
  let singlePath (p : ℕ) (h : p.Prime ∧ Odd p) : Path :=
    ⟨(0,fun _ => p,fun _ => 0),fun _ _ => h,by omega,by omega⟩
  have vertices_singleton (p : ℕ) (h : p.Prime ∧ Odd p) :
      vertices (singlePath p h)={p} := by simp [vertices,singlePath,pathLen,value]
  have longest {X : Finset ℕ} (nonempty : X.Nonempty) (pr : ∀p∈X,p.Prime ∧ Odd p) :
      ∃w : Path, (vertices w)⊆X ∧ ∀v : Path, (vertices v)⊆X → (pathLen v) ≤ (pathLen w) := by
    classical
    let lengths := (range (X.card+1)).filter (fun k => ∃ w : Path, (pathLen w)=k ∧ (vertices w)⊆X)
    have visible (w : Path) (sub : (vertices w)⊆X) : (pathLen w)∈lengths := by
      have inj : Set.InjOn (value w) (range ((pathLen w)+1)) := by
        intro i mi j mj eq
        have hi := mem_range.mp mi
        have hj := mem_range.mp mj
        rcases lt_trichotomy i j with h|h|h
        · exact (((increase_on w) h (by omega)).ne eq).elim
        · exact h
        · exact (((increase_on w) h (by omega)).ne eq.symm).elim
      have card : (vertices w).card=(pathLen w)+1 := by unfold vertices;rw [card_image_of_injOn inj,card_range]
      have bs:=card_le_card sub
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),w,rfl,sub⟩
    obtain ⟨p,hp⟩:=nonempty
    have ne : lengths.Nonempty := ⟨0,visible (singlePath p (pr p hp)) (by simpa [vertices_singleton] using hp)⟩
    obtain ⟨w,eq,ws⟩:=(mem_filter.mp (max'_mem lengths ne)).2
    exact ⟨w,ws,fun v h => eq ▸ le_max' _ _ (visible v h)⟩
  have ordinary_width {X : Finset ℕ} {M D : ℕ}
      (pr : ∀p∈X,p.Prime ∧ Odd p)
      (uniq : ∀p∈X, ∀q∈X, ∀u∈X, link p q → link p u → q=u)
      (width : (starts X).card ≤  M)
      (atLeastTwo : ∀v w : Path, (vertices v)⊆X → (vertices w)⊆X → Disjoint (vertices v) (vertices w) →
        min (pathLen v) (pathLen w) ≤ D) :
      ∃w : Path, (upperVertices w)⊆X ∧ (X\(upperVertices w)).card ≤ (D+1)*(M+1)+1 := by
    classical
    by_cases nx : X.Nonempty
    · obtain ⟨w,sub,top⟩:=longest nx pr
      let R:=X\(vertices w)
      have rsub : R⊆X := sdiff_subset
      have dis : Disjoint R (vertices w) := disjoint_sdiff_self_left
      have depth (v : Path) (sv : (vertices v)⊆R) : (pathLen v) ≤ D := by
        have bounded:=atLeastTwo v w (sv.trans rsub) sub (dis.mono_left sv)
        simpa [Nat.min_eq_left (top v (sv.trans rsub))] using bounded
      have rc:=path_cover (fun p h => pr p (rsub h))
        (fun p hp q hq u hu => uniq p (rsub hp) q (rsub hq) u (rsub hu)) depth
      have startsR : (starts R).card ≤  M+1 := (starts_erase_path w sub uniq).trans (Nat.add_le_add_right width 1)
      have cap : R.card ≤ (D+1)*(M+1) := rc.trans (Nat.mul_le_mul_left (D+1) startsR)
      have cover : X\(upperVertices w)⊆insert ((value w) 0) R := by
        intro q m
        obtain ⟨inX,h⟩:=Finset.mem_sdiff.mp m
        by_cases eq : q=(value w) 0
        · simp [eq]
        · exact mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨inX,by simp [(vertices_eq w),eq,h]⟩)
      have us : (upperVertices w)⊆X := (subset_insert _ _).trans ((vertices_eq w) ▸ sub)
      exact ⟨w,us,(card_le_card cover).trans ((card_insert_le _ _).trans (Nat.add_le_add_right cap 1))⟩
    · rw [not_nonempty_iff_eq_empty.mp nx]
      refine ⟨singlePath 3 ⟨by decide,by decide⟩,?_,by simp⟩
      simp [upperVertices,singlePath,pathLen,value]
  have uniq : ∀c∈X,∀p∈X,∀q∈X,link c p → link c q → p=q := by
    rintro c hc p hp q hq ⟨s,_,pe⟩ ⟨t,_,qe⟩
    exact unique c hc p hp q hq (pe ▸ dvd_mul_left _ _) (qe ▸ dvd_mul_left _ _)
  have paths (v w : Path) (vs : vertices v⊆X) (ws : vertices w⊆X) (dis : Disjoint (vertices v) (vertices w)) :
      min (pathLen v) (pathLen w)≤D := by
    apply second (value v) (value w) (pathLen v) (pathLen w)
    · intro i hi;exact vs (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    · intro i hi;exact ⟨shift v i,positiveShift v i hi,successor v i hi⟩
    · intro i hi;exact ws (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    · intro i hi;exact ⟨shift w i,positiveShift w i hi,successor w i hi⟩
    · exact dis
  obtain ⟨w,sub,lim⟩:=ordinary_width pr uniq hstart paths
  exact ⟨pathLen w,value w,shift w,isPrime w,positiveShift w,successor w,sub,lim⟩

/-- The reciprocal product of the distinct prime-power components equals two. -/
theorem componentAbundance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let C:=n.primeFactors.image (fun p => p^n.factorization p)
    (∀q∈C,0<q) ∧ (∏q∈C,(1+(q:ℝ)⁻¹))=2 ∧ (∏q∈C,q)=n := by
  let C:=n.primeFactors.image (fun p => p^n.factorization p)
  have n0:=h.2.ne'
  have ie : Set.InjOn (fun p => p^n.factorization p) n.primeFactors := by
    intro p hp q hq eq
    have nn {r : ℕ} (hr : r∈n.primeFactors) : n.factorization r≠0 := by
      apply Finsupp.mem_support_iff.mp;rwa [Nat.support_factorization]
    have left:=(Nat.prime_of_mem_primeFactors hp).pow_minFac (nn hp)
    have right:=(Nat.prime_of_mem_primeFactors hq).pow_minFac (nn hq)
    dsimp only at eq
    rw [eq,right] at left
    exact left.symm
  have pp : ∀q∈C,0<q := by
    rintro q h
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have lhs : (∏q∈C,q)=n := by
    dsimp only [C];rw [prod_image ie]
    exact OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self n0
  refine ⟨pp,?_,lhs⟩
  have right : (∏q∈C,(q+1))=2*n := by
    dsimp only [C];rw [prod_image ie]
    simpa only [add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have Cnum : (∏q∈C,((q:ℝ)+1))=2*n := by exact_mod_cast right
  have Cden : (∏q∈C,(q:ℝ))=n := by rw [←Nat.cast_prod,lhs]
  have fac : ∀q∈C,1+(q:ℝ)⁻¹=((q:ℝ)+1)/q := by
    intro q hq
    have nz : (q:ℝ)≠0 := by exact_mod_cast (pp q hq).ne'
    field_simp
  change (∏q∈C,(1+(q:ℝ)⁻¹))=2
  rw [prod_congr rfl fac,prod_div_distrib,Cnum,Cden]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast n0)

/-- A simple odd component has at most one supplier among the simple vertices. -/
theorem distinctSuppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {X : Finset ℕ}
    (simple : ∀p∈X, p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) :
    ∀c∈X,∀p∈X,∀q∈X,c∣p+1 → c∣q+1 → p=q := by
  intro c hc p hp q hq dvp dvq
  by_contra ne
  obtain ⟨cm,c2,ce⟩:=simple c hc
  obtain ⟨pm,_,pe⟩:=simple p hp
  obtain ⟨qm,_,qe⟩:=simple q hq
  have cp:=Nat.prime_of_mem_primeFactors cm
  let f:=fun p : ℕ => (1+p^n.factorization p).factorization c
  have order : (∑p∈n.primeFactors,f p)=1 := by
    dsimp only [f]
    rw [←Nat.factorization_prod_apply (fun p _ => by positivity),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_apply,if_neg (Ne.symm c2),zero_add,ce]
  have a : 1≤f p := by
    dsimp [f];rw [pe,pow_one,add_comm]
    exact cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dvp
  have b : 1≤f q := by
    dsimp [f];rw [qe,pow_one,add_comm]
    exact cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dvq
  have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by simp [insert_subset_iff,pm,qm]
  have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  simp [ne,order] at le
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1.H1 := by
  classical
  rintro ⟨M,first⟩ second
  obtain ⟨D,paths⟩:=second M
  let eligible : Set ℕ:={n | Erdos1052.IsUnitaryPerfect n ∧
    (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧ padicValNat 2 n%16=8 ∧
    Even (n.factorization 257) ∧ 5∣n}
  let m:=(D+1)*(M+1)+1+2
  have finite : eligible.Finite := by
    refine ((finiteOnePathSupports m 2 1 (by decide) (by decide)).image
      (fun C => ∏p∈C,p)).subset ?_
    rintro n ⟨hn,rep,dy,ev,five⟩
    let C:=n.primeFactors.image (fun p => p^n.factorization p)
    let X:=(n.primeFactors.erase 2).erase 257
    obtain ⟨_,one⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
    have xp : ∀p∈X,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
      intro p h
      obtain ⟨p257,rest⟩:=mem_erase.mp h
      obtain ⟨p2,pm⟩:=mem_erase.mp rest
      exact ⟨pm,p2,one p pm p2 p257⟩
    have xc : X⊆C := by
      intro p h
      exact mem_image.mpr ⟨p,(xp p h).1,by simp [(xp p h).2.2]⟩
    have exc : (C\X).card≤2 := by
      have sub : C\X⊆{2^n.factorization 2,257^n.factorization 257} := by
        intro p h
        obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp h
        obtain ⟨q,hq,rfl⟩:=mem_image.mp mem
        by_cases b : q=2
        · simp [b]
        by_cases z : q=257
        · simp [z]
        have qx : q∈X := mem_erase.mpr ⟨z,mem_erase.mpr ⟨b,hq⟩⟩
        exact (out (by simpa [(xp q qx).2.2] using qx)).elim
      exact (card_le_card sub).trans (card_le_two)
    have count:=first n hn rep dy ev five
    have short:=paths n hn rep dy ev five count
    have pr : ∀p∈X,p.Prime ∧ Odd p := fun p h => ⟨Nat.prime_of_mem_primeFactors (xp p h).1,
      (Nat.prime_of_mem_primeFactors (xp p h).1).odd_of_ne_two (xp p h).2.1⟩
    obtain ⟨r,p,s,prime,shift,edge,sub,size⟩:=coverFromStarts pr (distinctSuppliers hn xp) count short
    let U:=(range r).image (fun i => p (i+1))
    have cover : C\U⊆(X\U)∪(C\X) := by
      intro q h
      obtain ⟨qm,no⟩:=Finset.mem_sdiff.mp h
      by_cases inX : q∈X
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨inX,no⟩)
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨qm,inX⟩)
    have total : (C\U).card ≤ m := (card_le_card cover).trans
      ((card_union_le _ _).trans (Nat.add_le_add size exc))
    obtain ⟨pos,ab,prod⟩:=componentAbundance hn
    exact ⟨C,⟨pos,by simpa using ab,r,p,s,prime,shift,edge,sub.trans xc,total⟩,prod⟩
  refine ⟨finite.toFinset.sup (padicValNat 2),?_⟩
  intro n hn rep dy ev five
  exact le_sup (f:=padicValNat 2) (finite.mem_toFinset.mpr ⟨hn,rep,dy,ev,five⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R3
