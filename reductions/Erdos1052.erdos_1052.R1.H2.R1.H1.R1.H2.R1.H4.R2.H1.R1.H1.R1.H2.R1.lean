import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1

/-!
# Mersenne leaves and simultaneous prime paths in the normalized dyadic source

For fixed odd N and denominator 2^t (t>0), the dyadic exponent a is bounded
whenever all but a bounded number of simple primes lie on one ordinary path.
The primes and the length of that path may vary without any bound.
The first residual problem controls the number of Mersenne leaves. Once
that number is bounded, the second controls the shorter of two disjoint paths.

Write p(i+1)+1=2^s(i)*p(i) on a path, S(i) for the cumulative exponents
and L=p(r)/2^S(r). Telescoping gives 0≤p(i)−2^S(i)L≤1. If L were very
close to A/B for even A and odd B, the initial remainders
d(i)=B*p(i)−A*2^S(i) would be positive odd integers at most B. The pair
(d(i),p(i) modulo p(0)) determines its predecessor, since s(i−1) is the
exact dyadic valuation of d(i)+B. Repetition would make p(0) divide a
strictly larger prime. This rules out approximation past a finite,
explicit threshold. Consequently, no rational with odd numerator and
even denominator belongs to the closure of single-path abundance factors.
Finite products of off-path odd prime factors have compact closure with
only odd-denominator rationals. The dyadic source equation approaches
N/2^t as a grows, giving the required boundedness.

The normalized source equation is RGerhardt-Pressmind's reduction #45660.
Bounded product arguments occur in Subbarao and Warren, Canad. Math. Bull.
9 (1966), 147–153, and in @adammcarter's first registered reduction of
Erdős 1052. The functional-graph tracing argument adapts the registered
terminal_cover lemma. CurioSAI Lab, @parton69, Codex, gpt-6.2-astra.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1
open Filter Topology Finset
open scoped Pointwise
def H1 : Prop :=
  ∀j : ℕ, ∃ M : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    (let t := (257^j).log2
     a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
     (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
       (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
       (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
     (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) →
    (X.filter (fun p => p+1=2^((p+1).factorization 2))).card ≤ M

def H2 : Prop :=
  ∀ j M : ℕ, ∃ D : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    (let t := (257^j).log2
     a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
     (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
       (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
       (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
     (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) →
    (X.filter (fun p => p+1=2^((p+1).factorization 2))).card ≤ M →
    ∀ (v w : ℕ→ℕ) (r u : ℕ),
      (∀i≤r,v i∈X) → (∀i<r,∃s : ℕ,0<s ∧ v (i+1)+1=2^s*v i) →
      (∀i≤u,w i∈X) → (∀i<u,∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) →
      Disjoint ((Finset.range (r+1)).image v) ((Finset.range (u+1)).image w) → min r u≤D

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


/- An unbounded dyadic exponent requires unboundedly many primes outside every single ordinary path. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem dyadicSinglePathBound (m N t : ℕ) (oddN : Odd N) (positive : 0<t) :
    ∃ A : ℕ, ∀ (a : ℕ) (X : Finset ℕ) (r : ℕ) (p s : ℕ→ℕ),
      t≤a → (∀q∈X,q.Prime ∧ q≠2) →
      (∀i≤r,(p i).Prime ∧ Odd (p i)) → (∀i<r,0<s i) →
      (∀i<r,p (i+1)+1=2^(s i)*p i) →
      ((range r).image (fun i => p (i+1)))⊆X →
      (X \ (range r).image (fun i => p (i+1))).card ≤ m →
      (2^a+1)*(∏q∈X,(q+1))=2^(a-t)*N*(∏q∈X,q) → a≤A := by
  classical
  let atom (z p : ℕ) : ℝ :=
    if p.Prime ∧ p ≠ z then 1+(p:ℝ)⁻¹ else 1
  let atoms (z : ℕ) : Set ℝ := insert 1 (Set.range (atom z))
  have atom_limit (z : ℕ) : Tendsto (atom z) atTop (𝓝 1) := by
    have hi : Tendsto (fun p : ℕ => (1:ℝ)+(p:ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    · intro p
      unfold atom
      split <;> simp [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    · intro p
      unfold atom
      split <;> simp [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have compact_masses (z k : ℕ) : IsCompact (atoms z^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact ih.mul (atom_limit z).isCompact_insert_range
  have atom_ratio {z : ℕ} (hz : z.Prime) {x : ℝ} (hx : x∈atoms z) :
      ∃ a b : ℕ, ¬z∣b ∧ x*b=a := by
    rcases hx with h|⟨p,rfl⟩
    · exact ⟨1,1,hz.not_dvd_one,by simp [h]⟩
    · unfold atom
      split
      next hp =>
        have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        exact ⟨p+1,p,fun d => hp.2 ((Nat.prime_dvd_prime_iff_eq hz hp.1).mp d).symm,
          by push_cast; field_simp⟩
      next => exact ⟨1,1,hz.not_dvd_one,by simp⟩
  have product_ratio {z : ℕ} (hz : z.Prime) (k : ℕ) {x : ℝ} (hx : x∈atoms z^k) :
      ∃ a b : ℕ, ¬z∣b ∧ x*b=a := by
    induction k generalizing x with
    | zero =>
      have h : x=1 := by simpa using hx
      exact ⟨1,1,hz.not_dvd_one,by simp [h]⟩
    | succ k ih =>
      rw [pow_succ] at hx
      obtain ⟨u,hu,v,hv,rfl⟩:=hx
      obtain ⟨a,b,hb,h₁⟩:=ih hu
      obtain ⟨c,d,hd,h₂⟩:=atom_ratio hz hv
      refine ⟨a*c,b*d,fun h => (hz.dvd_mul.mp h).elim hb hd,?_⟩
      push_cast
      linear_combination (v*d)*h₁ + a*h₂
  have finite_mass_mem {z : ℕ} (P : Finset ℕ)
      (hp : ∀p∈P,p.Prime ∧ p≠z) :
      (∏p∈P, (1+(p:ℝ)⁻¹))∈atoms z^P.card := by
    classical
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      rw [Finset.prod_insert hpS,Finset.card_insert_of_notMem hpS,pow_succ']
      exact Set.mul_mem_mul (Set.mem_insert_of_mem _ ⟨p,by simp [atom,(hp p (by simp)).1,(hp p (by simp)).2]⟩)
        (ih fun q h => hp q (Finset.mem_insert_of_mem h))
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
  have compact_pathMasses : IsCompact pathMasses := by
    apply isCompact_Icc.of_isClosed_subset isClosed_closure (s:=Set.Icc (1:ℝ) 2)
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨w,rfl⟩
    have h:=((isPrime w) 0 (Nat.zero_le _)).1.two_le
    have lower : 1≤((value w) 0:ℝ)-1 := by
      have h2 : (2:ℝ)≤(value w) 0 := by exact_mod_cast h
      linarith
    have inv:=(div_le_one (by linarith : 0<((value w) 0:ℝ)-1)).mpr lower
    exact ⟨(weight_bounds w).1,by linarith [(weight_bounds w).2]⟩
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
  have odd_products_excluded (m : ℕ) {N D : ℕ} (hN : Odd N) (hD : Even D) (Dpos : 0<D) :
      (N:ℝ)/D ∉ atoms 2^m*pathMasses := by
    rintro ⟨x,xm,y,ym,eq⟩
    obtain ⟨a,b,bd,rep⟩:=product_ratio Nat.prime_two m xm
    have bOdd : Odd b := by
      obtain ⟨v,hv⟩ | ⟨v,hv⟩ := Nat.even_or_odd b
      · exact (bd ⟨v,by omega⟩).elim
      · exact ⟨v,hv⟩
    have np : 0<N := by obtain ⟨u,hu⟩:=hN;omega
    have bp : 0<b := by obtain ⟨u,hu⟩:=bOdd;omega
    have dy : (0:ℝ)<D := by exact_mod_cast Dpos
    have cc := (eq_div_iff dy.ne').mp eq
    have balance : y*((D*a:ℕ):ℝ)=((N*b:ℕ):ℝ) := by
      push_cast;linear_combination (b:ℝ)*cc - y*D*rep
    have dp : 0<D*a := by
      by_contra! bad
      have empty : D*a=0 := by omega
      rw [empty,Nat.cast_zero,mul_zero] at balance
      have pos : (0:ℝ)<((N*b:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos np bp
      linarith
    have eqy : y=((N*b:ℕ):ℝ)/((D*a:ℕ):ℝ) := (eq_div_iff (by exact_mod_cast dp.ne')).mpr balance
    exact odds_excluded (hN.mul bOdd) (hD.mul_right a) dp (eqy ▸ ym)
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
  have real_mass_eq {a t N : ℕ} {X : Finset ℕ} (ht : t≤a) (xp : ∀p∈X,p.Prime)
      (balance : (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*N*(∏p∈X,p)) :
      abundance X = ((N:ℝ)/2^t)/(1+(2:ℝ)⁻¹^a) := by
    have cast:=congrArg (Nat.cast : ℕ→ℝ) balance
    push_cast at cast
    have dec : (2:ℝ)^t*2^(a-t)=2^a := by rw [←pow_add,show t+(a-t)=a by omega]
    have hn (p : ℕ) (hp : p∈X) : 1+(p:ℝ)⁻¹=((p:ℝ)+1)/p := by
      have p0 : (p:ℝ)≠0 := by exact_mod_cast (xp p hp).ne_zero
      field_simp
    have np : (∏p∈X,(p:ℝ))≠0 := prod_ne_zero_iff.mpr fun p m => by exact_mod_cast (xp p m).ne_zero
    unfold abundance
    rw [prod_congr rfl hn,prod_div_distrib,inv_pow]
    field_simp
    linear_combination (2:ℝ)^t*cast+((N:ℝ)*(∏p∈X,(p:ℝ)))*dec
  have dyadic_path_complement_bound (m N t : ℕ) (hN : Odd N) (ht : 0<t) :
      ∃ A : ℕ, ∀ (a : ℕ) (X : Finset ℕ) (w : Path),
        t≤a → (∀p∈X,p.Prime ∧ p≠2) → (upperVertices w)⊆X → (X\(upperVertices w)).card ≤ m →
        (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*N*(∏p∈X,p) → a≤A := by
    have cl:= (compact_masses 2 m).mul compact_pathMasses
    have outside := odd_products_excluded m hN (show Even (2^t) from
      even_iff_two_dvd.mpr (dvd_pow_self 2 ht.ne')) (by positivity)
    push_cast at outside
    have decay : Tendsto (fun a : ℕ => ((2:ℝ)⁻¹)^a) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have limit : Tendsto (fun a : ℕ => ((N:ℝ)/2^t)/(1+(2:ℝ)⁻¹^a)) atTop (𝓝 ((N:ℝ)/2^t)) := by
      simpa [Pi.div_def,Pi.add_def] using (tendsto_const_nhds (x:=((N:ℝ)/2^t))).div
        ((tendsto_const_nhds (x:=(1:ℝ))).add decay) (by norm_num)
    obtain ⟨A,large⟩:=eventually_atTop.mp (limit.eventually (cl.isClosed.isOpen_compl.mem_nhds outside))
    refine ⟨A,fun a X w ta prop sub size bal => ?_⟩
    by_contra! big
    have mem:=finite_mass_mem (z:=2) (X\(upperVertices w))
      (fun p m => prop p (Finset.mem_sdiff.mp m).1)
    have first:=Set.pow_subset_pow_right (Set.mem_insert 1 (Set.range (atom 2)) :
      1∈atoms 2) size mem
    have second : (pathWeight w)∈pathMasses := subset_closure ⟨w,rfl⟩
    have prod:=Set.mul_mem_mul first second
    rw [←(upper_abundance w)] at prod
    change abundance (X\(upperVertices w))*abundance (upperVertices w)∈_ at prod
    have h : abundance (X\(upperVertices w))*abundance (upperVertices w)=abundance X :=
      Finset.prod_sdiff sub
    rw [h,real_mass_eq ta (fun p hp => (prop p hp).1) bal] at prod
    exact large a big.le prod
  obtain ⟨A,bound⟩:=dyadic_path_complement_bound m N t oddN positive
  refine ⟨A,fun a X r p s ta xp pr positive edge sub count bal => ?_⟩
  let w : Path := ⟨(r,p,s),pr,positive,edge⟩
  exact bound a X w ta xp sub count bal

/- Mersenne leaves and pairs of disjoint long paths control the size of the complement of one path. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem singlePathCover {X : Finset ℕ} {U z j i M D : ℕ} (hz : z.Prime) (z2 : z≠2)
    (Upos : 0<U) (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠z)
    (balance : U*(∏p∈X,(p+1))=2^i*z^j*(∏p∈X,p))
    (countM : (X.filter (fun p => p+1=2^((p+1).factorization 2))).card ≤ M)
    (second : ∀ (v w : ℕ→ℕ) (r u : ℕ),
      (∀i≤r,v i∈X) → (∀i<r,∃s : ℕ,0<s ∧ v (i+1)+1=2^s*v i) →
      (∀i≤u,w i∈X) → (∀i<u,∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) →
      Disjoint ((range (r+1)).image v) ((range (u+1)).image w) → min r u≤D) :
    ∃ (r : ℕ) (p s : ℕ→ℕ), (∀i≤r,(p i).Prime ∧ Odd (p i)) ∧
      (∀i<r,0<s i) ∧ (∀i<r,p (i+1)+1=2^(s i)*p i) ∧
      ((range r).image (fun i => p (i+1)))⊆X ∧
      (X \ (range r).image (fun i => p (i+1))).card ≤ (D+1)*(2*M+3*j+1)+1 := by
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
  let children (X : Finset ℕ) (p : ℕ) := X.filter fun c => c∣p+1
  let mersenne (X : Finset ℕ) : Finset ℕ := X.filter fun p => p+1=2^((p+1).factorization 2)
  let SimpleSource (X : Finset ℕ) (z j : ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ p≠2 ∧ p≠z) ∧
    (∀c,c.Prime → c≠2 → c≠z → ∀p∈X,c∣p+1 → c∈X) ∧
    (∀c∈X,∀p∈X,∀q∈X,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c∈X,∀p∈X,¬c*c∣p+1) ∧
    (X.filter (fun p => z∣p+1)).card≤j
  have source_order {X : Finset ℕ} {z j U i : ℕ} (hz : z.Prime) (Upos : 0<U)
      (hp : ∀p∈X,p.Prime) (h : U*(∏p∈X,(p+1))=2^i*z^j*(∏p∈X,p)) (c : ℕ) :
      (∑p∈X,(p+1).factorization c) ≤ (if 2=c then i else 0)+(if z=c then j else 0)+(if c∈X then 1 else 0) := by
    have f:=congrArg (fun u : ℕ => u.factorization c) h
    have p0 : (∏p∈X,p)≠0 := prod_ne_zero_iff.mpr (fun p m => (hp p m).ne_zero)
    have p1 : (∏p∈X,(p+1))≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
    have root : (∏p∈X,p).factorization c=if c∈X then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun p m => (hp p m).ne_zero)]
      calc
        _ = ∑p∈X,(if p=c then 1 else 0) := sum_congr rfl (fun p m => by simp [(hp p m).factorization,Finsupp.single_apply])
        _ = _ := by simp
    rw [Nat.factorization_mul Upos.ne' p1,Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero _ hz.ne_zero)) p0,
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hz.ne_zero),Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      root,Nat.prime_two.factorization_pow,hz.factorization_pow,
      Nat.factorization_prod_apply (g:=fun p : ℕ => p+1) (S:=X) (fun p _ => Nat.succ_ne_zero _)] at f
    simp only [Finsupp.single_apply] at f
    omega
  have simple_source {X : Finset ℕ} {z j U i : ℕ} (hz : z.Prime) (hz2 : z≠2) (Upos : 0<U)
      (prop : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠z)
      (h : U*(∏p∈X,(p+1))=2^i*z^j*(∏p∈X,p)) : SimpleSource X z j := by
    classical
    have ord:=source_order hz Upos (fun p m => (prop p m).1) h
    have one (c : ℕ) (c2 : c≠2) (cz : c≠z) :
        (∑p∈X,(p+1).factorization c) ≤ if c∈X then 1 else 0 := by
      simpa [Ne.symm c2,Ne.symm cz] using ord c
    have contribution (c p : ℕ) (cp : c.Prime) (dv : c∣p+1) : 1 ≤ (p+1).factorization c :=
      cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    refine ⟨prop,?_,?_,?_,?_⟩
    · intro c cp c2 cz p mp dv
      by_contra miss
      have oc:=one c c2 cz
      simp only [if_neg miss] at oc
      have le:=single_le_sum (f:=fun p : ℕ => (p+1).factorization c) (fun _ _ => Nat.zero_le _) mp
      have non:=contribution c p cp dv
      omega
    · intro c mc p mp q mq cp cq
      by_contra neq
      have sm:=one c (prop c mc).2.1 (prop c mc).2.2
      simp [mc] at sm
      have sub : ({p,q}:Finset ℕ)⊆X := by simp [insert_subset_iff,mp,mq]
      have s:=sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => (v+1).factorization c) sub (fun _ _ _ => Nat.zero_le _)
      simp [neq] at s
      have a:=contribution c p (prop c mc).1 cp
      have b:=contribution c q (prop c mc).1 cq
      omega
    · intro c mc p mp div
      have sm:=one c (prop c mc).2.1 (prop c mc).2.2
      simp [mc] at sm
      have atLeastTwo : 2 ≤ (p+1).factorization c := ((prop c mc).1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp
        (by simpa [pow_two] using div)
      have le:=single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) mp
      omega
    · have nz : z∉X := fun m => (prop z m).2.2 rfl
      have zcap:=ord z
      simp [Ne.symm hz2,nz] at zcap
      calc
        _ = ∑p∈X,(if z∣p+1 then 1 else 0) := by simp
        _  ≤  _ := sum_le_sum fun p m => by split_ifs with d; exact contribution z p hz d;exact Nat.zero_le _
        _  ≤  _ := zcap
  have distinct_supplier {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      ∀p∈X,∀q∈X,∀u∈X,link p q → link p u → q=u := by
    rintro p hp q hq u hu ⟨s,_,qs⟩ ⟨t,_,us⟩
    exact C.2.2.1 p hp q hq u hu (qs ▸ dvd_mul_left _ _) (us ▸ dvd_mul_left _ _)
  have power_two {v : ℕ} (h0 : v≠0) (only : ∀p,p.Prime → p∣v → p=2) :
      ∃s : ℕ, v=2^s := by
    obtain ⟨s,m,nd,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd h0 2 (by decide)
    have m1 : m=1 := by
      by_contra notone
      obtain ⟨p,pr,d⟩:=Nat.exists_prime_and_dvd notone
      have x:=only p pr (d.trans (eq ▸ dvd_mul_left _ _))
      exact nd (x ▸ d)
    exact ⟨s,by simpa [m1] using eq⟩
  let leaves (X : Finset ℕ) := X.filter fun q => (children X q).card=0
  let branches (X : Finset ℕ) := X.filter fun q => 2 ≤ (children X q).card
  have branch_count {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      (branches X).card ≤ (leaves X).card := by
    classical
    have disjoint : (X:Set ℕ).PairwiseDisjoint (children X) := by
      intro p mp q mq ne
      apply disjoint_left.mpr
      intro c cp cq
      obtain ⟨mc,dp⟩:=mem_filter.mp cp
      exact ne (C.2.2.1 c mc p mp q mq dp (mem_filter.mp cq).2)
    have sub : X.biUnion (children X)⊆X := by
      rintro c m
      obtain ⟨p,_,mem⟩:=mem_biUnion.mp m
      exact (mem_filter.mp mem).1
    have children_le := card_le_card sub
    rw [card_biUnion disjoint] at children_le
    have lower : X.card+(branches X).card ≤ (∑p∈X,(children X p).card)+(leaves X).card := by
      calc
        _ = ∑p∈X,(1+(if 2 ≤ (children X p).card then 1 else 0)) := by simp [branches,sum_add_distrib]
        _  ≤  ∑p∈X,((children X p).card+(if (children X p).card=0 then 1 else 0)) := by
          apply sum_le_sum
          intro p _
          split_ifs <;> omega
        _ = _ := by simp [leaves,sum_add_distrib]
    omega
  have mersenne_starts {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      (starts X).card ≤ 2*(mersenne X).card+3*j := by
    classical
    let charged:=X.filter fun p => z∣p+1
    have charge_budget : charged.card ≤ j := C.2.2.2.2
    have uncharged (p : ℕ) (hp : p∈X) (no : p∉charged) : ¬z∣p+1 :=
      fun d => no (mem_filter.mpr ⟨hp,d⟩)
    have leaf_cover : leaves X⊆mersenne X ∪ charged := by
      intro p m
      obtain ⟨hp,zero⟩:=mem_filter.mp m
      by_cases ch : p∈charged
      · exact mem_union_right _ ch
      have dz:=uncharged p hp ch
      obtain ⟨s,ds⟩:=power_two (Nat.succ_ne_zero p) (by
        intro q hq dv
        by_contra q2
        have qz : q≠z := fun e => dz (e ▸ dv)
        have mq:=C.2.1 q hq q2 qz p hp dv
        have pos:=card_pos.mpr (show (children X p).Nonempty from ⟨q,mem_filter.mpr ⟨mq,dv⟩⟩)
        omega)
      apply mem_union_left _ (mem_filter.mpr ⟨hp,?_⟩)
      change p+1=2^s at ds
      rw [ds,Nat.prime_two.factorization_pow]
      simp
    have singular {p : ℕ} (hp : p∈X) (dz : ¬z∣p+1) (one : (children X p).card=1) :
        ∃ c∈X,link c p := by
      obtain ⟨c,cs⟩:=card_eq_one.mp one
      obtain ⟨hc,div⟩:=mem_filter.mp (show c∈children X p by simp [cs])
      obtain ⟨v,eq⟩:=div
      have v0 : v≠0 := by rintro rfl;simp at eq
      obtain ⟨s,vs⟩:=power_two v0 (by
        intro q hq d
        by_contra q2
        have dv : q∣p+1 := d.trans (eq ▸ dvd_mul_left _ _)
        have qz : q≠z := fun e => dz (e ▸ dv)
        have mq:=C.2.1 q hq q2 qz p hp dv
        have inc : q∈children X p := mem_filter.mpr ⟨mq,dv⟩
        have same : q=c := by simpa [cs] using inc
        subst q
        obtain ⟨u,ue⟩:=d
        exact C.2.2.2.1 c hc p hp ⟨u,by rw [eq,ue];ring⟩)
      have form : p+1=2^s*c := by rw [eq,vs,mul_comm]
      have pos : 0<s := by
        by_contra! sz
        have eq1 : p+1=c := by simpa [show s=0 by omega] using form
        obtain ⟨v,hv⟩:=(C.1 p hp).1.odd_of_ne_two (C.1 p hp).2.1
        obtain ⟨u,hu⟩:=(C.1 c hc).1.odd_of_ne_two (C.1 c hc).2.1
        omega
      exact ⟨c,hc,s,pos,form⟩
    have all : starts X⊆(leaves X∪branches X)∪charged := by
      intro p h
      obtain ⟨hp,none⟩:=mem_starts.mp h
      by_cases ch : p∈charged
      · exact mem_union_right _ ch
      apply mem_union_left
      by_cases zero : (children X p).card=0
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,zero⟩)
      by_cases big : 2 ≤ (children X p).card
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,big⟩)
      obtain ⟨c,hc,hd⟩:=singular hp (uncharged p hp ch) (by omega)
      exact (none c hc hd).elim
    have leaf:=(card_le_card leaf_cover).trans (card_union_le _ _)
    have br:=branch_count C
    have count:=(card_le_card all).trans (card_union_le _ _)
    have add:=card_union_le (leaves X) (branches X)
    omega
  have C:=simple_source hz z2 Upos xp balance
  have mb : (mersenne X).card ≤ M := countM
  have width : (starts X).card≤2*M+3*j := (mersenne_starts C).trans (by omega)
  have pr (p : ℕ) (hp : p∈X) : p.Prime ∧ Odd p := ⟨(xp p hp).1,(xp p hp).1.odd_of_ne_two (xp p hp).2.1⟩
  have paths (v w : Path) (vs : vertices v⊆X) (ws : vertices w⊆X) (dis : Disjoint (vertices v) (vertices w)) :
      min (pathLen v) (pathLen w)≤D := by
    apply second (value v) (value w) (pathLen v) (pathLen w)
    · intro i hi;exact vs (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    · intro i hi;exact ⟨shift v i,positiveShift v i hi,successor v i hi⟩
    · intro i hi;exact ws (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    · intro i hi;exact ⟨shift w i,positiveShift w i hi,successor w i hi⟩
    · exact dis
  obtain ⟨w,sub,lim⟩:=ordinary_width pr (distinct_supplier C) width paths
  exact ⟨pathLen w,value w,shift w,isPrime w,positiveShift w,successor w,sub,lim⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.H2 := by
  let Eligible (j a : ℕ) (X : Finset ℕ) : Prop :=
    let t := (257^j).log2
    a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
    (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
      (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
    (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)
  intro leaves_bound second_bound j
  by_cases zero : j=0
  · subst j
    refine ⟨0,fun a X _ _ xp _ dx => ?_⟩
    have impossible:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.strict_source
      (fun p h => (xp p h).1.pos) dx
    simp [show Nat.log2 1=0 by decide] at impossible
  have pos : 0<(257^j).log2 := by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_pos (by decide)
    calc 2≤257^1 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (show 1≤j by omega)
  obtain ⟨M,mBound⟩:=leaves_bound j
  obtain ⟨D,dBound⟩:=second_bound j M
  let m := (D+1)*(2*M+3*j+1)+1
  obtain ⟨A,finish⟩:=dyadicSinglePathBound m (257^j) _ ((by decide : Odd 257).pow) pos
  refine ⟨A,fun a X ha ta xp companion dx => ?_⟩
  have good : Eligible j a X := ⟨ha,ta,xp,companion,dx⟩
  have mb:=mBound a X good
  have terms:=singlePathCover (by norm_num : Nat.Prime 257) (by decide) (Nat.succ_pos _)
    xp dx mb (dBound a X good mb)
  obtain ⟨r,p,s,pr,positive,edge,sub,count⟩:=terms
  exact finish a X r p s ta (fun q h => ⟨(xp q h).1,(xp q h).2.1⟩) pr positive edge sub count dx

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1
