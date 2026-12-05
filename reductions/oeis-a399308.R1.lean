import OMAStatements.S_oeis_a399308

/-!
The proof replaces Lucas digit operations on multiples of five by an exact
integer map. The resolved H4 step verifies all scaled inputs through 262144
and classifies all returns of fewer than 1618 moves. Every run of eight
successive doublings encounters the image of the shift. The two remaining
questions concern boundedness and cycles of the accelerated integer map.
-/
namespace OMA.R_oeis_a399308_R1
open OMA.S_oeis_a399308 Finset Real
open scoped goldenRatio

private theorem binet (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas,goldenRatio_add_goldenConj]
  | more k hk hs =>
    rw [lucas,Nat.cast_add,hs,hk,pow_succ' _ (k+1),pow_succ' _ (k+1)]
    have a := congrArg (fun z : ℝ => z*φ^k) goldenRatio_sq
    have b := congrArg (fun z : ℝ => z*ψ^k) goldenConj_sq
    simp only [pow_succ] at *
    linarith only [a,b]

namespace Period
private theorem separation {d u : ℕ} (pos : 0<d+u) :
    1≤|φ^d-(2:ℝ)^u| *(1+2^u) := by
  have unit : |ψ|<1 := (abs_lt.mpr ⟨neg_one_lt_goldenConj,by linarith [goldenConj_neg]⟩)
  have pow_le : |ψ^d|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) unit.le
  have tp : (1:ℝ)≤2^u := one_le_pow₀ (by norm_num)
  have nzp : φ^d≠(2:ℝ)^u := by
    rcases d with _|d
    · simp only [pow_zero]
      exact ne_of_lt (one_lt_pow₀ (by norm_num) (by omega : u≠0))
    · intro eq
      let j : ℤ := (lucas (d+1):ℤ)-(2:ℤ)^u
      have hj : (j:ℝ)=ψ^(d+1) := by push_cast [j]; linarith only [binet (d+1),eq]
      have small : |(j:ℝ)|<1 := by rw [hj,abs_pow];exact pow_lt_one₀ (abs_nonneg _) unit (by omega)
      have iz : |j|<1 := by exact_mod_cast small
      have zero : j=0 := by have := abs_lt.mp iz;omega
      rw [zero,Int.cast_zero] at hj
      exact (pow_ne_zero _ goldenConj_ne_zero) hj.symm
  have nzq : ψ^d≠(2:ℝ)^u := by
    rcases d with _|d
    · simpa using nzp
    · have small : |ψ^(d+1)|<1 := by rw [abs_pow];exact pow_lt_one₀ (abs_nonneg _) unit (by omega)
      linarith [le_abs_self (ψ^(d+1))]
  let z : ℤ := (-1:ℤ)^d-(2:ℤ)^u*(lucas d:ℤ)+((2:ℤ)^u)^2
  have hz : (z:ℝ)=(φ^d-2^u)*(ψ^d-2^u) := by
    push_cast [z]
    rw [binet,←goldenConj_mul_goldenRatio,mul_pow]
    ring
  have zn : z≠0 := by intro e;rw [e,Int.cast_zero] at hz;exact (mul_ne_zero (sub_ne_zero.mpr nzp) (sub_ne_zero.mpr nzq)) hz.symm
  have zl : (1:ℤ)≤|z| := by have := abs_pos.mpr zn;omega
  have real : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast zl
  rw [hz,abs_mul] at real
  apply real.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := abs_sub_le (ψ^d) 0 ((2:ℝ)^u)
  simpa [abs_of_nonneg (by positivity : 0≤(2:ℝ)^u)] using
    (h.trans (by simpa [abs_of_nonneg (by positivity : 0≤(2:ℝ)^u)] using add_le_add_right pow_le ((2:ℝ)^u)))

/-- Finite elementary paths can be composed, and every periodic path has an
explicit upper bound on its starting value. -/
theorem path_bounds : ∃ P : ℕ → ℕ → ℕ → Prop,
    (∀ a, P 0 a a) ∧
    (∀ {n a x}, P n a x → P (n+1) a (2*x)) ∧
    (∀ {n a x y : ℕ}, P n a x → |φ*(y:ℝ)-x|≤1 → P (n+1) a y) ∧
    (∀ {n m a b c}, P n a b → P m b c → P (n+m) a c) ∧
    ∀ (F : ℕ → ℕ), (∀ x, ∃ n : ℕ, 0<n ∧ n≤8 ∧ P n x (F x)) →
      ∀ {p a : ℕ}, 0<p → F^[p] a=a → a≤2^(8*p)*(1+2^(8*p)) := by
  let P (n a b : ℕ) := ∀ Q : ℕ → ℕ → ℕ → Prop, (∀ x, Q 0 x x) →
    (∀ {n a x}, Q n a x → Q (n+1) a (2*x)) →
    (∀ {n a x y : ℕ}, Q n a x → |φ*(y:ℝ)-x|≤1 → Q (n+1) a y) → Q n a b
  have refl (a : ℕ) : P 0 a a := fun Q h _ _ => h a
  have double {n a x : ℕ} (h : P n a x) : P (n+1) a (2*x) :=
    fun Q r d e => d (h Q r @d @e)
  have down {n a x y : ℕ} (h : P n a x) (err : |φ*(y:ℝ)-x|≤1) : P (n+1) a y :=
    fun Q r d e => e (h Q r @d @e) err
  have append {n m a b c : ℕ} (h : P n a b) (g : P m b c) : P (n+m) a c := by
    apply g (fun j x y => P n a x → P (n+j) a y) _ _ _ h
    · intro x seed; exact seed
    · intro j x y ih seed;exact double (ih seed)
    · intro j x y z ih err seed;exact down (ih seed) err
  have error {N a x : ℕ} (path : P N a x) :
      ∃ d u : ℕ,d+u=N ∧ |φ^d*x-(2:ℝ)^u*a|≤2^N := by
    apply path (fun n i j => ∃ d u : ℕ,d+u=n ∧ |φ^d*j-(2:ℝ)^u*i|≤2^n)
    · intro a
      exact ⟨0,0,rfl,by simp⟩
    · intro n a x ih
      obtain ⟨d,u,c,h⟩ := ih
      refine ⟨d,u+1,by omega,?_⟩
      push_cast
      rw [pow_succ,show φ^d*(2*(x:ℝ))-(2:ℝ)^u*2*a=2*(φ^d*x-2^u*a) by ring,abs_mul]
      rw [pow_succ];norm_num;linarith
    · intro n a x y ih e
      obtain ⟨d,u,c,h⟩ := ih
      refine ⟨d+1,u,by omega,?_⟩
      have le : φ^d≤(2:ℝ)^n := (pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_lt_two.le d).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      have w := mul_le_mul_of_nonneg_left e (pow_nonneg goldenRatio_pos.le d)
      have v := abs_add_le (φ^d*(φ*y-x)) (φ^d*x-(2:ℝ)^u*a)
      rw [abs_mul,abs_of_nonneg (pow_nonneg goldenRatio_pos.le d)] at v
      rw [pow_succ,pow_succ (2:ℝ)]
      rw [show φ^d*φ*y-(2:ℝ)^u*a=φ^d*(φ*y-x)+(φ^d*x-2^u*a) by ring]
      linarith

  have bound {n a : ℕ} (hn : 0<n) (path : P n a a) : a≤2^n*(1+2^n) := by
    obtain ⟨d,u,c,h⟩ := error path
    have sep := separation (d:=d) (u:=u) (by omega)
    rw [←sub_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤a from Nat.cast_nonneg a)] at h
    have l := mul_le_mul_of_nonneg_right sep (Nat.cast_nonneg a)
    have r := mul_le_mul_of_nonneg_right h (by positivity : 0≤1+(2:ℝ)^u)
    have ru := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show u≤n by omega)
    have endb := mul_le_mul_of_nonneg_left (add_le_add_left ru 1) (by positivity : 0≤(2:ℝ)^n)
    have value : (a:ℝ)≤(2:ℝ)^n*(1+2^n) := by linarith only [l,r,endb, mul_right_comm |φ^d-2^u| ((a:ℝ)) (1+2^u)]
    exact_mod_cast value
  refine ⟨P,refl,@double,@down,@append,?_⟩
  intro F block p a pp cycle
  have walk (i : ℕ) : ∃ n : ℕ,i≤n ∧ n≤8*i ∧ P n a (F^[i] a) := by
    induction i with
    | zero => exact ⟨0,le_rfl,by decide,refl _⟩
    | succ i ih =>
      obtain ⟨n,lo,hi,path⟩ := ih
      obtain ⟨m,mp,ml,q⟩ := block (F^[i] a)
      rw [Function.iterate_succ_apply']
      exact ⟨n+m,by omega,by omega,append path q⟩
  obtain ⟨n,lo,hi,path⟩ := walk p
  rw [cycle] at path
  have le := Nat.pow_le_pow_right (by decide : 0<2) hi
  exact (bound (by omega) path).trans (Nat.mul_le_mul le (Nat.add_le_add_left le 1))

end Period

private theorem shift_error (S : Finset ℕ) :
    (∑ i ∈ S,(lucas (i+1) : ℝ)) = φ*(∑ i ∈ S,(lucas i : ℝ))-
      √5*(∑ i ∈ S,ψ^i) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [binet,binet,pow_succ,pow_succ,←goldenRatio_sub_goldenConj]
  ring

private theorem digit_range (m : ℕ) (s : ℕ → Bool) :
    -1 < (∑ i ∈ Finset.range m,if s i then ψ^i else 0) ∧
    (∑ i ∈ Finset.range m,if s i then ψ^i else 0) < φ := by
  induction m generalizing s with
  | zero => simp only [Finset.range_zero,Finset.sum_empty];exact ⟨by norm_num,goldenRatio_pos⟩
  | succ m ih =>
    let z := ∑ i ∈ Finset.range m,if s (i+1) then ψ^i else 0
    obtain ⟨lo,hi⟩ := ih (fun i => s (i+1))
    change -1<z at lo
    change z<φ at hi
    have eq : (∑ i ∈ Finset.range m,if s (i+1) then ψ^(i+1) else 0) = ψ*z := by
      dsimp [z];rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all [pow_succ',mul_zero]
    rw [Finset.sum_range_succ',eq]
    have l := mul_lt_mul_of_neg_left hi goldenConj_neg
    have u := mul_lt_mul_of_neg_left lo goldenConj_neg
    rw [goldenConj_mul_goldenRatio] at l
    split <;> simp <;> constructor <;> linarith [goldenRatio_add_goldenConj]

private theorem digit_bounds (S : Finset ℕ) : -1 < (∑ i ∈ S,ψ^i) ∧
    (∑ i ∈ S,ψ^i) < φ := by
  let m := S.sup id+1
  have incl : S ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have filter : (Finset.range m).filter (fun i => i∈S) = S := by ext i;simp;exact fun h => Finset.mem_range.mp (incl h)
  have h := digit_range m (fun i => decide (i∈S))
  simpa only [decide_eq_true_eq,←Finset.sum_filter,filter] using h

private theorem sharp_bounds {S : Finset ℕ} (ban : ¬ (0∈S ∧ 2∈S)) :
    -1 < (∑ i ∈ S,ψ^i) ∧ (∑ i ∈ S,ψ^i) < √5-1 := by
  refine ⟨(digit_bounds S).1,?_⟩
  by_cases z : 0∈S
  · have two : 2∉S := fun h => ban ⟨z,h⟩
    have hi := (digit_bounds (insert 2 S)).2
    rw [Finset.sum_insert two,goldenConj_sq] at hi
    linarith [goldenRatio_sub_goldenConj]
  · have hi := (digit_bounds (insert 0 S)).2
    rw [Finset.sum_insert z,pow_zero] at hi
    linarith [goldenRatio_sub_goldenConj,goldenConj_neg]

private theorem lucas_mod (n : ℕ) : lucas (n+1)%5 = (3*lucas n)%5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (lucas (n+1)+lucas n)%5=(3*lucas (n+1))%5
    omega

private theorem shift_dvd {S : Finset ℕ} {k : ℕ} (sum : ∑ i ∈ S,lucas i=5*k) :
    5 ∣ ∑ i ∈ S,lucas (i+1) := by
  have rel : (∑ i ∈ S,lucas (i+1)) ≡ (∑ i ∈ S,3*lucas i) [MOD 5] :=
    Nat.ModEq.sum fun i _ => lucas_mod i
  rw [←Finset.mul_sum,sum] at rel
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq,Nat.mul_mod] using rel)

private theorem lucas_pos (n : ℕ) : 0<lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k a b => rw [lucas];omega

private theorem lucas_grows (k : ℕ) : k+1 ≤ lucas (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+2 ≤ lucas (k+2) + lucas (k+1)
    have := lucas_pos (k+1)
    omega

private theorem rep_cover (k : ℕ) : ∀ n < lucas (k+3), ∃ S : Finset ℕ,
    IsMinimalLucasRep S n ∧ ∀ i ∈ S,i<k+3 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro n hn
    change n<4 at hn
    interval_cases n
    · exact ⟨∅,by simp [IsMinimalLucasRep],by simp⟩
    · exact ⟨{1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{0},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{2},by unfold IsMinimalLucasRep;decide,by decide⟩
  | one =>
    intro n hn
    change n<7 at hn
    interval_cases n
    · exact ⟨∅,by simp [IsMinimalLucasRep],by simp⟩
    · exact ⟨{1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{0},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{2},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3,1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3,0},by unfold IsMinimalLucasRep;decide,by decide⟩
  | more k h₀ h₁ =>
    intro n hn
    change n < lucas (k+4)+lucas (k+3) at hn
    by_cases small : n<lucas (k+4)
    · obtain ⟨S,rep,bd⟩ := h₁ n small
      exact ⟨S,rep,fun i hi => by have := bd i hi;omega⟩
    obtain ⟨S,rep,bd⟩ := h₀ (n-lucas (k+4)) (by omega)
    let t := k+4
    have fresh : t∉S := fun h => by have := bd t h;dsimp [t] at *;omega
    refine ⟨insert t S,⟨?_,?_,?_⟩,?_⟩
    · intro i hi hnxt
      rcases Finset.mem_insert.mp hi with rfl|old
      · rcases Finset.mem_insert.mp hnxt with eq|sm
        · omega
        · have := bd (t+1) sm;dsimp [t] at *;omega
      · rcases Finset.mem_insert.mp hnxt with eq|sm
        · have := bd i old;dsimp [t] at *;omega
        · exact rep.1 i old sm
    · intro ⟨zero,two⟩
      apply rep.2.1
      have h0 : 0≠t := by dsimp [t];omega
      have h2 : 2≠t := by dsimp [t];omega
      exact ⟨(Finset.mem_insert.mp zero).resolve_left h0,(Finset.mem_insert.mp two).resolve_left h2⟩
    · rw [Finset.sum_insert fresh,rep.2.2]
      dsimp [t];omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · dsimp [t];omega
      · have := bd i h;omega

theorem representation (n : ℕ) : ∃ S, IsMinimalLucasRep S n := by
  obtain ⟨S,rep,_⟩ := rep_cover n n (by have h : n+2 ≤ lucas (n+3) := lucas_grows (n+1);omega)
  exact ⟨S,rep⟩

/-- All accelerated orbits starting above the checked range are bounded. -/
def H1 : Prop :=
  let expand := fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
  let pivot := fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2
  let jump := fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k
  let accelerated := Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k) 8
  ∀ k : ℕ, 262144<k → ∃ B : ℕ, ∀ t : ℕ, accelerated^[t] k ≤ B

/-- Each period now requires only finitely many starting states and finitely many
hitting times. The explicit bound follows from the quadratic conjugate of φ. -/
def H2 : Prop :=
  let expand := fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
  let pivot := fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2
  let jump := fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k
  let accelerated := Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k) 8
  ∀ p a : ℕ, 1618≤8*p → 262144<a → a≤2^(8*p)*(1+2^(8*p)) → accelerated^[p] a=a →
    (133613≤8*p ∨ ∃ i : ℕ,i<8*p ∧ jump^[i] a≤10^9) →
    ∃ t : ℕ, t<8*p ∧ jump^[t] a ≤ 262144

/-- Any ordinary cycle avoiding the first billion scaled inputs takes at least
133613 moves. This statement also applies to a finite closed segment. -/
def H3 : Prop := ∀ (orbit : ℕ → ℕ) (n : ℕ), 0<n → orbit n=orbit 0 →
    (∀ i≤n,10^9≤orbit i) →
    (∀ i<n, orbit (i+1)=2*orbit i ∨ ⌊φ*(orbit (i+1):ℝ)+1/√5⌋₊=orbit i) →
    133613≤n

/-- All scaled starts through 262144, and every periodic point with a
positive period below 1618, reach one of the two specified cycles. -/
def H4 : Prop :=
  let expand := fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
  let pivot := fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2
  let jump := fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k
  ∀ k : ℕ, 0<k → (k≤262144 ∨ ∃ p : ℕ, 0<p ∧ p<1618 ∧ jump^[p] k=k) →
    ∃ t : ℕ, jump^[t] k=1 ∨ jump^[t] k=14

/-- No eight successive doublings are all outside the image of the Lucas shift. -/
theorem shift_encounter (k : ℕ) : ∃ i < 8, ∃ j : ℕ, ⌊φ*(j:ℝ)+1/√5⌋₊=2^i*k := by
  let up := fun j : ℕ => ⌊φ*(j:ℝ)+1/√5⌋₊
  let pivot := fun j : ℕ => ⌊(j:ℝ)/φ⌋₊
  have pivot_eq (j : ℕ) : ⌊(j:ℝ)/φ⌋₊=pivot j := rfl
  let phase := (fun k : ℕ => (k:ℝ)/φ-(pivot k:ℝ))

  have phase_range (k : ℕ) : 0≤phase k ∧ phase k<1 := by
    have hr := (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).mp (pivot_eq k)
    dsimp only [phase]
    constructor <;> linarith

  have phase_double (k : ℕ) :
      phase (2*k)=2*phase k ∨ phase (2*k)=2*phase k-1 := by
    have h := phase_range k
    have g := phase_range (2*k)
    have rel : phase (2*k)=2*phase k + (2*(pivot k:ℝ) - (pivot (2*k):ℝ)) := by
      dsimp only [phase];push_cast;ring
    have lo : (2*pivot k:ℕ) ≤ pivot (2*k) := by
      by_contra! lt
      have cast : (pivot (2*k):ℝ)+1 ≤ 2*(pivot k:ℝ) := by exact_mod_cast lt
      linarith
    have hi : pivot (2*k) ≤ 2*pivot k+1 := by
      by_contra! lt
      have cast : 2*(pivot k:ℝ)+2 ≤ pivot (2*k) := by exact_mod_cast lt
      linarith
    rcases (show pivot (2*k)=2*pivot k ∨ pivot (2*k)=2*pivot k+1 by omega) with e|e
    · left;rw [e] at rel;push_cast at rel;linarith
    · right;rw [e] at rel;push_cast at rel;linarith

  have outside_window {k : ℕ} (no : ¬∃ j,up j=k) :
      27/100 < phase k ∧ phase k < 33/50 := by
    have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have sp := Real.sqrt_nonneg (5:ℝ)
    have f1 : φ < 1.619 := by unfold Real.goldenRatio;nlinarith
    have f0 := goldenRatio_pos
    have cL : 0.447 < 1/(√5:ℝ) := by
      apply (lt_div_iff₀ (by positivity)).mpr;nlinarith
    have cU : 1/(√5:ℝ) < 0.448 := by
      apply (div_lt_iff₀ (by positivity)).mpr;nlinarith
    have h := phase_range k
    have eq : φ*(pivot k:ℝ)=(k:ℝ)-φ*phase k := by
      dsimp only [phase];field_simp [goldenRatio_ne_zero];ring
    have nn (j : ℕ) : 0≤φ*(j:ℝ)+1/√5 := by unfold Real.goldenRatio;positivity
    constructor
    · by_contra! low
      apply no
      refine ⟨pivot k,(Nat.floor_eq_iff (nn _)).mpr ⟨?_,?_⟩⟩
      · have a := mul_le_mul_of_nonneg_left low f0.le
        nlinarith
      · nlinarith [mul_nonneg f0.le h.1]
    · by_contra! high
      apply no
      refine ⟨pivot k+1,(Nat.floor_eq_iff (nn _)).mpr ⟨?_,?_⟩⟩ <;> push_cast
      · nlinarith [mul_nonneg f0.le (sub_nonneg.mpr h.2.le)]
      · have a := mul_le_mul_of_nonneg_left (show 1-phase k ≤ 17/50 by linarith) f0.le
        nlinarith


  by_contra! none
  let u (i : ℕ) := phase (2^i*k)
  have b (i : ℕ) (h : i<8) : 27/100 < u i ∧ u i < 33/50 :=
    outside_window (by rintro ⟨j,hj⟩;exact none i h j hj)
  have step (i : ℕ) : u (i+1)=2*u i ∨ u (i+1)=2*u i-1 := by
    simpa only [u,pow_succ',mul_assoc] using phase_double (2^i*k)
  have paired (i : ℕ) (hi : i+2<8) (high : 1/2 ≤ u i) :
      u (i+2)=4*u i-2 ∧ 1/2 ≤ u (i+2) := by
    have a := b i (by omega)
    have b₁ := b (i+1) (by omega)
    have b₂ := b (i+2) hi
    have t₁ : u (i+1)=2*u i-1 := (step i).resolve_left (by intro e;linarith)
    have t₂ : u (i+2)=2*u (i+1) := (step (i+1)).resolve_right (by intro e;linarith)
    constructor <;> linarith
  have bad (i : ℕ) (hi : i+6<8) (high : 1/2 ≤ u i) : False := by
    obtain ⟨e₁,h₁⟩ := paired i (by omega) high
    obtain ⟨e₂,h₂⟩ := paired (i+2) (by omega) h₁
    obtain ⟨e₃,h₃⟩ := paired (i+4) (by omega) h₂
    have := b i (by omega)
    linarith
  by_cases hi : 1/2 ≤ u 0
  · exact bad 0 (by decide) hi
  · apply bad 1 (by decide)
    have a := b 0 (by decide)
    have b₁ := b 1 (by decide)
    rcases step 0 with e|e <;> change u 1 = _ at e <;> linarith

set_option maxRecDepth 32768 in
private theorem finite_orbits (accelerated : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (acc_iter : ∀ k n, Relation.ReflTransGen R k (accelerated^[n] k))
    (acc_pos : ∀ {k}, 0 < k → ∀ n, 0 < accelerated^[n] k)
    (small_good : ∀ k, 0 < k → k ≤ 262144 → ∃ m, Relation.ReflTransGen R k m ∧
      (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2))
    (bounded : ∀ k : ℕ, 262144<k → ∃ B : ℕ, ∀ t : ℕ, accelerated^[t] k ≤ B)
    (cycles : ∀ a p : ℕ, 262144<a → 0<p → accelerated^[p] a=a →
      ∃ m, Relation.ReflTransGen R a m ∧ (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2)) :
    ∀ k : ℕ, 0<k → ∃ m, Relation.ReflTransGen R k m ∧
      (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2) := by
  intro k pos
  by_cases small : k≤262144
  · exact small_good _ pos small
  obtain ⟨B,bd⟩ := bounded k (by omega)
  let u := fun n : ℕ => accelerated^[n] k
  let s := fun n : ℕ => (⟨u n, Nat.lt_succ_of_le (bd n)⟩ : Fin (B+1))
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite s
  have v : u i=u j := congrArg Fin.val same
  have repeated : ∃ i j, i<j ∧ u i=u j := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,v⟩
    · exact ⟨j,i,l,v.symm⟩
  obtain ⟨i,j,ij,eq⟩ := repeated
  have per : accelerated^[j-i] (u i)=u i := by
    change accelerated^[j-i] (accelerated^[i] k)=_
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel ij.le]
    exact eq.symm
  obtain ⟨m,path,dest⟩ : ∃ m, Relation.ReflTransGen R (u i) m ∧
      (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2) := by
    by_cases h : u i≤262144
    · exact small_good _ (acc_pos pos i) h
    · exact cycles _ _ (by omega) (by omega) per
  exact ⟨m,(acc_iter k i).trans path,dest⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a399308.main := by
  let up := (fun k : ℕ => ⌊φ*(k:ℝ)+1/√5⌋₊)

  have shifted_value {S : Finset ℕ} {k : ℕ} (rep : IsMinimalLucasRep S (5*k)) :
      (∑ i ∈ S,lucas (i+1)) = 5*up k := by
    obtain ⟨j,hj⟩ := shift_dvd rep.2.2
    have err := shift_error S
    have scale : (∑ i ∈ S,(lucas i:ℝ))=5*(k:ℝ) := by exact_mod_cast rep.2.2
    have endval : (∑ i ∈ S,(lucas (i+1):ℝ))=5*(j:ℝ) := by exact_mod_cast hj
    rw [scale,endval] at err
    obtain ⟨lo,hi⟩ := sharp_bounds rep.2.1
    have sq : (√5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
    have pos : 0<(√5:ℝ) := by positivity
    have off : 1/(√5:ℝ)=√5/5 := by apply (div_eq_iff (ne_of_gt pos)).mpr;nlinarith
    have a := mul_lt_mul_of_pos_left lo pos
    have b := mul_lt_mul_of_pos_left hi pos
    have v : up k=j := by
      apply Nat.floor_eq_iff (by unfold goldenRatio;positivity : 0 ≤ φ*(k:ℝ)+1/√5) |>.mpr
      rw [off]
      constructor <;> nlinarith only [a,b,sq,err]
    rw [v,hj]

  let raise := (fun S : Finset ℕ => S.map (⟨Nat.succ,Nat.succ_injective⟩ : ℕ ↪ ℕ))
  have mem_raise (S : Finset ℕ) (i : ℕ) : i+1 ∈ raise S ↔ i∈S := by simp [raise]
  have zero_raise (S : Finset ℕ) : 0 ∉ raise S := by simp [raise]
  have raise_sum (S : Finset ℕ) : ∑ i ∈ raise S,lucas i = ∑ i ∈ S,lucas (i+1) := by simp [raise]
  have lower_sum (S : Finset ℕ) : ∑ i ∈ raise S,lucas (i-1) = ∑ i ∈ S,lucas i := by simp [raise]
  have remove_raise (S : Finset ℕ) : EndsInRemovableZero (raise S) ↔ ¬(0∈S ∧ 2∈S) := by
    change (0∉raise S ∧ ¬(0+1∈raise S ∧ 2+1∈raise S)) ↔ _
    rw [mem_raise,mem_raise]
    simp [zero_raise]
  have adj_raise (S : Finset ℕ) :
      (∀ i ∈ raise S, i+1∉raise S) ↔ ∀ i ∈ S,i+1∉S := by
    constructor
    · intro adj i hi next
      exact adj (i+1) ((mem_raise _ _).mpr hi) ((mem_raise _ _).mpr next)
    · intro adj i hi
      cases i with
      | zero => exact False.elim (zero_raise _ hi)
      | succ i => simpa only [mem_raise] using adj i ((mem_raise _ _).mp hi)

  have step_shift (k : ℕ) : Step (5*up k) (5*k) := by
    obtain ⟨S,rep⟩ := representation (5*k)
    refine ⟨raise S,⟨(adj_raise S).mpr rep.1,fun bad => zero_raise _ bad.1,?_⟩,
      Or.inl ⟨(remove_raise S).mpr rep.2.1,?_⟩⟩
    · rw [raise_sum,shifted_value rep]
    · rw [lower_sum,rep.2.2]

  have exists_raise {S : Finset ℕ} (zero : 0∉S) : ∃ T, raise T=S := by
    refine ⟨S.image (fun i => i-1),?_⟩
    ext i
    cases i with
    | zero => simp [zero,zero_raise]
    | succ i =>
      rw [mem_raise,Finset.mem_image]
      constructor
      · rintro ⟨n,hn,eq⟩
        have nz : n≠0 := fun h => zero (h ▸ hn)
        have same : i+1=n := by omega
        exact same ▸ hn
      · intro hi; exact ⟨i+1,hi,by omega⟩

  have preimage_of_removable {S : Finset ℕ} {k : ℕ}
      (rep : IsMinimalLucasRep S (5*k)) (rem : EndsInRemovableZero S) : ∃ j,up j=k := by
    obtain ⟨T,eq⟩ := exists_raise rem.1
    subst S
    let n := ∑ i ∈ T,lucas i
    have shifted : (∑ i ∈ T,lucas (i+1))=5*k := (raise_sum T).symm.trans rep.2.2
    have rel : (∑ i ∈ T,lucas (i+1)) ≡ (∑ i ∈ T,3*lucas i) [MOD 5] :=
      Nat.ModEq.sum fun i _ => lucas_mod i
    rw [shifted,←Finset.mul_sum] at rel
    change (5*k)%5=(3*n)%5 at rel
    have dv : 5∣n := by omega
    obtain ⟨j,hj⟩ := dv
    have repT : IsMinimalLucasRep T (5*j) := ⟨(adj_raise T).mp rep.1,(remove_raise T).mp rem,hj⟩
    have another := shifted_value repT
    exact ⟨j,by omega⟩

  have step_double {k : ℕ} (no : ¬ ∃ j, up j=k) : Step (5*k) (5*(2*k)) := by
    obtain ⟨S,rep⟩ := representation (5*k)
    exact ⟨S,rep,Or.inr ⟨fun rem => no (preimage_of_removable rep rem),by ring⟩⟩

  let BeattyStep := (fun k j : ℕ => up j=k ∨ (j=2*k ∧ ¬∃ l,up l=k))

  have simulate {a b : ℕ} (path : Relation.ReflTransGen BeattyStep a b) :
      Relation.ReflTransGen Step (5*a) (5*b) := by
    induction path with
    | refl => exact .refl
    | @tail i j _ edge ih =>
      apply ih.tail
      rcases edge with eq|⟨rfl,no⟩
      · simpa only [eq] using step_shift j
      · exact step_double no

  have sufficient (orbit : ∀ k : ℕ, 0<k → ∃ m, Relation.ReflTransGen BeattyStep k m ∧
      (Relation.ReflTransGen BeattyStep 14 m ∨ m=1 ∨ m=2)) : type_of% @OMA.S_oeis_a399308.main := by
    rintro _ pos ⟨k,rfl⟩
    obtain ⟨m,p,q⟩ := orbit k (by omega)
    refine ⟨5*m,simulate p,?_⟩
    rcases q with path|rfl|rfl
    · exact Or.inl (simulate path)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

  let expand := (fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10)
  let pivot := (fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2)
  let jump := (fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k)

  have radical (k : ℕ) : √((5*k^2 : ℕ):ℝ)=√5*(k:ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (Nat.cast_nonneg _)]

  have expand_eq (k : ℕ) : up k=expand k := by
    have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have inv : 1/(√5:ℝ)=√5/5 := by apply (div_eq_iff (by positivity)).mpr;nlinarith
    have e : φ*(k:ℝ)+1/√5 = (√((5*(5*k+2)^2 : ℕ):ℝ)+((5*k:ℕ):ℝ))/(10:ℕ) := by
      rw [radical,inv,Real.goldenRatio];push_cast;ring
    change ⌊φ*(k:ℝ)+1/√5⌋₊ = _
    rw [e,Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity),Real.nat_floor_real_sqrt_eq_nat_sqrt]

  have pivot_eq (k : ℕ) : ⌊(k:ℝ)/φ⌋₊=pivot k := by
    have e : (k:ℝ)/φ = (√((5*k^2:ℕ):ℝ)-(k:ℝ))/(2:ℕ) := by
      rw [radical,div_eq_mul_inv,inv_goldenRatio,Real.goldenConj];push_cast;ring
    rw [e,Nat.floor_div_natCast,Nat.floor_sub_natCast,Real.nat_floor_real_sqrt_eq_nat_sqrt]

  have candidate {k j : ℕ} (eq : up j=k) : j=pivot k ∨ j=pivot k+1 := by
    have uj : 0 ≤ φ*(j:ℝ)+1/√5 := by unfold Real.goldenRatio;positivity
    have bounds := (Nat.floor_eq_iff uj).mp eq
    let m := pivot k
    have non : 0≤(k:ℝ)/φ := div_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le
    have hb := (Nat.floor_eq_iff non).mp (pivot_eq k)
    have lo := (le_div_iff₀ goldenRatio_pos).mp hb.1
    have hi := (div_lt_iff₀ goldenRatio_pos).mp hb.2
    have offset : (1:ℝ)/√5 < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num),Real.sqrt_nonneg 5]
    have po : 0<(1:ℝ)/√5 := by positivity
    have jl : pivot k ≤ j := by
      by_contra! less
      have cast : (j:ℝ)+1 ≤ pivot k := by exact_mod_cast less
      have ineq := mul_le_mul_of_nonneg_right cast goldenRatio_pos.le
      nlinarith [one_lt_goldenRatio]
    have ju : j ≤ pivot k+1 := by
      by_contra! less
      have cast : (pivot k:ℝ)+2 ≤ j := by exact_mod_cast less
      have ineq := mul_le_mul_of_nonneg_right cast goldenRatio_pos.le
      nlinarith [one_lt_goldenRatio]
    omega

  have jump_step (k : ℕ) : BeattyStep k (jump k) := by
    change BeattyStep k (if expand (pivot k)=k then pivot k else if expand (pivot k+1)=k then pivot k+1 else 2*k)
    split
    next h => exact Or.inl ((expand_eq _).trans h)
    split
    next h => exact Or.inl ((expand_eq _).trans h)
    next h =>
      refine Or.inr ⟨rfl,?_⟩
      rintro ⟨j,hj⟩
      rw [expand_eq] at hj
      rcases candidate ((expand_eq _).trans hj) with e|e <;> subst j <;> contradiction

  -- Run at most eight elementary steps, stopping at the first contraction.
  let run := (Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k))
  let accelerated := (run 8)

  have run_succ (f k : ℕ) : run (f+1) k =
      if jump k=2*k then run f (2*k) else jump k := rfl

  obtain ⟨P,prefl,pdouble,pdown,pappend,pbounds⟩ := Period.path_bounds
  have rounded {j k : ℕ} (e : up j=k) : |φ*(j:ℝ)-k|≤1 := by
    have h := (Nat.floor_eq_iff (show 0≤φ*(j:ℝ)+1/√5 by unfold Real.goldenRatio;positivity)).mp e
    have offset : (1:ℝ)/√5 ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num),Real.sqrt_nonneg 5]
    have pos : 0≤(1:ℝ)/√5 := by positivity
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have run_length (f k : ℕ) : ∃ n : ℕ,n≤f ∧ (0<f → 0<n) ∧ P n k (run f k) := by
    induction f generalizing k with
    | zero => exact ⟨0,le_rfl,id,prefl k⟩
    | succ f ih =>
      rw [run_succ]
      split
      next eq =>
        obtain ⟨n,le,_,path⟩ := ih (2*k)
        exact ⟨1+n,by omega,by omega,pappend (pdouble (prefl k)) path⟩
      next ne =>
        rcases jump_step k with e|⟨e,_⟩
        · exact ⟨1,by omega,by omega,pdown (prefl k) (rounded e)⟩
        · exact False.elim (ne e)
  have blocks (k : ℕ) : ∃ n : ℕ,0<n ∧ n≤8 ∧ P n k (accelerated k) := by
    obtain ⟨n,le,pos,path⟩ := run_length 8 k
    exact ⟨n,pos (by decide),le,path⟩

  have run_time (f k : ℕ) : ∃ j : ℕ,j≤f ∧ (0<f → 0<j) ∧ jump^[j] k=run f k := by
    induction f generalizing k with
    | zero => exact ⟨0,le_rfl,id,rfl⟩
    | succ f ih =>
      rw [run_succ]
      split
      next eq =>
        obtain ⟨j,le,_,h⟩ := ih (2*k)
        exact ⟨j+1,by omega,by omega,by rwa [Function.iterate_succ_apply,eq]⟩
      next => exact ⟨1,by omega,by omega,by simp⟩
  have elapsed (p a : ℕ) : ∃ j : ℕ,p≤j ∧ j≤8*p ∧ jump^[j] a=accelerated^[p] a := by
    induction p with
    | zero => exact ⟨0,le_rfl,by decide,rfl⟩
    | succ p ih =>
      obtain ⟨i,pl,pu,hi⟩ := ih
      obtain ⟨j,ju,jp,hj⟩ := run_time 8 (accelerated^[p] a)
      have := jp (by decide)
      exact ⟨j+i,by omega,by omega,by rw [Function.iterate_add_apply,hi,Function.iterate_succ_apply'];exact hj⟩

  have run_path (f k : ℕ) : Relation.ReflTransGen BeattyStep k (run f k) := by
    induction f generalizing k with
    | zero => exact .refl
    | succ f ih =>
      rw [run_succ]
      split
      next eq =>
        exact (Relation.ReflTransGen.single (eq ▸ jump_step k)).trans (ih _)
      next => exact .single (jump_step _)

  have up_zero : up 0=0 := by rw [expand_eq];dsimp [expand];decide +kernel

  have jump_pos {k : ℕ} (h : 0<k) : 0<jump k := by
    have edge := jump_step k
    rcases edge with e|⟨e,_⟩
    · by_contra! zero
      have eq : jump k=0 := by omega
      rw [eq,up_zero] at e
      omega
    · omega

  have run_pos {k : ℕ} (h : 0<k) (f : ℕ) : 0<run f k := by
    induction f generalizing k with
    | zero => exact h
    | succ f ih => rw [run_succ];split
                   next => exact ih (by omega)
                   next => exact jump_pos h

  have acc_iter (k n : ℕ) : Relation.ReflTransGen BeattyStep k (accelerated^[n] k) := by
    induction n with
    | zero => exact .refl
    | succ n ih => rw [Function.iterate_succ_apply'];exact ih.trans (run_path 8 _)

  have acc_pos {k : ℕ} (h : 0<k) (n : ℕ) : 0<accelerated^[n] k := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply'];exact run_pos ih 8

  have raw_path (k n : ℕ) : Relation.ReflTransGen BeattyStep k (jump^[n] k) := by
    induction n with
    | zero => exact .refl
    | succ n ih => rw [Function.iterate_succ_apply'];exact ih.tail (jump_step _)
  have raw_pos {k : ℕ} (pos : 0<k) (n : ℕ) : 0<jump^[n] k := by
    induction n with
    | zero => exact pos
    | succ n ih => rw [Function.iterate_succ_apply'];exact jump_pos ih
  let Good := fun k => ∃ m, Relation.ReflTransGen BeattyStep k m ∧
      (Relation.ReflTransGen BeattyStep 14 m ∨ m=1 ∨ m=2)
  intro bounded cycles tall basin
  have settle {k : ℕ} (pos : 0<k)
      (covered : k≤262144 ∨ ∃ p : ℕ,0<p ∧ p<1618 ∧ jump^[p] k=k) : Good k := by
    obtain ⟨j,h|h⟩ := basin k pos covered
    · exact ⟨_,raw_path k j,Or.inr (Or.inl h)⟩
    · exact ⟨_,raw_path k j,Or.inl (h ▸ Relation.ReflTransGen.refl)⟩
  apply sufficient (finite_orbits accelerated BeattyStep acc_iter @acc_pos
      (fun _ h l => settle h (Or.inl l)) bounded ?_)
  intro a p ha hp cycle
  have bound := pbounds accelerated blocks hp cycle
  obtain ⟨j,pl,pu,e⟩ := elapsed p a
  have back : jump^[j] a=a := e.trans cycle
  by_cases short : 8*p<1618
  · exact settle (by omega) (Or.inr ⟨j,by omega,by omega,back⟩)
  have finish (hit : ∃ i : ℕ,i<8*p ∧ jump^[i] a≤262144) : Good a := by
    obtain ⟨i,_,small⟩ := hit
    obtain ⟨m,path,dest⟩ := settle (raw_pos (by omega : 0<a) i) (Or.inl small)
    exact ⟨m,(raw_path a i).trans path,dest⟩
  by_cases hitSmall : ∃ i : ℕ,i<8*p ∧ jump^[i] a≤10^9
  · exact finish (cycles p a (by omega) ha bound cycle (Or.inr hitSmall))
  have size (i : ℕ) (lt : i<8*p) : 10^9≤jump^[i] a := by
    by_contra! small
    exact hitSmall ⟨i,lt,small.le⟩
  have large (i : ℕ) (le : i≤j) : 10^9≤jump^[i] a := by
    rcases lt_or_eq_of_le le with lt|rfl
    · exact size i (lt_of_lt_of_le lt pu)
    · rw [back];exact size 0 (by omega)
  have enough := tall (fun i => jump^[i] a) j (by omega) back large (by
    intro i _
    rw [Function.iterate_succ_apply']
    rcases jump_step (jump^[i] a) with down|⟨dbl,_⟩
    · exact Or.inr down
    · exact Or.inl dbl)
  exact finish (cycles p a (by omega) ha bound cycle (Or.inl (enough.trans pu)))

end OMA.R_oeis_a399308_R1
