import OMAStatements.S_oeis_a339950

/-!
# A339950 · Enumerating the Fibonacci word sections with no monochromatic triple

Don Reble conjectured a floor formula for the positive steps k in the
Fibonacci word for which all k-sections have just two run lengths. The
LeftToSolve statement uses the A339950 Mathematica test: single and
double runs, with no run of three. The same no-triple enumeration was
previously proved by Jeffrey Shallit using Walnut, as recorded by Reble
in A189378 on April 6, 2021. This independent proof uses irrational
rotation, explicit Fibonacci approximants, and an integer matrix of
determinant one to enumerate the steps. It proves the registered
statement with the original floor-defined word and Nat.nth enumeration.

Sources: https://oeis.org/A339950 and https://oeis.org/A189378.
The registry translation credits Sudharsan Rajendiran.
-/

namespace Conjectures.FibonacciSections

open OMA.S_oeis_a339950
open scoped goldenRatio
noncomputable section

def cut : ℝ := 2-φ
def t (k : ℕ) : ℝ := Int.fract ((k:ℝ)*φ)
def phase (n : ℕ) := t (n+1)
def flag (z : ℝ) : ℤ := if z<cut then 1 else 2
def word (z : ℝ) := flag (Int.fract z)
def bands (u : ℝ) : Prop :=
  ((φ-1)/2 ≤ u ∧ u≤cut) ∨ (φ-1≤u ∧ u≤1-(φ-1)/2)

theorem phi_sq : φ*φ=φ+1 := by nlinarith [Real.goldenRatio_sq]
theorem phi_bds : 1.6<φ ∧ φ<1.7 := by
  constructor
  · by_contra! h; nlinarith [mul_nonneg (show 0≤1.6-φ by linarith) (show 0≤φ+0.6 by linarith [Real.one_lt_goldenRatio]),phi_sq]
  · by_contra! h; nlinarith [mul_nonneg (show 0≤φ-1.7 by linarith) (show 0≤φ+0.7 by linarith [Real.one_lt_goldenRatio]),phi_sq]

theorem t_bounds (k : ℕ) : 0≤t k ∧ t k<1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem W_flag (n : ℕ) : W n = flag (phase n) := by
  let h := ⌊((n:ℝ)+1)*φ⌋
  have he : phase n=((n:ℝ)+1)*φ-h := by simp only [phase,t,Int.fract,h,Nat.cast_add,Nat.cast_one]
  have hb := t_bounds (n+1)
  change 0≤phase n ∧ phase n<1 at hb
  unfold W flag
  change ⌊((n:ℝ)+2)*φ⌋-h=_
  split
  · next hu =>
    have H : ⌊((n:ℝ)+2)*φ⌋=h+1 := by
      apply Int.floor_eq_iff.mpr; push_cast
      unfold cut at hu
      constructor <;> linarith [hb.1,phi_bds.1]
    omega
  · next hu =>
    have H : ⌊((n:ℝ)+2)*φ⌋=h+2 := by
      apply Int.floor_eq_iff.mpr; push_cast
      unfold cut at hu
      constructor <;> linarith [hb.2,phi_bds.2]
    omega

theorem word_shift (n k j : ℕ) : W (n+j*k)=word (phase n+(j:ℝ)*t k) := by
  rw [W_flag]
  unfold word phase t
  congr 1
  let a := ⌊((n:ℝ)+1)*φ⌋
  let b := ⌊(k:ℝ)*φ⌋
  conv_rhs => rw [← Int.fract_add_intCast _ (a+(j:ℤ)*b)]
  congr 1
  simp only [Int.fract,a,b,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem word_at (z : ℝ) (m : ℤ) (hl : (m:ℝ)≤z) (hu : z < m+1) : word z=flag (z-m) := by
  unfold word Int.fract
  rw [Int.floor_eq_iff.mpr ⟨hl,hu⟩]

theorem word_triple (n k : ℕ) :
    (W n=W (n+k) ∧ W (n+k)=W (n+2*k)) ↔
    (word (phase n)=word (phase n+t k) ∧ word (phase n+t k)=word (phase n+2*t k)) := by
  have h₀ := word_shift n k 0
  have h₁ := word_shift n k 1
  have h₂ := word_shift n k 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at h₀ h₁ h₂
  rw [h₀,h₁,h₂]

/-- Odd Fibonacci denominators give positive steps modulo one as small as desired. -/
private theorem small_step (ε : ℝ) (hε : 0<ε) :
    ∃ q : ℕ, 0<q ∧ ∃ p : ℤ, 0<(q:ℝ)*φ-p ∧ (q:ℝ)*φ-p<ε := by
  have hc : -1<ψ ∧ ψ<0 := ⟨by linarith [Real.goldenRatio_add_goldenConj,phi_bds.2],Real.goldenConj_neg⟩
  have hs : ψ^2<1 := by nlinarith [mul_pos (show 0<ψ+1 by linarith [hc.1]) (show 0<1-ψ by linarith [hc.2])]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε hs
  let m:=2*j+1
  have he := Real.fib_succ_sub_goldenRatio_mul_fib m
  have hp : ψ^m=(ψ^2)^j*ψ := by rw [←pow_mul,←pow_succ]
  rw [hp] at he
  have hz : 0<(ψ^2)^j := pow_pos (sq_pos_of_neg hc.2) _
  have hb := mul_lt_mul_of_pos_left (show -ψ<1 by linarith [hc.1]) hz
  refine ⟨Nat.fib m,Nat.fib_pos.mpr (by dsimp [m]; omega),(Nat.fib (m+1):ℤ),?_,?_⟩ <;>
    push_cast <;> nlinarith [mul_neg_of_pos_of_neg hz hc.2]

/-- Every open phase interval is visited. -/
theorem phase_hits (l u : ℝ) (hl : 0≤l) (hu : u≤1) (h : l<u) :
    ∃ n : ℕ, l<phase n ∧ phase n<u := by
  obtain ⟨q,hq,p,hp,hs⟩ := small_step (u-l) (by linarith)
  let e := (q:ℝ)*φ-p
  let a := ⌊l/e⌋₊+1
  have he : 0<e := hp
  have h₁ := Nat.floor_le (show 0≤l/e from div_nonneg hl he.le)
  have h₂ := Nat.lt_floor_add_one (l/e)
  have h₃ := (le_div_iff₀ he).mp h₁
  have h₄ := (div_lt_iff₀ he).mp h₂
  have hb : l < (a:ℝ)*e ∧ (a:ℝ)*e<u := by
    dsimp [a]; push_cast; constructor <;> linarith
  have hpos : 0<a*q := Nat.mul_pos (by dsimp [a]; omega) hq
  refine ⟨a*q-1,?_⟩
  have hid : phase (a*q-1) = (a:ℝ)*e := by
    unfold phase t
    rw [show a*q-1+1=a*q by omega,Nat.cast_mul]
    have ht : (a:ℝ)*q*φ = (a:ℝ)*e + ((a:ℤ)*p:ℤ) := by dsimp [e]; push_cast; ring
    rw [ht,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩]
  simpa [hid] using hb
end

open OMA.S_oeis_a339950
open scoped goldenRatio
noncomputable section

private theorem mono_flag (a b c : ℝ) (h : flag a=flag b ∧ flag b=flag c) :
    (a<cut ∧ b<cut ∧ c<cut) ∨ (cut≤a ∧ cut≤b ∧ cut≤c) := by
  unfold flag at h; split_ifs at h <;> simp_all

/-- For a qualifying rotation step no three equally spaced points have
one color. This checks the possible wrap counts 0,1,2 explicitly. -/
theorem no_triple {z u : ℝ} (hz : 0≤z ∧ z<1) (ht : 0≤u ∧ u<1) (hg : bands u) :
    ¬ (word z=word (z+u) ∧ word (z+u)=word (z+2*u)) := by
  intro h
  have h₀ := word_at z 0 (by norm_num; exact hz.1) (by norm_num; exact hz.2)
  let a := ⌊z+u⌋
  let b := ⌊z+2*u⌋
  have ha : (a:ℝ)≤z+u ∧ z+u<a+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hb : (b:ℝ)≤z+2*u ∧ z+2*u<b+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have ha' : a=0 ∨ a=1 := by
    have hl : (0:ℤ)≤a := Int.le_floor.mpr (by push_cast; linarith [hz.1,ht.1])
    have hh : a<2 := Int.floor_lt.mpr (by push_cast; linarith [hz.2,ht.2])
    omega
  have hb' : b=0 ∨ b=1 ∨ b=2 := by
    have hl : (0:ℤ)≤b := Int.le_floor.mpr (by push_cast; linarith [hz.1,ht.1])
    have hh : b<3 := Int.floor_lt.mpr (by push_cast; linarith [hz.2,ht.2])
    omega
  rw [h₀,word_at _ a ha.1 ha.2,word_at _ b hb.1 hb.2] at h
  have hm := mono_flag _ _ _ h
  rcases hg with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases hm with ⟨hl,hm,hn⟩|⟨hl,hm,hn⟩ <;>
    rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'|hb' <;>
    simp only [ha',hb',Int.cast_zero,Int.cast_one,Int.cast_ofNat,sub_zero,cut] at * <;>
    linarith [hz.1,hz.2,ht.1,ht.2,ha.1,ha.2,hb.1,hb.2,phi_bds.1,phi_bds.2]

private theorem long {z : ℝ} (m : ℤ) (hl : (m:ℝ)+cut<z) (hu : z < m+1) : word z=2 := by
  rw [word_at _ m (by unfold cut at hl; linarith [phi_bds.2]) hu,flag,if_neg (by linarith)]

theorem has_pair (k : ℕ) : ∃ n, W n=W (n+k) := by
  let u:=t k
  have hb := t_bounds k
  change 0≤u ∧ u<1 at hb
  have witness {n : ℕ} (h₀ : word (phase n)=2) (h₁ : word (phase n+u)=2) : W n=W (n+k) := by
    have he : W n=word (phase n) := by simpa using word_shift n k 0
    have hf : W (n+k)=word (phase n+u) := by simpa [u] using word_shift n k 1
    exact he.trans (h₀.trans (h₁.symm.trans hf.symm))
  by_cases hh : u≤1/2
  · obtain ⟨n,hl,hu⟩ := phase_hits cut (1-u) (by unfold cut; linarith [phi_bds.2])
      (by linarith [hb.1]) (by unfold cut; linarith [phi_bds.1])
    exact ⟨n,witness (long 0 (by simpa using hl) (by push_cast; linarith [hb.1]))
      (long 0 (by push_cast; linarith [hb.1]) (by push_cast; linarith))⟩
  · obtain ⟨n,hl,hu⟩ := phase_hits (1+cut-u) 1 (by unfold cut; linarith [phi_bds.2,hb.2])
      le_rfl (by unfold cut; linarith [phi_bds.1])
    exact ⟨n,witness (long 0 (by push_cast; linarith [hb.2]) (by simpa using hu))
      (long 1 (by push_cast; linarith) (by push_cast; linarith [hb.2]))⟩

theorem has_triple {k : ℕ} (h : ¬bands (t k)) :
    ∃ n, W n=W (n+k) ∧ W (n+k)=W (n+2*k) := by
  let u:=t k
  have hb := t_bounds k
  change 0≤u ∧ u<1 at hb
  have hcut : 0<cut ∧ cut<1/2 := by unfold cut; constructor <;> linarith [phi_bds.1,phi_bds.2]
  have witness {n : ℕ} (h₀ : word (phase n)=2) (h₁ : word (phase n+u)=2)
      (h₂ : word (phase n+2*u)=2) : W n=W (n+k) ∧ W (n+k)=W (n+2*k) :=
    (word_triple n k).mpr ⟨h₀.trans h₁.symm,h₁.trans h₂.symm⟩
  have hs : u<(φ-1)/2 ∨ 1-(φ-1)/2<u ∨ (cut<u ∧ u<φ-1) := by
    change ¬bands u at h
    unfold bands at h; by_contra! hn
    rcases le_total u cut with hc|hc
    · exact h (Or.inl ⟨by grind,hc⟩)
    · by_cases hq : φ-1≤u
      · exact h (Or.inr ⟨hq,by grind⟩)
      · have : u=cut := by grind
        exact h (Or.inl ⟨by grind,this.le⟩)
  rcases hs with hs|hs|⟨hs,hs'⟩
  · obtain ⟨n,hl,hu⟩ := phase_hits cut (1-2*u) hcut.1.le (by linarith [hb.1])
      (by unfold cut; linarith)
    refine ⟨n,witness (long 0 ?_ ?_) (long 0 ?_ ?_) (long 0 ?_ ?_)⟩ <;>
      push_cast <;> linarith [hb.1]
  · obtain ⟨n,hl,hu⟩ := phase_hits (cut+2*(1-u)) 1 (by linarith [hcut.1,hb.2]) le_rfl
      (by unfold cut; linarith)
    refine ⟨n,witness (long 0 ?_ ?_) (long 1 ?_ ?_) (long 2 ?_ ?_)⟩ <;>
      push_cast <;> linarith [hb.2]
  · let v:=min 1 (2-2*u)
    have hv : 1+cut-u<v := lt_min (by linarith) (by unfold cut; linarith)
    obtain ⟨n,hl,hu⟩ := phase_hits (1+cut-u) v (by linarith [hb.2,hcut.1]) (min_le_left ..) hv
    have h1 := hu.trans_le (min_le_left ..)
    have h2 := hu.trans_le (min_le_right ..)
    refine ⟨n,witness (long 0 ?_ ?_) (long 1 ?_ ?_) (long 1 ?_ ?_)⟩ <;>
      push_cast <;> linarith [hb.1,hb.2]

theorem good_iff (k : ℕ) : Good k ↔ 0<k ∧ bands (t k) := by
  constructor
  · rintro ⟨hk,h,_⟩
    refine ⟨hk,?_⟩
    by_contra! he
    obtain ⟨n,hn⟩ := has_triple he
    exact h n hn
  · rintro ⟨hk,h⟩
    exact ⟨hk,fun n hn => no_triple (t_bounds (n+1)) (t_bounds k) h ((word_triple n k).mp hn),has_pair k⟩
end

open OMA.S_oeis_a339950
open scoped goldenRatio
noncomputable section

def whole (m : ℕ) : ℤ := ⌊(m:ℝ)*φ⌋
def carryBit (m : ℕ) : ℤ := if t m<1/2 then 0 else 1
def num (m : ℕ) : ℤ := 2*m+3*whole m+1+carryBit m
def entry (m : ℕ) : ℕ := (num m).toNat

private theorem eps_pos : 0 < 5-3*φ := by
  by_contra! h
  have := mul_nonneg (show 0≤φ-5/3 by linarith) (show 0≤φ+2/3 by linarith [phi_bds.1])
  nlinarith [phi_sq]

private theorem form (m a e : ℤ) : ((2*m+3*a+1+e:ℤ):ℝ)*φ-((3*m+5*a+1+2*e:ℤ):ℝ)=
    (φ-1)+(φ-2)*e+(5-3*φ)*((m:ℝ)*φ-a) := by
  push_cast; nlinarith only [congrArg (· * (m:ℝ)) phi_sq]

private theorem whole_nonneg (m : ℕ) : 0≤whole m :=
  Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)

theorem entry_cast (m : ℕ) : (entry m:ℤ)=num m := by
  apply Int.toNat_of_nonneg
  unfold num carryBit
  split <;> have := whole_nonneg m <;> omega

theorem entry_pos (m : ℕ) : 0<entry m := by
  have he := entry_cast m
  unfold num carryBit at he
  split at he <;> have := whole_nonneg m <;> omega

theorem entry_formula (m : ℕ) : num m=b m+1 := by
  have hphi : (1+Real.sqrt 5)/2=φ := rfl
  have hs : (-1+Real.sqrt 5)/2=φ-1 := by rw [←hphi]; ring
  have hne : φ-1≠0 := by linarith [phi_bds.1]
  have q₁ : (m:ℝ)*2/(φ-1)=2*((m:ℝ)*φ) := by
    apply (div_eq_iff hne).mpr
    nlinarith only [congrArg (· * (m:ℝ)) phi_sq]
  have q₂ : (m:ℝ)*φ/(φ-1)=(m:ℝ)*φ+m := by
    apply (div_eq_iff hne).mpr
    nlinarith only [congrArg (· * (m:ℝ)) phi_sq]
  have hd : (m:ℝ)*φ=(whole m:ℝ)+t m := by simp only [whole,t,Int.fract]; ring
  have hf : ⌊2*((m:ℝ)*φ)⌋=2*whole m+carryBit m := by
    apply Int.floor_eq_iff.mpr
    have ht := t_bounds m
    unfold carryBit
    split <;> push_cast <;> constructor <;> linarith [ht.1,ht.2]
  unfold b
  rw [hs,hphi,q₁,q₂,hf]
  have h : ⌊(m:ℝ)*φ + m⌋=whole m+(m:ℤ) := by simp [whole]
  rw [h,num]; ring

theorem entry_in_bands (m : ℕ) : bands (t (entry m)) := by
  let a:=whole m
  let e:=carryBit m
  let h : ℤ:=3*m+5*a+1+2*e
  have he : ((entry m:ℕ):ℝ)*φ-h=(φ-1)+(φ-2)*e+(5-3*φ)*t m := by
    have hh := form (m:ℤ) a e
    have hh' : (((entry m:ℕ):ℤ):ℝ) = ((num m:ℤ):ℝ) := by exact_mod_cast entry_cast m
    rw [← show num m=2*(m:ℤ)+3*a+1+e from rfl,←hh'] at hh
    simpa only [h,a,whole,t,Int.fract,Int.cast_natCast] using hh
  have ht := t_bounds m
  have low := mul_nonneg eps_pos.le ht.1
  have high := mul_lt_mul_of_pos_left ht.2 eps_pos
  have hhalf := le_or_gt (1/2:ℝ) (t m)
  have hi : ((φ-1)/2 ≤ ((entry m:ℝ)*φ-h) ∧ ((entry m:ℝ)*φ-h)<cut) ∨
      (φ-1≤((entry m:ℝ)*φ-h) ∧ ((entry m:ℝ)*φ-h)<1-(φ-1)/2) := by
    rcases hhalf with hhalf|hhalf
    · have hh := mul_le_mul_of_nonneg_left hhalf eps_pos.le
      have e1 : e=1 := if_neg (not_lt.mpr hhalf)
      rw [e1] at he
      norm_num at he
      left; unfold cut; constructor <;> linarith
    · have hh := mul_lt_mul_of_pos_left hhalf eps_pos
      have e0 : e=0 := if_pos hhalf
      rw [e0] at he
      norm_num at he
      right; constructor <;> linarith
  have hh : ⌊(entry m:ℝ)*φ⌋=h := by
    apply Int.floor_eq_iff.mpr
    rcases hi with ⟨hx,hy⟩|⟨hx,hy⟩ <;> unfold cut at * <;> constructor <;> linarith [phi_bds.1,phi_bds.2]
  unfold bands t Int.fract
  rw [hh]
  exact hi.imp (fun ⟨hl,hu⟩ => ⟨hl,hu.le⟩) (fun ⟨hl,hu⟩ => ⟨hl,hu.le⟩)

private theorem strict_ends (k : ℕ) :
    t k ≠ cut ∧ t k ≠ 1-(φ-1)/2 := by
  have hi (j : ℤ) (h : j≠0) := Real.goldenRatio_irrational.intCast_mul h
  constructor
  · intro h
    have hh := (hi ((k:ℤ)+1) (by omega)).ne_int (whole k+2)
    push_cast at hh
    unfold t Int.fract cut at h
    apply hh; dsimp [whole]; linarith
  · intro h
    have hh := (hi (2*k+1) (by omega)).ne_int (2*whole k+3)
    push_cast at hh
    unfold t Int.fract at h
    apply hh; dsimp [whole]; linarith

theorem bands_in_range (k : ℕ) (hk : 0<k) (hb : bands (t k)) : ∃ m, entry m=k := by
  let h:=whole k
  let e : ℤ:=if t k≤cut then 1 else 0
  let m : ℤ:=5*k-3*h-2+e
  let a : ℤ:= -3*k+2*h+1-e
  have hk' : 2*m+3*a+1+e=(k:ℤ) := by dsimp [m,a]; ring
  have hh' : 3*m+5*a+1+2*e=h := by dsimp [m,a]; ring
  have he := form m a e
  rw [hk',hh'] at he
  change t k=(φ-1)+(φ-2)*e+(5-3*φ)*((m:ℝ)*φ-a) at he
  let f := (m:ℝ)*φ-a
  have hlo : 0≤f ∧ f<1 ∧ e=(if f<1/2 then 0 else 1) := by
    have cmp (c : ℝ) : (5-3*φ)*f < (5-3*φ)*c ↔ f<c := mul_lt_mul_iff_right₀ eps_pos
    have cle (c : ℝ) : (5-3*φ)*c ≤ (5-3*φ)*f ↔ c≤f := mul_le_mul_iff_right₀ eps_pos
    change t k=(φ-1)+(φ-2)*e+(5-3*φ)*f at he
    rcases hb with ⟨hl,hu⟩|⟨hl,hu⟩
    · have he1 : e=1 := if_pos hu
      have ht := lt_of_le_of_ne hu (strict_ends k).1
      unfold cut at ht
      rw [he1] at he
      norm_num at he
      have low : 1/2≤f := (cle (1/2)).mp (by linarith)
      have high : f<1 := (cmp 1).mp (by linarith)
      exact ⟨by linarith,high,by rw [if_neg (not_lt.mpr low),he1]⟩
    · have hnc : ¬t k≤cut := by unfold cut; linarith [phi_bds.1]
      have he0 : e=0 := if_neg hnc
      have ht := lt_of_le_of_ne hu (strict_ends k).2
      rw [he0] at he
      norm_num at he
      have low : 0≤f := (cle 0).mp (by linarith)
      have high : f<1/2 := (cmp (1/2)).mp (by linarith)
      exact ⟨low,by linarith,by rw [if_pos high,he0]⟩
  have hm : 0 ≤ m := by
    by_contra! hn
    have hh : (m:ℝ)<0 := by exact_mod_cast hn
    have hprod := mul_neg_of_neg_of_pos hh Real.goldenRatio_pos
    have ha : a<0 := by
      have hf := hlo.1; dsimp [f] at hf
      exact_mod_cast (by linarith : (a:ℝ)<0)
    have hem : e=0 ∨ e=1 := by dsimp [e]; split <;> simp
    omega
  let n:=m.toNat
  have hn : (n:ℤ)=m := Int.toNat_of_nonneg hm
  have hnr : (n:ℝ)=(m:ℝ) := by exact_mod_cast hn
  have hfloor : whole n=a := by
    apply Int.floor_eq_iff.mpr
    rw [hnr]
    have hf:=hlo.1;have hg:=hlo.2.1; dsimp [f] at hf hg; constructor <;> linarith
  have hf : t n=f := by change (n:ℝ)*φ-whole n=f; rw [hnr,hfloor]
  have hc : carryBit n=e := by unfold carryBit; rw [hf]; exact hlo.2.2.symm
  refine ⟨n,?_⟩
  have hc' := entry_cast n
  rw [num,hfloor,hn,hc,hk'] at hc'
  exact_mod_cast hc'

theorem entry_strict : StrictMono entry := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h (m : ℕ) : whole m<whole (m+1) := by
    have he := Int.floor_le ((m:ℝ)*φ)
    have hg := Int.lt_floor_add_one (((m:ℝ)+1)*φ)
    have H : ((whole m:ℤ):ℝ)+1 < ((whole (m+1):ℤ):ℝ)+1 := by
      simp only [whole,Nat.cast_add,Nat.cast_one]; linarith [phi_bds.1]
    exact_mod_cast (by linarith : ((whole m:ℤ):ℝ)<((whole (m+1):ℤ):ℝ))
  have he := entry_cast m
  have he' := entry_cast (m+1)
  simp only [num,Nat.cast_add,Nat.cast_one] at he he'
  unfold carryBit at he he'
  split at he <;> split at he' <;> have := h m <;> omega
end

open OMA.S_oeis_a339950
noncomputable section

theorem good_range : Set.ofPred Good=Set.range entry := by
  ext k
  constructor
  · intro h
    obtain ⟨hk,hb⟩ := (good_iff k).mp h
    exact bands_in_range k hk hb
  · rintro ⟨m,rfl⟩
    exact (good_iff _).mpr ⟨entry_pos m,entry_in_bands m⟩

theorem nth_good (m : ℕ) : Nat.nth Good m=entry m := by
  have hinf : (Set.ofPred Good).Infinite := by
    rw [good_range]; exact Set.infinite_range_of_injective entry_strict.injective
  have huniv : {n : ℕ | ∀ hf : (Set.ofPred Good).Finite, n<hf.toFinset.card}=Set.univ := by
    ext i; simp [hinf]
  have hS : Set.SurjOn entry Set.univ (Set.ofPred Good) := by
    rw [good_range]; exact fun _ ⟨a,ha⟩ => ⟨a,Set.mem_univ _,ha⟩
  have hM : Set.MapsTo entry Set.univ (Set.ofPred Good) := by
    rw [good_range]; exact fun x _ => ⟨x,rfl⟩
  have hh := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=Good) entry
    (huniv ▸ hS) (huniv ▸ hM) (entry_strict.strictMonoOn _)
  exact (hh (fun hf => (hinf hf).elim)).symm

theorem reble (n : ℕ) (_hn : 2≤n) : (a n:ℤ)=b (n-1)+1 := by
  rw [a,nth_good,entry_cast,entry_formula]
end

end Conjectures.FibonacciSections

theorem OMA.solution : type_of% @OMA.S_oeis_a339950.main := Conjectures.FibonacciSections.reble
