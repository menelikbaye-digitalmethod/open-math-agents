import OMAStatements.S_mo_355705
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The valley of minima and alternation of maxima for connected Nakayama quiver algebras

We prove both questions from https://mathoverflow.net/questions/355705 (Mare),
interpreting the turning point in Question 1 as in the author's example.
The separate theorem `Valley355.printed_minima_false` handles the overlapping
ranges in the printed text.

For 2 ≤ k < n the exact minimum is 2n−1+⌊(n−2)/k⌋. A block of k projectives
of length two forces a chain of k syzygies. Before the final simple projective,
each such block requires an exceptional length of at least three if the global
dimension is at most k. Isolated threes at the prescribed spacing attain the bound.
At degrees n−1 and n the sharp values are 2n−1 and 2n+1.

For the increasing comparisons, set f(x)=x+c(x) for projective length c(x).
At finite global dimension the eventual image is one ordered periodic orbit
with r vertices per turn. Every lifted vertex has an integer coordinate in
this orbit's sequence of fibers, and applying f advances one fiber. Exact
degree 2D−1 or 2D forces D distinct transient vertices on one trajectory.
Together with the periodic orbit they consume r+D ≤ n vertices. The sum of
their projective lengths telescopes. In each intermediate fiber the trajectory
places separate vertices for every return to that fiber, as well as the
periodic vertex. Counting those vertices gives `universal_high_lower`.

For sharp comparisons we take r=n−D, place precisely those vertices in the
fibers, and order the transient vertices in either direction. The two orders
give global degrees 2D−1 and 2D. For Q(r,m)=∑_{0≤j<m}⌊j/r⌋, their algebra
dimensions are n+2D−1+Q(r,D−1)+Q(r,D) and n+2D+Q(r,D)+Q(r,D+1).
The first also bounds every algebra from below at either degree.
Comparing the resulting bounds for neighboring degrees proves monotonicity.

The final theorem combines the corrected minima result with the independently
proved strict alternation of maxima. All comparisons concern actual extrema.
-/

/-! Strict alternation of the maximal dimensions, Question 2 of MO-355705. -/
open OMA.S_mo_355705
open scoped BigOperators
namespace Peak355

/-! Periodic lifts, rotation of the origin, and a point of nonpositive displacement for any finite global dimension. -/

def Deck (n : ℕ) (f : ℤ → ℤ) := ∀ t q : ℤ, f (t+q*n)=f t+q*n

theorem deck_of {n : ℕ} {f : ℤ → ℤ} (h : ∀ t, f (t+n)=f t+n) : Deck n f := by
  intro t q
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, ← add_assoc, h, ih]; ring
  | pred q ih =>
    have hh := h (t+(-(q:ℤ)-1)*n)
    rw [show t+(-(q:ℤ)-1)*n+n=t+(-(q:ℤ))*n by ring, ih] at hh
    linarith

theorem iterDeck {n : ℕ} (a : Presentation n) (h : ℕ) : Deck n a.g^[h] := by
  induction h with
  | zero => intro _ _; rfl
  | succ h ih =>
    intro t q
    simp only [Function.iterate_succ_apply', ih t q]
    exact deck_of a.periodic _ _

theorem reducePeriod {n : ℕ} (hn : 0<n) {P : ℤ → Prop}
    (shift : ∀ r q : ℤ, P r → P (r+q*n)) (part : ∀ r : ℤ, 0≤r → r<n → P r) :
    ∀ x, P x := by
  intro x
  have he := Int.emod_add_mul_ediv x n
  have hh := shift (x%n) (x/n) (part _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)))
  rwa [mul_comm (x/(n:ℤ)), he] at hh

theorem even_local {n : ℕ} (hn : 0<n) (a : Presentation n) (h : ℕ)
    (hp : ∀ x : ℤ, 0≤x → x<n → a.g^[h] (x+1)=a.g^[h] x ∨
      a.g^[h] (x+1)=n+a.g^[h+1] x) : evenLE a h := by
  apply reducePeriod hn (part:=hp)
  intro r q hr
  rw [show r+q*n+1=r+1+q*n by ring, iterDeck a h, iterDeck a h, iterDeck a (h+1)]
  omega

theorem odd_local {n : ℕ} (hn : 0<n) (a : Presentation n) (h : ℕ)
    (hp : ∀ x : ℤ, 0≤x → x<n → a.g^[h] (x+1)=n+a.g^[h+1] x ∨
      a.g^[h+1] x=a.g^[h+1] (x+1)) : oddLE a h := by
  apply reducePeriod hn (part:=hp)
  intro r q hr
  rw [show r+q*n+1=r+1+q*n by ring, iterDeck a h, iterDeck a (h+1), iterDeck a (h+1)]
  omega

def move {n : ℕ} (a : Presentation n) (s : ℤ) : Presentation n where
  g x := a.g (x+s)-s
  mono := fun _ _ h => sub_le_sub_right (a.mono (by omega)) _
  positive x := by have := a.positive (x+s); omega
  periodic x := by rw [show x+n+s=x+s+n by ring,a.periodic]; ring
  connected i j h₁ h₂ h₃ h₄ := by
    have := a.connected (i+s) (j+s) (by omega) (by omega) (by omega) (by omega)
    omega

theorem move_iter {n : ℕ} (a : Presentation n) (s x : ℤ) (h : ℕ) :
    (move a s).g^[h] x=a.g^[h] (x+s)-s := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [Function.iterate_succ_apply', ih]; change a.g (_-s+s)-s = _; rw [sub_add_cancel]

theorem move_even {n : ℕ} (a : Presentation n) (s : ℤ) (h : ℕ) :
    evenLE (move a s) h ↔ evenLE a h := by
  unfold evenLE
  simp only [move_iter]
  constructor
  · intro hyp x
    specialize hyp (x-s)
    rw [show x-s+1+s=x+1 by ring, sub_add_cancel] at hyp
    omega
  · intro hyp x
    specialize hyp (x+s)
    rw [show x+1+s=x+s+1 by ring]
    omega

theorem move_odd {n : ℕ} (a : Presentation n) (s : ℤ) (h : ℕ) :
    oddLE (move a s) h ↔ oddLE a h := by
  unfold oddLE
  simp only [move_iter]
  constructor
  · intro hyp x
    specialize hyp (x-s)
    rw [show x-s+1+s=x+1 by ring, sub_add_cancel] at hyp
    omega
  · intro hyp x
    specialize hyp (x+s)
    rw [show x+1+s=x+s+1 by ring]
    omega
private lemma sum_translate {n : ℕ} (g : ℤ → ℤ) (h : ∀ t : ℤ, g (t+n)=g t) (s : ℤ) :
    ∑ r : Fin n, g ((r.val:ℤ)+s) = ∑ r : Fin n, g (r.val:ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    let S (z : ℤ) := ∑ r : Fin (k+1), g ((r.val:ℤ)+z)
    have step (z : ℤ) : S (z+1) = S z := by
      unfold S
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun r : Fin (k+1) => g ((r.val:ℤ)+z))]
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
      rw [show (k:ℤ)+(z+1)=z+(k+1:ℕ) by push_cast; ring, h]
      rw [add_comm (g z)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have allz (z : ℤ) : S z = S 0 := by
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (step _).trans ih
      | pred i ih =>
        exact ((by simpa using step (-(i:ℤ)-1) : S (-(i:ℤ)) = S (-(i:ℤ)-1))).symm.trans ih
    simpa [S] using allz s

theorem dim_shift {n : ℕ} (a : Presentation n) (s : ℤ) :
    (∑ r : Fin n, ((n:ℤ)+a.g ((r.val:ℤ)+1+s)-((r.val:ℤ)+1+s)))=dimension a := by
  let G (t:ℤ) := (n:ℤ)+a.g (t+1)-(t+1)
  have hp (t:ℤ) : G (t+n)=G t := by
    dsimp [G]; rw [show t+n+1=t+1+n by ring,a.periodic]; ring
  simpa [G,dimension,add_right_comm] using sum_translate G hp s

theorem move_dim {n : ℕ} (a : Presentation n) (s : ℤ) : dimension (move a s)=dimension a := by
  rw [← dim_shift a s]
  apply Finset.sum_congr rfl
  intro _ _
  dsimp [move]; ring

theorem iterFix {f : ℤ → ℤ} {x : ℤ} (h : f x=x) (k : ℕ) : f^[k] x=x :=
  Function.IsFixedPt.iterate h k

theorem findSmall {n : ℕ} (hn : 0<n) (a : Presentation n) (k : ℕ) (hg : globalLE a k) :
    ∃ x, a.g x ≤ x := by
  by_contra! h
  let j := k/2
  have jump (m : ℕ) : ∃ x : ℤ, a.g^[m] x < a.g^[m] (x+1) := by
    by_contra! hz
    have constancy (t : ℕ) : a.g^[m] (t:ℤ)=a.g^[m] 0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have := hz t
        have hm := (a.mono.iterate m) (show (t:ℤ) ≤ t+1 by omega)
        push_cast
        omega
    have hN := iterDeck a m 0 1
    simp only [one_mul,zero_add] at hN
    have := constancy n
    omega
  have widthBound (m : ℕ) (x : ℤ) : a.g^[m] (x+1) ≤ a.g^[m] x+n := by
    have := (a.mono.iterate m) (show x+1≤x+↑n by omega)
    have hp := iterDeck a m x 1
    simpa using (this.trans_eq (by simpa using hp))
  unfold globalLE at hg
  split at hg
  · obtain ⟨x,hx⟩ := jump j
    have hj := hg x
    change a.g^[j] (x+1)=a.g^[j] x ∨ a.g^[j] (x+1)=n+a.g^[j+1] x at hj
    rw [Function.iterate_succ_apply'] at hj
    have := h (a.g^[j] x)
    have := widthBound j x
    omega
  · obtain ⟨x,hx⟩ := jump (j+1)
    have hj := hg x
    change a.g^[j] (x+1)=n+a.g^[j+1] x ∨ a.g^[j+1] x=a.g^[j+1] (x+1) at hj
    rcases hj with hj|hj
    · rw [Function.iterate_succ_apply'] at hj
      have := h (a.g^[j] x); have := widthBound j x; omega
    · omega

/-! For exact odd degree 2m+1, a normalized lift with a fixed vertex has nonpositive displacement on the first m+1 vertices. A point reaching zero for the first time at step m+1 supplies the required descending orbit. -/

theorem nofixed {n : ℕ} (hn : 0<n) (a : Presentation n)
    (hz : ∃z, a.g z ≤ z) (hnf : ¬ ∃ z, a.g z=z) (x : ℤ) : a.g x ≤ x := by
  obtain ⟨z,hz⟩ := hz
  let r := (x-z) % n
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrn : r<n := Int.emod_lt_of_pos _ (by omega)
  have hp := a.periodic z
  have back (d : ℕ) : a.g (z+n-d) ≤ z+n-d := by
    induction d with
    | zero => simp; omega
    | succ d ih =>
      have hne : a.g (z+n-d) ≠ z+n-d := fun h => hnf ⟨_,h⟩
      have hh := a.mono (show z+n-(d+1:ℕ) ≤ z+n-d by omega)
      omega
  have hh := back ((n:ℤ)-r).toNat
  rw [show z+n-(((n:ℤ)-r).toNat:ℤ) = z+r by omega] at hh
  have eqn : x=z+r+((x-z)/n)*n := by
    dsimp [r]; have := Int.emod_add_mul_ediv (x-z) n; rw [mul_comm ((x-z)/(n:ℤ))]; omega
  conv_lhs => rw [eqn,deck_of a.periodic]
  omega

theorem band {n : ℕ} (a : Presentation n) (hf : a.g 0=0) {x : ℤ}
    (h0 : 0≤x) (hn : x≤n) (k : ℕ) : 0≤a.g^[k] x ∧ a.g^[k] x≤n := by
  have fN : a.g n=n := by simpa [hf] using a.periodic 0
  have hl := (a.mono.iterate k) h0
  have hr := (a.mono.iterate k) hn
  rw [iterFix hf] at hl
  rw [iterFix fN] at hr
  exact ⟨hl,hr⟩

private theorem descent_length {n : ℕ} (a : Presentation n) (m : ℕ)
    {x : ℤ} (hp : 0<a.g^[m] x) (hz : a.g^[m+1] x=0) : (m:ℤ)+1≤x := by
  induction m generalizing x with
  | zero => simp at hp ⊢; omega
  | succ m ih =>
    have hy : (m:ℤ)+1≤a.g x := ih (by simpa only [Function.iterate_succ_apply] using hp)
      (by simpa only [Function.iterate_succ_apply] using hz)
    have hlt : a.g x < x := by
      by_contra! hx
      have hb := (a.mono.iterate (m+1)) hx
      have eqn : a.g^[m+1] (a.g x)=0 := hz
      rw [eqn] at hb
      omega
    omega

theorem downward {n : ℕ} (hn : 0<n) (a : Presentation n) (hf : a.g 0=0)
    (m : ℕ) (ho : oddLE a m) (he : ¬ evenLE a m) :
    ∀ t : ℤ, 0≤t → t≤(m:ℤ)+1 → a.g t≤t := by
  have fN : a.g n=n := by simpa [hf] using a.periodic 0
  have dich (x : ℕ) (hx : x≤n) : a.g^[m+1] (x:ℤ)=0 ∨ a.g^[m] (x:ℤ)=n := by
    induction x with
    | zero => exact Or.inl (iterFix hf _)
    | succ x ih =>
      rcases ih (by omega) with h|h
      · rcases ho x with ha|ha
        · right; push_cast; omega
        · left; push_cast; omega
      · have hh := (a.mono.iterate m) (show (x:ℤ) ≤ (x+1:ℕ) by omega)
        have hb := band a hf (x:=((x+1:ℕ):ℤ)) (by omega) (by omega) m
        right; omega
  have DX (x : ℤ) (hx : 0≤x) (hx' : x≤n) :
      a.g^[m+1] x=0 ∨ a.g^[m] x=n := by
    simpa [Int.toNat_of_nonneg hx] using dich x.toNat (by omega)
  have ex : ∃ x : ℤ, 0≤x ∧ x≤n ∧ a.g^[m+1] x=0 ∧ 0<a.g^[m] x := by
    by_contra! bad
    apply he
    apply even_local hn
    intro x hx hx'
    have dy := DX (x+1) (by omega) (by omega)
    have dx := DX x hx (by omega)
    have bx := band a hf hx hx'.le m
    have by' := band a hf (x:=x+1) (by omega) (by omega) m
    have mono := (a.mono.iterate m) (show x≤x+1 by omega)
    rcases dy with y|y
    · have := bad (x+1) (by omega) (by omega) y; omega
    · rcases dx with z|z <;> omega
  obtain ⟨x,hx,hnx,hz,hp⟩ := ex
  have hl := descent_length a m hp hz
  intro t ht ht'
  have hi := (a.mono.iterate (m+1)) (show t≤x by omega)
  have bt := band a hf ht (show t≤n by omega) (m+1)
  by_contra! bad
  have hinc (k : ℕ) : t ≤ a.g^[k] t := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact bad.le.trans (a.mono ih)
  have hh := hinc (m+1)
  have et : t=0 := by omega
  rw [et,hf] at bad
  omega

/-! Periodic models from a monotone seed on [0,n]. The upward model reaches n from 1 after exactly d iterations. Reflection gives the downward model. -/

def extendMap (n : ℕ) (S : ℤ → ℤ) (t : ℤ) := S (t%n)+(t/n)*n
theorem localMap {n : ℕ} (hn : 0<n) {S : ℤ → ℤ} (h0 : S 0=0) (hN : S n=n)
    {x : ℤ} (hx : 0≤x) (hx' : x≤n) : extendMap n S x=S x := by
  rcases hx'.eq_or_lt with rfl|hx'
  · simp [extendMap,Int.ediv_self (by omega : (n:ℤ)≠0),h0,hN]
  · simp [extendMap,Int.ediv_eq_zero_of_lt hx hx',Int.emod_eq_of_lt hx hx']

def liftSeed (n : ℕ) (hn : 0<n) (S : ℤ → ℤ) (h0 : S 0=0) (hN : S n=n)
    (hm : ∀ x y : ℤ, 0≤x → x≤y → y≤n → S x≤S y) : Presentation n := by
  have rng (t : ℤ) : 0≤S (t%n) ∧ S (t%n)≤n := by
    have h := Int.emod_nonneg t (show (n:ℤ)≠0 by omega)
    have h' := Int.emod_lt_of_pos t (show 0<(n:ℤ) by omega)
    constructor
    · rw [← h0]; exact hm _ _ le_rfl h h'.le
    · exact (hm _ _ h h'.le le_rfl).trans_eq hN
  have recenter (x : ℤ) : x=x%n+(x/n)*n := by rw [mul_comm (x/n),Int.emod_add_mul_ediv]
  have mincase (x : ℤ) (hx : (n:ℤ)+extendMap n S x=x+1) : x%n=n-1 := by
    have := rng x; have := recenter x
    have := Int.emod_lt_of_pos x (show 0<(n:ℤ) by omega)
    unfold extendMap at hx; omega
  refine ⟨extendMap n S, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hq := Int.ediv_le_ediv (show 0<(n:ℤ) by omega) hxy
    have ex := recenter x; have ey := recenter y
    dsimp [extendMap]
    rcases hq.eq_or_lt with h|h
    · rw [h] at ex ⊢
      have hm' := hm (x%n) (y%n) (Int.emod_nonneg _ (by omega)) (by omega)
        (Int.emod_lt_of_pos _ (by omega)).le
      omega
    · have hl := mul_le_mul_of_nonneg_right (show x/(n:ℤ)+1≤y/n by omega) (show (0:ℤ)≤n by omega)
      rw [add_mul,one_mul] at hl
      have := rng x; have := rng y; omega
  · intro x
    simp [extendMap,Int.add_ediv_of_dvd_right (dvd_refl (n:ℤ)),Int.ediv_self (by omega : (n:ℤ)≠0),add_mul,add_assoc]
  · intro x
    have := recenter x; have := rng x
    have := Int.emod_lt_of_pos x (show 0<(n:ℤ) by omega)
    dsimp [extendMap]; omega
  · intro i j hij hji hi hj
    have h1 := mincase i hi; have h2 := mincase j hj
    have ei := recenter i; have ej := recenter j
    have hq := Int.ediv_le_ediv (show 0<(n:ℤ) by omega) hij
    rcases hq.eq_or_lt with h|h
    · rw [h] at ei; omega
    · have hh := mul_le_mul_of_nonneg_right (show i/(n:ℤ)+1≤j/n by omega) (show (0:ℤ)≤n by omega)
      rw [add_mul,one_mul] at hh; omega

def upFn (n d : ℕ) (t : ℤ) : ℤ :=
  if t=0 then 0 else min n (max (t+1) ((n:ℤ)-d+1))

theorem up0 (n d : ℕ) : upFn n d 0=0 := by simp [upFn]
theorem upN {n d : ℕ} (hn : 0<n) : upFn n d n=n := by
  simp only [upFn,if_neg (show (n:ℤ)≠0 by omega)]; omega
theorem upMono {n d : ℕ} (x y : ℤ) (hx : 0≤x) (hxy : x≤y) (_hy : y≤n) :
    upFn n d x≤upFn n d y := by
  unfold upFn; split <;> split <;> omega

def upModel (n d : ℕ) (hn : 0<n) := liftSeed n hn (upFn n d) (up0 n d) (upN hn) upMono
def downModel (n d : ℕ) (hn : 0<n) := liftSeed n hn (fun t => n-upFn n d (n-t))
  (by simp [upN hn]) (by simp [up0]) (by
    intro x y hx hxy hy; have hh := upMono (n:=n) (d:=d) ((n:ℤ)-y) ((n:ℤ)-x) (by omega) (by omega) (by omega); omega)

theorem up_local {n d : ℕ} (hn : 0<n) {x : ℤ} (hx : 0≤x) (hx' : x≤n) :
  (upModel n d hn).g x=upFn n d x := localMap hn (up0 n d) (upN hn) hx hx'
theorem down_local {n d : ℕ} (hn : 0<n) {x : ℤ} (hx : 0≤x) (hx' : x≤n) :
  (downModel n d hn).g x=n-upFn n d (n-x) := localMap (S:=fun t : ℤ => (n:ℤ)-upFn n d (n-t)) hn (by simp [upN hn]) (by simp [up0]) hx hx'

theorem up_one {n d : ℕ} (hn : 0<n) (hd : 1≤d) (hdn : d<n) (k : ℕ) (hk : 0<k) :
    (upModel n d hn).g^[k] 1 = min (n:ℤ) (n-d+(k:ℤ)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : k=0
    · subst k; simp only [Function.iterate_zero_apply]
      rw [up_local hn (by omega) (by omega)]
      simp only [upFn,if_neg (by decide : (1:ℤ)≠0)]
      omega
    · rw [ih (by omega),up_local hn (by omega) (by omega)]
      simp only [upFn,if_neg (by omega : min (n:ℤ) (n-d+(k:ℤ)) ≠ 0)]
      omega

theorem up_terminal {n d : ℕ} (hd : 1≤d) (hdn : d<n) (x : ℤ) (hx : 1≤x) (hx' : x≤n) :
    (upModel n d (by omega)).g^[d] x=n := by
  let a := upModel n d (by omega)
  have h1 := up_one (n:=n) (d:=d) (by omega) hd hdn d (by omega)
  have hN : a.g n=n := (up_local (by omega) (by omega) le_rfl).trans (upN (by omega))
  have h2 := (a.mono.iterate d) hx
  have h3 := (a.mono.iterate d) hx'
  rw [iterFix hN] at h3
  change a.g^[d] 1=_ at h1
  change a.g^[d] x=_
  omega

theorem up_early {n m : ℕ} (hm : m+1<n) :
    (upModel n (m+1) (by omega)).g^[m] 1 < n := by
  by_cases h : m=0
  · subst m; simp; omega
  · rw [up_one (by omega) (by omega) hm m (by omega)]
    omega

theorem reflect_iter {n d : ℕ} (hn : 0<n) (k : ℕ) (x : ℤ) (hx : 0≤x) (hx' : x≤n) :
    (downModel n d hn).g^[k] x = n-(upModel n d hn).g^[k] (n-x) := by
  let a := upModel n d hn
  have h0 : a.g 0=0 := (up_local hn le_rfl (by omega)).trans (up0 n d)
  have hN : a.g n=n := (up_local hn (by omega) le_rfl).trans (upN hn)
  induction k with
  | zero => simp
  | succ k ih =>
    have L := (a.mono.iterate k) (show 0≤(n:ℤ)-x by omega)
    have R := (a.mono.iterate k) (show (n:ℤ)-x≤n by omega)
    rw [iterFix h0] at L; rw [iterFix hN] at R
    change _ ≤ (upModel n d hn).g^[k] (n-x) at L
    change (upModel n d hn).g^[k] (n-x) ≤ _ at R
    simp only [Function.iterate_succ_apply',ih]
    rw [down_local hn (by omega) (by omega),up_local hn L R]
    congr 2
    omega

/-! Exact even degree for the upward model, and exact odd degree for its reflection. These also witness nonemptiness at each requested degree. -/

theorem gle_even {n} (a : Presentation n) (m : ℕ) : globalLE a (2*m) ↔ evenLE a m := by
  simp [globalLE]
theorem gle_odd {n} (a : Presentation n) (m : ℕ) : globalLE a (2*m+1) ↔ oddLE a m := by
  simp [globalLE,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega]

theorem up_member {n m : ℕ} (hm : m+1<n) :
    dimension (upModel n (m+1) (by omega)) ∈ dims n (2*(m+1)) := by
  let a := upModel n (m+1) (by omega)
  have f0 : a.g 0=0 := (up_local (by omega) le_rfl (by omega)).trans (up0 _ _)
  refine ⟨a,rfl,(gle_even _ _).2 (even_local (by omega) a _ ?_),Or.inr ?_⟩
  · intro x hx hx'
    have ep := up_terminal (d:=m+1) (by omega) hm (x+1) (by omega) (by omega)
    by_cases z : x=0
    · subst x; right; rw [iterFix f0]; simpa [a] using ep
    · left; exact ep.trans (up_terminal (by omega) hm x (by omega) hx'.le).symm
  · rw [show 2*(m+1)-1=2*m+1 by omega,gle_odd]
    intro ho
    have h := ho 0
    rw [zero_add, iterFix f0,up_terminal (by omega) hm 1 (by omega) (by omega)] at h
    have hi := up_early hm
    change a.g^[m] 1<_ at hi
    omega

theorem down_member {n m : ℕ} (hm : m+1<n) :
    dimension (downModel n (m+1) (by omega)) ∈ dims n (2*m+1) := by
  let a := downModel n (m+1) (by omega)
  let e := upModel n (m+1) (by omega)
  have e0 : e.g 0=0 := (up_local (by omega) le_rfl (by omega)).trans (up0 _ _)
  have eN : e.g n=n := (up_local (by omega) (by omega) le_rfl).trans (upN (by omega))
  have z (x : ℤ) (hx : 0≤x) (hy : x<n) : a.g^[m+1] x=0 := by
    rw [show a.g^[m+1] x=_ from reflect_iter (d:=m+1) (by omega) _ _ hx hy.le,
      up_terminal (by omega) hm _ (by omega) (by omega),sub_self]
  have aN : a.g^[m] n=n := by
    rw [show a.g^[m] n=_ from reflect_iter (by omega) _ _ (by omega) le_rfl, sub_self, iterFix e0,sub_zero]
  have a0 : a.g^[m] 0=0 := by
    rw [show a.g^[m] 0=_ from reflect_iter (by omega) _ _ le_rfl (by omega),sub_zero,iterFix eN,sub_self]
  have low : 0<a.g^[m] ((n:ℤ)-1) := by
    rw [show a.g^[m] _=_ from reflect_iter (by omega) _ _ (by omega) (by omega),
      show (n:ℤ)-(n-1)=1 by omega]; have := up_early hm; omega
  have high (x : ℤ) (hx : 0≤x) (hy : x<n) : a.g^[m] x<n := by
    rw [show a.g^[m] x=_ from reflect_iter (by omega) _ _ hx hy.le]
    have mon := (e.mono.iterate m) (show (1:ℤ)≤n-x by omega)
    have pos : 0<e.g^[m] 1 := by
      by_cases h : m=0
      · rw [h,Function.iterate_zero_apply]; decide
      · change 0<(upModel n (m+1) _).g^[m] 1
        rw [up_one (by omega) (by omega) hm m (by omega)]; omega
    change _ ≤ (upModel n (m+1) _).g^[m] (n-x) at mon
    omega
  refine ⟨a,rfl,(gle_odd _ _).2 (odd_local (by omega) a _ ?_),Or.inr ?_⟩
  · intro x hx hy
    rw [z x hx hy]
    by_cases he : x+1=n
    · left; rw [he,aN,add_zero]
    · right; rw [z (x+1) (by omega) (by omega)]
  · rw [show 2*m+1-1=2*m by omega,gle_even]
    intro he
    have all0 (t : ℕ) (ht : t<n) : a.g^[m] (t:ℤ)=0 := by
      induction t with
      | zero => simpa using a0
      | succ t ih =>
        have ht0 := ih (by omega)
        have hh := he t
        rw [z _ (by omega) (by omega)] at hh
        have hb := high ((t:ℤ)+1) (by omega) (by omega)
        push_cast; omega
    have := all0 (n-1) (by omega)
    rw [show ((n-1:ℕ):ℤ)=(n:ℤ)-1 by omega] at this
    omega

/-! Rotate an arbitrary exact odd-degree presentation and pair its vertex t with t-(m+1) in the upward model. All projective lengths are dominated, strictly at t=n. Bound every finite-degree dimension to obtain genuine maxima. -/

theorem normal_odd {n m : ℕ} (hn : 0<n) (a : Presentation n) (ho : oddLE a m)
    (he : ¬ evenLE a m) : ∃ b : Presentation n, dimension b=dimension a ∧
      (∀ t : ℤ, 0≤t → t≤(m:ℤ)+1 → b.g t≤t) ∧
      (∀ t : ℤ, 0≤t → t≤n → b.g t≤n) := by
  by_cases fixed : ∃ s, a.g s=s
  · obtain ⟨s,hs⟩ := fixed
    let b := move a s
    have h0 : b.g 0=0 := by simp [b,move,hs]
    refine ⟨b,move_dim _ _,downward hn b h0 _ ((move_odd ..).2 ho)
      (fun h => he ((move_even ..).1 h)),?_⟩
    intro t ht ht'; exact (band b h0 ht ht' 1).2
  · have hl : globalLE a (2*m+1) := by
      simpa [globalLE,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega] using ho
    have hb := nofixed hn a (findSmall hn a _ hl) fixed
    exact ⟨a,rfl,fun t _ _ => hb t,fun t _ ht => (hb t).trans ht⟩

theorem dominates {n m d : ℕ} (hm : m+1<n) (_hd : 1≤d) (hdh : d≤m+1)
    (a : Presentation n) (ho : oddLE a m) (he : ¬ evenLE a m) :
    dimension a < dimension (upModel n d (by omega)) := by
  obtain ⟨b,hb,hlo,hhi⟩ := normal_odd (by omega) a ho he
  let e := upModel n d (by omega)
  let h : ℤ := (m:ℤ)+1
  have pos (s : ℤ) (hs : 0<s) (hs' : s≤n) : e.g s=min (n:ℤ) (max (s+1) ((n:ℤ)-d+1)) := by
    exact (up_local (by omega) hs.le hs').trans (if_neg (by omega))
  have nonneg (s : ℤ) (hs : -(n:ℤ)<s) (hs' : s≤0) : s≤e.g s := by
    have eqn := pos (s+n) (by omega) (by omega)
    rw [e.periodic] at eqn
    omega
  have strict (t : ℤ) (ht : h<t) (ht' : t≤n) : b.g t-t < e.g (t-h)-(t-h) := by
    have upper := hhi t (by dsimp [h] at ht; omega) ht'
    have lower := pos (t-h) (by omega) (by dsimp [h]; omega)
    dsimp [h] at *; omega
  rw [←hb,←dim_shift e (-h)]
  apply Finset.sum_lt_sum
  · intro i _
    have il := i.isLt
    change (n:ℤ)+b.g ((i.val:ℤ)+1)-_ ≤ (n:ℤ)+e.g ((i.val:ℤ)+1+-h)-_
    by_cases small : (i.val:ℤ)+1≤h
    · have lo := hlo ((i.val:ℤ)+1) (by omega) small
      have nn := nonneg ((i.val:ℤ)+1+-h) (by dsimp [h]; omega) (by omega)
      omega
    · have ss := strict ((i.val:ℤ)+1) (by omega) (by omega)
      simpa only [sub_eq_add_neg] using (show (n:ℤ)+b.g ((i.val:ℤ)+1)-((i.val:ℤ)+1) ≤
        (n:ℤ)+e.g ((i.val:ℤ)+1-h)-((i.val:ℤ)+1-h) by omega)
  · let i : Fin n := ⟨n-1,by omega⟩
    refine ⟨i,Finset.mem_univ _,?_⟩
    have idx : (i.val:ℤ)+1=n := by dsimp [i]; omega
    have ss := strict n (by dsimp [h]; omega) le_rfl
    change (n:ℤ)+b.g ((i.val:ℤ)+1)-_ < (n:ℤ)+e.g ((i.val:ℤ)+1+-h)-_
    rw [idx]
    simpa only [sub_eq_add_neg] using (show (n:ℤ)+b.g n-n < (n:ℤ)+e.g (n-h)-(n-h) by omega)

theorem dims_bdd {n k : ℕ} (hn : 0<n) : BddAbove (dims n k) := by
  refine ⟨(n:ℤ)*(2*n),?_⟩
  intro z hz
  obtain ⟨a,rfl,hk,_⟩ := hz
  obtain ⟨s,hs⟩ := findSmall hn a k hk
  rw [←dim_shift a s]
  calc
    _ ≤ ∑ _i : Fin n, (2*(n:ℤ)) := by
      apply Finset.sum_le_sum
      intro i _
      have il := i.isLt
      have hh := a.mono (show (i.val:ℤ)+1+s≤s+n by omega)
      rw [a.periodic] at hh; omega
    _ = _ := by simp

/-! Apply the uniform strict comparison to the even degrees on either side of an odd degree. -/

theorem even_nonempty {n d : ℕ} (hd : 1≤d) (hn : d<n) :
    dimension (upModel n d (by omega)) ∈ dims n (2*d) := by
  cases d with
  | zero => omega
  | succ m => exact up_member hn

theorem compare_odd_even {n m d : ℕ} (hm : m+1<n) (hd : 1≤d) (hdh : d≤m+1)
    {x y : ℤ} (hx : x ∈ dims n (2*m+1)) (hy : IsGreatest (dims n (2*d)) y) :
    x<y := by
  obtain ⟨a,rfl,hk,hprev⟩ := hx
  have he : ¬ evenLE a m := by
    rcases hprev with hp|hp
    · omega
    · rw [show 2*m+1-1=2*m by omega,gle_even] at hp; exact hp
  exact (dominates hm hd hdh a ((gle_odd ..).1 hk) he).trans_le
    (hy.2 (even_nonempty hd (by omega)))

theorem maxima : maximaQuestion := by
  intro n hn
  constructor
  · intro k hk hk'
    apply (dims_bdd (n:=n) (k:=k) (by omega)).exists_isGreatest_of_nonempty
    by_cases h : k%2=0
    · have eqn : k=2*(k/2) := by omega
      have witness := even_nonempty (n:=n) (d:=k/2) (by omega) (by omega)
      rw [←eqn] at witness
      exact ⟨_,witness⟩
    · have eqn : 2*(k/2)+1=k := by omega
      exact eqn ▸ ⟨_,down_member (m:=k/2) (by omega)⟩
  · intro i hi hi' x y hx hy
    constructor
    · intro hodd
      have a : i=2*(i/2)+1 := by omega
      have b : i+1=2*(i/2+1) := by omega
      exact compare_odd_even (m:=i/2) (d:=i/2+1) (by omega) (by omega) (by omega)
        (a ▸ hx.1) (b ▸ hy)
    · intro heven
      have a : i+1=2*(i/2)+1 := by omega
      have b : i=2*(i/2) := by omega
      exact compare_odd_even (m:=i/2) (d:=i/2) (by omega) (by omega) (by omega)
        (a ▸ hy.1) (b ▸ hx)

end Peak355

/-! The two central minima and the discrepancy at the printed overlap. -/
namespace Valley355

def stop {n} (a : Presentation n) (u : ℤ) := (n:ℤ)+a.g u

def done {n} (a : Presentation n) : ℕ → ℤ → ℤ → Prop
  | 0,u,v => v=u ∨ v=stop a u
  | k+1,u,v => done a k v (stop a u)

theorem terminal {n} (a : Presentation n) (k : ℕ) (u v : ℤ)
    (h : v=u ∨ v=stop a u) : done a k u v := by
  induction k generalizing u v with
  | zero => exact h
  | succ k ih =>
    apply ih
    rcases h with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem iter_stop {n} (a : Presentation n) (h : ℕ) (u : ℤ) :
    a.g^[h] (stop a u)=n+a.g^[h+1] u := by
  have hp := Peak355.iterDeck a h (a.g u) 1
  simpa [stop,add_comm,Function.iterate_succ_apply] using hp

theorem even_done {n} (a : Presentation n) (h : ℕ) (u v : ℤ) :
    done a (2*h) u v ↔ a.g^[h] v=a.g^[h] u ∨ a.g^[h] v=n+a.g^[h+1] u := by
  induction h generalizing u v with
  | zero => simp [done,stop]
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega]
    change done a (2*h) (stop a u) (stop a v) ↔ _
    rw [ih,iter_stop,iter_stop,iter_stop]; omega

theorem odd_done {n} (a : Presentation n) (h : ℕ) (u v : ℤ) :
    done a (2*h+1) u v ↔ a.g^[h] v=n+a.g^[h+1] u ∨ a.g^[h+1] u=a.g^[h+1] v := by
  change done a (2*h) v (stop a u) ↔ _
  rw [even_done,iter_stop]; omega

theorem global_done {n} (a : Presentation n) (k : ℕ) :
    globalLE a k ↔ ∀ u : ℤ, done a k u (u+1) := by
  unfold globalLE
  split
  · rename_i he
    conv_rhs => rw [show k=2*(k/2) by omega]
    simp only [even_done,evenLE]
  · rename_i he
    conv_rhs => rw [show k=2*(k/2)+1 by omega]
    simp only [odd_done,oddLE]

theorem locally_done {n} (hn : 0<n) (a : Presentation n) (k : ℕ)
    (hs : ∀ u : ℤ, 0≤u → u<n → done a k u (u+1)) : globalLE a k := by
  by_cases he : k%2=0
  · have E := Peak355.even_local hn a (k/2) (by
      intro u hu hv; apply (even_done ..).1
      simpa only [show 2*(k/2)=k by omega] using hs u hu hv)
    simpa [globalLE,he] using E
  · have O := Peak355.odd_local hn a (k/2) (by
      intro u hu hv; apply (odd_done ..).1
      simpa only [show 2*(k/2)+1=k by omega] using hs u hu hv)
    simpa [globalLE,he] using O

/-- A length-one projective ends the line, so each nonterminal syzygy
advances its left endpoint toward the last vertex. -/
theorem line_bound {n} (hn : 0<n) (a : Presentation n) {z : ℤ} (hz : stop a z=z+1) :
    globalLE a (n-1) := by
  let b := Peak355.move a z
  have hb : stop b 0=1 := by dsimp [stop,b,Peak355.move] at *; rw [zero_add]; omega
  have hp : stop b n=(n:ℤ)+1 := by
    have := b.periodic 0; dsimp [stop] at *; simp only [zero_add] at *; omega
  have bound (k : ℕ) (u v : ℤ) (hu : 1≤u) (hv : u≤v) (he : v≤stop b u)
      (hN : v≤n+1) (hk : (n:ℤ)-u≤k) : done b k u v := by
    induction k generalizing u v with
    | zero =>
      by_cases term : v=u ∨ v=stop b u
      · exact term
      have un : u≤n := by omega
      have := b.mono un
      dsimp [stop] at *; omega
    | succ k ih =>
      by_cases term : v=u ∨ v=stop b u
      · exact terminal b _ _ _ term
      have un : u≤n := by omega
      have en : stop b u≤n+1 := by
        have H := b.mono un; dsimp [stop] at *; omega
      exact ih v (stop b u) (by omega) he
        (by dsimp [stop]; have := b.mono hv; omega) en (by omega)
  have gb : globalLE b (n-1) := by
    apply (global_done ..).2
    intro u
    let t := (u-1)%n+1
    have t0 : 1≤t := by dsimp [t]; have := Int.emod_nonneg (u-1) (show (n:ℤ)≠0 by omega); omega
    have tN : t≤n := by dsimp [t]; have := Int.emod_lt_of_pos (u-1) (show 0<(n:ℤ) by omega); omega
    have H := bound (n-1) t (t+1) t0 (by omega) (by have := b.positive t; unfold stop; omega) (by omega) (by omega)
    have trans (k : ℕ) (x y q : ℤ) : done b k (x+q*n) (y+q*n) ↔ done b k x y := by
      have shift (v : ℤ) : stop b (v+q*n)=stop b v+q*n := by unfold stop; rw [Peak355.deck_of b.periodic]; omega
      induction k generalizing x y with
      | zero => change (_=_ ∨ _=_) ↔ (_=_ ∨ _=_); rw [shift]; omega
      | succ k ih => change done b k _ (stop b _) ↔ done b k _ (stop b _); rw [shift]; exact ih _ _
    have eqn : u=t+((u-1)/n)*n := by dsimp [t]; have := Int.emod_add_mul_ediv (u-1) n; rw [mul_comm ((u-1)/(n:ℤ))]; omega
    have hx := (trans (n-1) t (t+1) ((u-1)/n)).2 H
    rw [←eqn,show t+1+(u-1)/n*n=u+1 by omega] at hx; exact hx
  unfold globalLE at gb ⊢
  split at gb <;> split <;> first | contradiction | exact (Peak355.move_even ..).1 gb | exact (Peak355.move_odd ..).1 gb
end Valley355

namespace Valley355

def lengthAt {n} (a : Presentation n) (t : ℤ) := stop a t-t

theorem dim_sum {n} (a : Presentation n) : dimension a=∑ i : Fin n, lengthAt a i.val := by
  simpa [lengthAt,stop] using (Peak355.dim_shift a (-1)).symm

def special (b : Bool) : ℤ := if b then 3 else 1
def excess (b : Bool) : ℕ := if b then 1 else 0
def lengths (n : ℕ) (b : Bool) (t : ℤ) : ℤ :=
  if t%n=(n:ℤ)-1 then special b else 2

def model (n : ℕ) (b : Bool) : Presentation n where
  g t := t+lengths n b t-n
  mono := by
    intro x y h
    rcases h.eq_or_lt with rfl|h
    · rfl
    · change x+lengths n b x-n ≤ y+lengths n b y-n
      by_cases X : x%n=(n:ℤ)-1 <;> by_cases Y : y%n=(n:ℤ)-1 <;> cases b <;> simp [lengths,special,X,Y] <;> omega
  periodic t := by simp [lengths]; omega
  positive t := by cases b <;> unfold lengths special <;> split <;> simp
  connected i j hl hu hi hj := by
    have ri : i%n=(n:ℤ)-1 := by by_contra h; simp [lengths,h] at hi
    have rj : j%n=(n:ℤ)-1 := by by_contra h; simp [lengths,h] at hj
    have div := Int.modEq_iff_dvd.mp (show Int.ModEq (n:ℤ) i j from ri.trans rj.symm)
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) div
    omega

theorem model_stop (n : ℕ) (b : Bool) (t : ℤ) :
    stop (model n b) t=t+lengths n b t := by dsimp [stop,model]; omega

theorem regular_len {n : ℕ} (b : Bool) {t : ℤ} (h0 : 0≤t) (h : t<(n:ℤ)-1) :
    lengths n b t=2 := by simp [lengths,Int.emod_eq_of_lt h0 (show t<n by omega),ne_of_lt h]

theorem last_len {n : ℕ} (hn : 2≤n) (b : Bool) :
    lengths n b ((n:ℤ)-1)=special b := by simp [lengths,Int.emod_eq_of_lt (by omega : 0≤(n:ℤ)-1) (by omega : (n:ℤ)-1<n)]

theorem model_dim {n} (hn : 2≤n) (b : Bool) :
    dimension (model n b)=2*((n:ℤ)-1)+special b := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [dim_sum,Fin.sum_univ_castSucc]
  simp only [lengthAt,model_stop,add_sub_cancel_left,Fin.val_castSucc,Fin.val_last]
  have last : (N:ℤ)=((N+1:ℕ):ℤ)-1 := by omega
  have fin := last_len hn b
  rw [←last] at fin
  rw [fin]
  have all2 : ∀ i : Fin N, lengths (N+1) b i.val=2 := fun i =>
    regular_len b (by omega) (by have := i.isLt; omega)
  simp [all2]; ring

theorem end_test {n} (hn : 2≤n) (b : Bool) (k : ℕ) :
    done (model n b) k ((n:ℤ)-1) n ↔ excess b≤k := by
  have hN : lengths n b (n:ℤ)=2 := by simp [lengths,show (0:ℤ)≠(n:ℤ)-1 by omega]
  have h := model_stop n b (n-1)
  rw [last_len hn] at h
  cases b with
  | false =>
    have ht : (n:ℤ)=stop (model n false) (n-1) := by simp [special] at h; omega
    exact ⟨fun _ => Nat.zero_le _,fun _ => terminal _ _ _ _ (Or.inr ht)⟩
  | true =>
    simp [special] at h
    cases k with
    | zero => change (_=_ ∨ _=_) ↔ 1≤0; omega
    | succ k =>
      have hs := model_stop n true n
      rw [hN] at hs
      exact ⟨fun _ => by simp [excess],fun _ => terminal _ k _ _ (Or.inr (by omega))⟩

theorem model_test {n} (hn : 2≤n) (b : Bool) (s k : ℕ) (hs : s<n) :
    done (model n b) k ((n:ℤ)-1-s) ((n:ℤ)-s) ↔ s+excess b≤k := by
  induction s generalizing k with
  | zero => simpa using end_test hn b k
  | succ s ih =>
    let u : ℤ := (n:ℤ)-1-(s+1:ℕ)
    have h : stop (model n b) u=u+2 := by rw [model_stop,regular_len b (by dsimp [u]; omega) (by dsimp [u]; omega)]
    change done (model n b) k u ((n:ℤ)-(s+1:ℕ)) ↔ _
    cases k with
    | zero => change (_=_ ∨ _=_) ↔ _; dsimp [u] at *; omega
    | succ k =>
      change done (model n b) k _ (stop _ u) ↔ _
      rw [h,show (n:ℤ)-(s+1:ℕ)=(n:ℤ)-1-s by omega,show u+2=(n:ℤ)-s by dsimp [u]; omega,ih k (by omega)]
      omega

theorem exact_model {n} (hn : 2≤n) (b : Bool) :
    dimension (model n b) ∈ dims n (n-1+excess b) := by
  refine ⟨_,rfl,locally_done (by omega) _ _ ?_, Or.inr ?_⟩
  · intro u hu hv
    let s := ((n:ℤ)-1-u).toNat
    have hs : s<n := by dsimp [s]; omega
    have h := (model_test hn b s (n-1+excess b) hs).2 (by omega)
    have e : (n:ℤ)-1-s=u := by dsimp [s]; omega
    rwa [e,show (n:ℤ)-s=u+1 by omega] at h
  · intro hk
    have h := (global_done ..).1 hk 0
    have ht := model_test hn b (n-1) (n-1+excess b-1) (by omega)
    rw [show (n:ℤ)-1-((n-1:ℕ):ℤ)=0 by omega,show (n:ℤ)-((n-1:ℕ):ℤ)=1 by omega] at ht
    have := ht.1 h
    omega
end Valley355

namespace Valley355
private theorem lower_one {n} (a : Presentation n) (i : Fin n) :
    1≤stop a i.val-i.val := by have := a.positive i.val; dsimp [stop]; omega

theorem all_lower {n} (a : Presentation n) : 2*(n:ℤ)-1 ≤ dimension a := by
  classical
  rw [dim_sum]; unfold lengthAt
  let L (i : Fin n) := stop a i.val-i.val
  change _ ≤ ∑ i : Fin n, L i
  by_cases ex : ∃ i : Fin n, L i=1
  · obtain ⟨i,hi⟩ := ex
    have HH (j : Fin n) (hj : j≠i) : 2≤L j := by
      have h := lower_one a j
      by_contra! bad
      have eqj : L j=1 := by change 1≤L j at h; omega
      have unique (p q : Fin n) (hp : L p=1) (hq : L q=1) (hpq : p.val≤q.val) : p=q := by
        have hp' := p.isLt; have hq' := q.isLt
        dsimp [L,stop] at hp hq
        have hh := a.connected p.val q.val (by omega) (by omega) (by omega) (by omega)
        exact Fin.ext (by omega)
      rcases le_total j.val i.val with h|h
      · exact hj (unique j i eqj hi h)
      · exact hj (unique i j hi eqj h).symm
    have lo : ∑ j ∈ (Finset.univ.erase i), (2:ℤ) ≤ ∑ j ∈ (Finset.univ.erase i), L j :=
      Finset.sum_le_sum fun j hj => HH j (Finset.mem_erase.mp hj).1
    have nc := i.isLt
    have ct : (Finset.univ.erase i).card=n-1 := by simp
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hi]
    simp only [Finset.sum_const,ct,nsmul_eq_mul] at lo
    omega
  · have lo : ∑ _ : Fin n, (2:ℤ) ≤ ∑ i : Fin n, L i := by
      apply Finset.sum_le_sum
      intro i _
      have h := lower_one a i; change 1≤L i at h
      have hne : L i≠1 := fun e => ex ⟨i,e⟩
      omega
    simp at lo; omega

theorem cyclic_lower {n k : ℕ} (hn : 2≤n) (a : Presentation n)
    (hg : globalLE a k) (hline : ¬globalLE a (n-1)) : 2*(n:ℤ)+1≤dimension a := by
  classical
  have two (t : ℤ) : t+2≤stop a t := by
    have hp := a.positive t
    have he : stop a t≠t+1 := fun h => hline (line_bound (by omega) a h)
    change t<stop a t at hp; omega
  have ex : ∃ i : Fin n, i.val+2<stop a i.val := by
    by_contra! small
    have reg : ∀ t : ℤ, stop a t=t+2 := by
      apply Peak355.reducePeriod (P:=fun t => stop a t=t+2) (show 0<n by omega)
      · intro r q h
        dsimp [stop] at *; rw [Peak355.deck_of a.periodic]; omega
      · intro r hr hr'
        let i : Fin n := ⟨r.toNat,by omega⟩
        have e : (i.val:ℤ)=r := by dsimp [i]; omega
        have h := small i; rw [e] at h; have := two r; omega
    have never (j : ℕ) (t : ℤ) : ¬done a j t (t+1) := by
      induction j generalizing t with
      | zero => change ¬(_=_ ∨ _=_); rw [reg]; omega
      | succ j ih =>
        change ¬done a j (t+1) (stop a t)
        rw [reg,show t+2=t+1+1 by omega]; exact ih (t+1)
    exact never k 0 ((global_done ..).1 hg 0)
  obtain ⟨i,hi⟩ := ex
  rw [dim_sum]; unfold lengthAt
  have inc : ∑ _ : Fin n, (2:ℤ) < ∑ j : Fin n, (stop a j.val-j.val) := by
    apply Finset.sum_lt_sum
    · intro j _; have := two j.val; omega
    · exact ⟨i,Finset.mem_univ _,by omega⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at inc
  omega
end Valley355

namespace Valley355

/-- At the turning point the minimum is 2n−1. -/
theorem line_minimum {n : ℕ} (hn : 2≤n) : IsLeast (dims n (n-1)) (2*(n:ℤ)-1) := by
  constructor
  · have h := exact_model hn false
    rw [model_dim hn] at h
    simpa [special,excess,show 2*((n:ℤ)-1)+1=2*n-1 by omega] using h
  · rintro _ ⟨a,rfl,_,_⟩
    exact all_lower a

/-- One global dimension later the minimum is 2n+1. -/
theorem cycle_minimum {n : ℕ} (hn : 2≤n) : IsLeast (dims n n) (2*(n:ℤ)+1) := by
  constructor
  · have h := exact_model hn true
    rw [model_dim hn] at h
    simpa [special,excess,show n-1+1=n by omega,show 2*((n:ℤ)-1)+3=2*n+1 by omega] using h
  · rintro _ ⟨a,rfl,hk,he⟩
    exact cyclic_lower hn a hk (he.resolve_left (by omega))

theorem printed_minima_false : ¬printedMinimaQuestion := by
  intro H
  have h := (H 2 1 (by decide) (by decide) _ _ (line_minimum (n:=2) (by decide))
    (cycle_minimum (n:=2) (by decide))).1 (by decide)
  omega
end Valley355

/-! A lower bound from disjoint runs of length-two projectives. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley
theorem run_twos {n} (a : Presentation n) (k : ℕ) (x : ℤ)
    (h : ∀ i : ℕ, i<k → stop a (x+i)=x+i+2) :
    done a k x (x+1) ↔ stop a (x+k)=x+k+1 := by
  induction k generalizing x with
  | zero => simp [done,eq_comm]
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.cast_zero,add_zero] at h0
    change done a k (x+1) (stop a x) ↔ _
    rw [h0,show x+2=x+1+1 by omega,ih]
    · rw [show x+1+(k:ℤ)=x+(k+1:ℕ) by omega]
    · intro i hi
      simpa only [Nat.cast_succ,add_assoc,add_comm (1:ℤ) (i:ℤ)] using h (i+1) (by omega)

theorem floor_bound {n k : ℕ} (hn : 2≤n) (hk : 0<k) (a : Presentation n)
    (hg : globalLE a k) : 2*(n:ℤ)-1+((n-2)/k:ℕ)≤dimension a := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : ℤ, ∀ j : ℕ, j<n-1 → 2≤lengthAt a (j+1+s) := by
    by_cases ex : ∃ z, stop a z=z+1
    · obtain ⟨z,hz⟩ := ex
      refine ⟨z,?_⟩
      intro j hj
      have pos := a.positive ((j:ℤ)+1+z)
      change _<stop a _ at pos
      by_contra! neg
      have eqn : stop a ((j:ℤ)+1+z)=((j:ℤ)+1+z)+1 := by unfold lengthAt at neg; omega
      have := a.connected z ((j:ℤ)+1+z) (by omega) (by omega) hz eqn
      omega
    · refine ⟨0,?_⟩
      intro j hj
      have pos := a.positive ((j:ℤ)+1+0)
      change _<stop a _ at pos
      have ne : stop a ((j:ℤ)+1+0)≠_ := fun eqn => ex ⟨_,eqn⟩
      unfold lengthAt; omega
  let L (j : ℕ) := lengthAt a (j+1+s)
  let P (t : ℕ) := ∑ j ∈ Finset.range t, L j
  have block (t : ℕ) (ht : t+k≤n-2) :
      2*(k:ℤ)<∑ i ∈ Finset.range k, L (t+i) := by
    have hit : ∃ i : ℕ, i<k ∧ 2<L (t+i) := by
      by_contra! bad
      have reg (i : ℕ) (hi : i<k) : stop a (((t:ℤ)+1+s)+i)=((t:ℤ)+1+s)+i+2 := by
        have H := hs (t+i) (by omega)
        have J := bad i hi
        unfold L lengthAt at J; unfold lengthAt at H
        rw [show ((t:ℤ)+1+s)+i=((t+i:ℕ):ℤ)+1+s by omega]; omega
      have ht' := (run_twos a k _ reg).1 ((global_done ..).1 hg _)
      have end' := hs (t+k) (by omega)
      unfold lengthAt at end'
      rw [show ((t:ℤ)+1+s)+k=((t+k:ℕ):ℤ)+1+s by omega] at ht'
      omega
    obtain ⟨i,hi,hh⟩ := hit
    have inc : ∑ _ ∈ Finset.range k, (2:ℤ)<∑ j ∈ Finset.range k,L (t+j) :=
      Finset.sum_lt_sum (fun j hj => hs _ (by have := Finset.mem_range.mp hj; omega))
        ⟨i,Finset.mem_range.mpr hi,hh⟩
    simpa [mul_comm] using inc
  have blocks (q : ℕ) (hq : q*k≤n-2) : 2*((q*k:ℕ):ℤ)+q≤P (q*k) := by
    induction q with
    | zero => simp [P]
    | succ q ih =>
      rw [Nat.succ_mul] at hq ⊢
      have prev := ih (by omega)
      have inc := block (q*k) hq
      unfold P at *; rw [Finset.sum_range_add]
      push_cast at *; omega
  let q := (n-2)/k
  have hq : q*k≤n-2 := Nat.div_mul_le_self .. 
  have base := blocks q hq
  have tail (t : ℕ) (ht : q*k+t≤n-1) : 2*((q*k+t:ℕ):ℤ)+q≤P (q*k+t) := by
    induction t with
    | zero => simpa using base
    | succ t ih =>
      have prev := ih (by omega)
      have h := hs (q*k+t) (by omega); change 2≤L _ at h
      unfold P at *; rw [←Nat.add_assoc,Finset.sum_range_succ]; push_cast at *; omega
  have full := tail (n-1-q*k) (by omega)
  rw [show q*k+(n-1-q*k)=n-1 by omega] at full
  have all : P n=dimension a := by
    unfold P; rw [←Fin.sum_univ_eq_sum_range]; exact Peak355.dim_shift a s
  have pos := a.positive (((n-1:ℕ):ℤ)+1+s)
  have last : 1≤L (n-1) := by dsimp [L,lengthAt,stop]; omega
  have total : P n=P (n-1)+L (n-1) := by
    conv_lhs => rw [show n=(n-1)+1 by omega]
    exact Finset.sum_range_succ ..
  rw [←all,total] 
  dsimp [q] at *; omega
end CorrectValley

/-! Line presentations attaining the lower bound and their simple resolutions. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley

def weight (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | m+2 => if k ∣ m+1 then 3 else 2

def level (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => m%k+1

def dist (n : ℕ) (x : ℤ) := ((-1-x)%n).toNat

theorem wrange (k s : ℕ) : 1≤weight k s ∧ weight k s≤3 := by
  cases s with
  | zero => simp [weight]
  | succ s => cases s <;> simp [weight] <;> split <;> omega

theorem wone {k s : ℕ} (h : weight k s=1) : s=0 := by
  cases s with
  | zero => rfl
  | succ s => cases s <;> simp [weight] at h <;> split at h <;> omega

theorem dzero {n : ℕ} (hn : 2≤n) {x : ℤ} (hx : dist n x=0) : (-1-x)%(n:ℤ)=0 := by
  have := Int.emod_nonneg (-1-x) (show (n:ℤ)≠0 by omega)
  unfold dist at hx; omega

def leftModel (n k : ℕ) (hn : 2≤n) : Presentation n where
  g x := x+weight k (dist n x)-n
  mono := by
    apply monotone_int_of_le_succ
    intro x
    have A := wrange k (dist n x); have B := wrange k (dist n (x+1))
    change x+weight k (dist n x)-n ≤ x+1+weight k (dist n (x+1))-n
    by_contra! bad
    have z := dzero hn (wone (show weight k (dist n (x+1))=1 by omega))
    have e : (-1-x)%(n:ℤ)=1 := by
      rw [show (-1-x)=(-1-(x+1))+1 by omega,Int.add_emod,z,zero_add,
        Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega),Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega)]
    have D : dist n x=1 := by simp [dist,e]
    rw [D] at bad; change x+2-n > _ at bad; omega
  periodic x := by
    have e : dist n (x+n)=dist n x := by simp [dist,show -1-(x+(n:ℤ))=(-1-x)-n by omega]
    rw [e]; omega
  positive x := by have := wrange k (dist n x); omega
  connected i j hij hN hi hj := by
    have zi := dzero hn (wone (show weight k (dist n i)=1 by omega))
    have zj := dzero hn (wone (show weight k (dist n j)=1 by omega))
    have hd := Int.modEq_iff_dvd.mp (show Int.ModEq (n:ℤ) (-1-j) (-1-i) from zj.trans zi.symm)
    rw [show (-1-i)-(-1-j)=j-i by omega] at hd
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

theorem ML {n k s : ℕ} (hn : 2≤n) (hs : s<n) :
    stop (leftModel n k hn) ((n:ℤ)-1-s)=((n:ℤ)-1-s)+weight k s := by
  have e : (-1-((n:ℤ)-1-s))%n=s := by
    rw [show -1-((n:ℤ)-1-s)=s-n by omega]
    simpa using Int.emod_eq_of_lt (a:=(s:ℤ)) (b:=(n:ℤ)) (by omega) (by omega)
  simp [stop,leftModel,dist,e]

theorem left_test {n k : ℕ} (hn : 2≤n) (hk : 2≤k) (s j : ℕ) (hs : s<n) :
    done (leftModel n k hn) j ((n:ℤ)-1-s) ((n:ℤ)-s) ↔ level k s≤j := by
  let a := leftModel n k hn
  induction s generalizing j with
  | zero =>
    have eqn := ML (k:=k) hn (show 0<n by omega)
    simp [weight] at eqn
    exact ⟨fun _ => Nat.zero_le _,fun _ => terminal _ _ _ _ (Or.inr (by simpa using eqn.symm))⟩
  | succ s ih =>
    let u : ℤ := (n:ℤ)-1-(s+1:ℕ)
    have e1 : (n:ℤ)-(s+1:ℕ)=u+1 := by dsimp [u]; omega
    change done a j u _ ↔ _
    rw [e1]
    have hstop : stop a u=u+weight k (s+1) := ML hn hs
    by_cases big : 0<s ∧ k∣s
    · have W : weight k (s+1)=3 := by cases s with
        | zero => omega
        | succ s => simp [weight,big.2]
      have Wprev : weight k s=2 := by
        cases s with
        | zero => omega
        | succ s =>
          cases s with
          | zero => rfl
          | succ s =>
            have hnd : ¬ k∣s+1 := by
              intro hd; have H := (Nat.dvd_add_right hd).mp big.2
              have := Nat.le_of_dvd (by decide : 0<1) H; omega
            simp [weight,hnd]
      rw [W] at hstop
      have hnext := ML (k:=k) hn (s:=s) (by omega)
      rw [Wprev,show (n:ℤ)-1-s=u+1 by dsimp [u]; omega] at hnext
      have L : level k (s+1)=1 := by simp [level,Nat.mod_eq_zero_of_dvd big.2]
      rw [L]
      cases j with
      | zero => change (_=_ ∨ _=_) ↔ 1≤0; omega
      | succ j =>
        exact ⟨fun _ => by omega, fun _ => terminal a j (u+1) (stop a u) (Or.inr (by change stop a u=stop a (u+1); change stop a _=_ at hnext; omega))⟩
    · have W : weight k (s+1)=2 := by cases s with
        | zero => rfl
        | succ s => simp [weight,show ¬ k∣s+1 by omega]
      have L : level k (s+1)=level k s+1 := by
        cases s with
        | zero => simp [level]
        | succ s =>
          have H := Nat.mod_lt s (show 0<k by omega)
          have E := Nat.add_mod s 1 k
          rw [Nat.mod_eq_of_lt (show 1<k by omega)] at E
          have H' : s%k+1<k := by
            by_contra! bad
            have Z : (s+1)%k=0 := by rw [E,show s%k+1=k by omega,Nat.mod_self]
            exact big ⟨by omega,Nat.dvd_of_mod_eq_zero Z⟩
          rw [Nat.mod_eq_of_lt H'] at E
          simp [level,E]
      rw [W] at hstop
      rw [L]
      cases j with
      | zero => change (_=_ ∨ _=_) ↔ _; omega
      | succ j =>
        change done a j (u+1) (stop a u) ↔ _
        rw [hstop,show u+1=(n:ℤ)-1-s by dsimp [u]; omega,show u+2=(n:ℤ)-s by dsimp [u]; omega]
        change done (leftModel n k hn) j _ _ ↔ _
        exact (ih j (by omega)).trans (by omega)
end CorrectValley

/-! Summing the projective lengths and proving all decreasing comparisons. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley

theorem wsum {k : ℕ} (hk : 2≤k) (m : ℕ) :
    (∑ s ∈ Finset.range (m+2),weight k s)=2*((m:ℤ)+2)-1+(m/k:ℕ) := by
  induction m with
  | zero => simp [Finset.sum_range_succ,weight]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    change _+ (if k∣m+1 then (3:ℤ) else 2)=_
    by_cases d : k∣m+1
    · rw [if_pos d,Nat.succ_div_of_dvd d]; push_cast; omega
    · rw [if_neg d,Nat.succ_div_of_not_dvd d]; push_cast; omega

theorem attain_left {n k : ℕ} (hk : 2≤k) (hkn : k<n) :
    2*(n:ℤ)-1+((n-2)/k:ℕ) ∈ dims n k := by
  let a := leftModel n k (by omega)
  refine ⟨a,?_,locally_done (by omega) _ _ ?_, Or.inr ?_⟩
  · rw [dim_sum,Fin.sum_univ_eq_sum_range (fun t : ℕ => lengthAt a t) n]
    calc
      _ = ∑ t ∈ Finset.range n, weight k (n-1-t) := by
        apply Finset.sum_congr rfl; intro t ht
        have h := Finset.mem_range.mp ht
        have H := ML (k:=k) (n:=n) (by omega) (s:=n-1-t) (by omega)
        rw [show (n:ℤ)-1-((n-1-t:ℕ):ℤ)=t by omega] at H
        dsimp [lengthAt]; change stop (leftModel n k _) _ - _ = _; omega
      _ = ∑ s ∈ Finset.range n, weight k s := by
        simpa [Nat.sub_sub] using Finset.sum_range_reflect (weight k) n
      _ = _ := by
        have H := wsum hk (n-2); rw [show n-2+2=n by omega] at H; convert H using 1 <;> omega
  · intro u hu hu'
    let s := ((n:ℤ)-1-u).toNat
    have hs : s<n := by dsimp [s]; omega
    have hl : level k s≤k := by
      cases s with
      | zero => simp [level]
      | succ q => have := Nat.mod_lt q (show 0<k by omega); simp [level]; omega
    have h := (left_test (by omega) hk s k hs).2 hl
    have e : (n:ℤ)-1-s=u := by dsimp [s]; omega
    rwa [e,show (n:ℤ)-s=u+1 by omega] at h
  · intro hg
    have h := (global_done ..).1 hg ((n:ℤ)-1-k)
    rw [show (n:ℤ)-1-k+1=(n:ℤ)-k by omega] at h
    have H := (left_test (by omega) hk k (k-1) hkn).1 h
    have L : level k k=k := by
      cases k with
      | zero => omega
      | succ k => simp [level,Nat.mod_eq_of_lt (show k<k+1 by omega)]
    omega

theorem exact_left {n k : ℕ} (hk : 2≤k) (hkn : k<n) :
    IsLeast (dims n k) (2*(n:ℤ)-1+((n-2)/k:ℕ)) :=
  ⟨attain_left hk hkn,by rintro _ ⟨a,rfl,h,_⟩; exact floor_bound (by omega) (by omega) a h⟩

theorem decreasing {n k : ℕ} (hk : 1≤k) (hn : k+1<n) {x y : ℤ}
    (hx : IsLeast (dims n k) x) (hy : IsLeast (dims n (k+1)) y) : y≤x := by
  obtain ⟨a,rfl,ha,_⟩ := hx.1
  have H := floor_bound (show 2≤n by omega) (show 0<k by omega) a ha
  have Y := hy.2 (attain_left (by omega) hn)
  have div := Nat.div_le_div_left (show k≤k+1 by omega) (show 0<k by omega) (a:=n-2)
  omega
end CorrectValley

/-! The eventual periodic orbit of the lifted endpoint map. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley
theorem s_mono {n} (a : Presentation n) : Monotone (stop a) := by
  intro u v h
  have := a.mono h; unfold stop; omega

theorem s_deck {n} (a : Presentation n) : Peak355.Deck n (stop a) := by
  intro x q; unfold stop; rw [Peak355.deck_of a.periodic]; omega

theorem s_iter_deck {n} (a : Presentation n) (m : ℕ) : Peak355.Deck n (stop a)^[m] := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih => intro t q; simp only [Function.iterate_succ_apply',ih t q]; exact s_deck a _ _

theorem s_iter {n} (a : Presentation n) (m : ℕ) (x : ℤ) :
    (stop a)^[m] x=a.g^[m] x+(m:ℤ)*n := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]; rw [s_deck a _ _]
    unfold stop; push_cast; ring

theorem even_at {n} (a : Presentation n) (m : ℕ) :
    evenLE a m ↔ ∀ x, (stop a)^[m] (x+1)=(stop a)^[m] x ∨
          (stop a)^[m] (x+1)=stop a ((stop a)^[m] x) := by
  unfold evenLE; simp only [s_iter, stop, Peak355.deck_of a.periodic _ _,Function.iterate_succ_apply']; constructor <;>
    intro h x <;> specialize h x <;> rcases h with h|h <;> omega

theorem done_succ {n} (a : Presentation n) (k : ℕ) (x y : ℤ)
    (h : done a k x y) : done a (k+1) x y := by
  induction k generalizing x y with
  | zero => exact terminal a 1 _ _ h
  | succ k ih => exact ih y (stop a x) h

theorem global_grows {n} (a : Presentation n) {k j : ℕ} (hj : k≤j) (h : globalLE a k) :
    globalLE a j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (global_done ..).2 fun t => done_succ a j _ _ ((global_done ..).1 ih t)

theorem has_even {n} (a : Presentation n) {k} (h : globalLE a k) :
    evenLE a k := by
  have := global_grows a (show k≤2*k by omega) h
  simpa [globalLE] using this

/-- A nondecreasing integral map whose jumps move to the next orbit point.
Between C(u) and C(v), its image is exactly one consecutive orbit segment. -/
theorem walk {C f : ℤ → ℤ} (h : ∀ x, C (x+1)=C x ∨ C (x+1)=f (C x))
    (u : ℤ) (s : ℕ) : ∃ j : ℕ, C (u+s)=f^[j] (C u) := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨j,hj⟩ := ih
    rcases h (u+s) with e|e
    · exact ⟨j,by rw [←hj,show u+(s+1:ℕ)=u+s+1 by omega,e]⟩
    · exact ⟨j+1,by rw [Function.iterate_succ_apply',←hj,show u+(s+1:ℕ)=u+s+1 by omega,e]⟩

/-- For a finite-degree algebra the stabilized image is indexed by the
integers, with f moving one place and translation by n moving r places. -/
structure Skeleton (n : ℕ) (f : ℤ → ℤ) where
  r : ℕ
  pos : 0<r
  P : ℤ → ℤ
  strict : StrictMono P
  period : ∀ i, P (i+r)=P i+n
  next : ∀ i, f (P i)=P (i+1)
  basin : ℤ → ℤ
  sorted : Monotone basin
  coord : ∀ i, basin (P i)=i
  equivariant : ∀ x, basin (f x)=basin x+1
  shift : ∀ x, basin (x+n)=basin x+r

theorem step_strict {f : ℤ → ℤ} (h : ∀ t, t<f t) (x : ℤ) :
    StrictMono (fun k : ℕ => f^[k] x) := by
  apply strictMono_nat_of_lt_succ; intro z
  rw [Function.iterate_succ_apply']; exact h _

theorem skeleton_exists {n} (hn : 0<n) (a : Presentation n) {k} (hg : globalLE a k) :
    Nonempty (Skeleton n (stop a)) := by
  classical
  let f := stop a
  let C := f^[k]
  have cm : Monotone C := (s_mono a).iterate k
  have S := (even_at a k).1 (has_even a hg)
  have deck := s_iter_deck a k
  let z := C 0
  have cz : C (n:ℤ)=z+n := by simpa [z,C] using deck 0 1
  have hits := walk S 0 n
  obtain ⟨r,hr⟩ := hits
  change _=f^[r] z at hr; simp only [zero_add] at hr
  have turn : f^[r] z=z+n := hr.symm.trans cz
  have rp : 0<r := by
    by_contra! bad
    rw [show r=0 by omega, Function.iterate_zero_apply] at turn
    omega
  let P (i : ℤ) := f^[((i%r).toNat)] z+(i/r)*n
  have R : (r:ℤ)≠0 := by omega
  have pp (i : ℤ) : P (i+r)=P i+n := by
    dsimp [P]; simp [Int.add_ediv_of_dvd_right (dvd_refl (r:ℤ)),Int.ediv_self R,add_mul,add_assoc]
  have nxt (i : ℤ) : f (P i)=P (i+1) := by
    let j := i%r
    have jl : 0≤j := Int.emod_nonneg _ R
    have jh : j<r := Int.emod_lt_of_pos _ (by omega)
    have E : i=j+(i/r)*r := by dsimp [j]; rw [mul_comm (i/(r:ℤ)),Int.emod_add_mul_ediv]
    have lift (v q : ℤ) : P (v+q*r)=P v+q*n := by
      dsimp [P]; simp [Int.add_mul_ediv_right _ _ R,add_mul]; ring
    have loc (t : ℤ) (h0 : 0≤t) (hr : t<r) : P t=f^[t.toNat] z := by
      simp [P,Int.emod_eq_of_lt h0 hr,Int.ediv_eq_zero_of_lt h0 hr]
    have ep : P i=P j+(i/r)*n := by conv_lhs => rw [E]; exact lift _ _
    have fd : Peak355.Deck n f := s_deck a
    rw [ep,fd _ _,show i+1=(j+1)+(i/r)*r by omega,lift,loc j jl jh]
    by_cases last : j+1=r
    · rw [last,show (r:ℤ)=0+r by omega,pp,loc 0 (by omega) (by omega)]
      have ee : j.toNat.succ=r := by omega
      rw [←Function.iterate_succ_apply' f j.toNat z,ee,turn]; simp
    · rw [loc (j+1) (by omega) (by omega),←Function.iterate_succ_apply' f j.toNat z,show (j+1).toNat=j.toNat+1 by omega]
  have strict : StrictMono P := by
    apply strictMono_int_of_lt_succ; intro i; rw [←nxt]; exact a.positive _
  have allC (x : ℤ) : ∃ j : ℤ, C x=P j := by
    let u := x%n
    have ul : 0≤u := Int.emod_nonneg _ (by omega)
    have uh : u<n := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨j,hj⟩ := walk S 0 u.toNat
    change C _=f^[j] z at hj; rw [zero_add,Int.toNat_of_nonneg ul] at hj
    have Pnat (m : ℕ) : P m=f^[m] z := by
      induction m with
      | zero => simp [P,R]
      | succ m ih => push_cast; rw [←nxt,ih,Function.iterate_succ_apply']
    refine ⟨(j:ℤ)+(x/n)*r,?_⟩
    have eqn : x=u+(x/n)*n := by dsimp [u]; rw [mul_comm (x/(n:ℤ)),Int.emod_add_mul_ediv]
    have pshift (t q : ℤ) : P (t+q*r)=P t+q*n := by
      dsimp [P]; simp [Int.add_mul_ediv_right _ _ R,add_mul]; ring
    rw [pshift,Pnat,←hj]
    conv_lhs => rw [eqn]
    exact deck _ _
  choose idx hi using allC
  have pk (i : ℤ) (h : ℕ) : f^[h] (P i)=P (i+h) := by
    induction h with
    | zero => simp
    | succ h ih => rw [Function.iterate_succ_apply',ih,nxt]; congr 1; omega
  refine ⟨⟨r,rp,P,strict,pp,nxt,fun x => idx x-k,?_,?_,?_,?_⟩⟩
  · intro x y le
    have le' := cm le
    change C x≤C y at le'; rw [hi,hi] at le'
    have := strict.le_iff_le.mp le'; dsimp only; omega
  · intro i
    have eqn := hi (P i); change f^[k] _=_ at eqn; rw [pk] at eqn
    have := strict.injective eqn; omega
  · intro x
    have eqn : C (f x)=f (C x) := (Function.iterate_succ_apply' f k x)
    rw [hi (f x),hi x,nxt] at eqn
    have := strict.injective eqn
    change idx (f x)-k=idx x-k+1
    omega
  · intro x
    have eqn := deck x 1; change C _=C x+_ at eqn
    simp only [one_mul] at eqn
    rw [hi,hi,←pp] at eqn
    have := strict.injective eqn; omega
end CorrectValley

/-! Failure of a shorter resolution supplies a transient trajectory. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley
theorem two_period {r n : ℕ} {p : ℤ → ℤ} (hp : ∀ x, p (x+r)=p x+n) (x q : ℤ) :
    p (x+q*r)=p x+q*n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [add_mul,add_mul,one_mul,one_mul,←add_assoc,hp,ih]; ring
  | pred q ih =>
    have hh := hp (x+(-(q:ℤ)-1)*r)
    rw [show x+(-(q:ℤ)-1)*r+r=x+(-(q:ℤ))*r by ring,ih] at hh
    have E : (-(q:ℤ)-1)*(n:ℤ)=(-(q:ℤ))*n-n := by ring
    omega

variable {n : ℕ} {a : Presentation n}
abbrev Sk (a : Presentation n) := Skeleton n (stop a)

theorem coords (S : Sk a) (x : ℤ) (h : ℕ) :
    S.basin ((stop a)^[h] x)=S.basin x+h := by
  induction h with
  | zero => simp
  | succ h ih => rw [Function.iterate_succ_apply',S.equivariant,ih]; omega

theorem onP (S : Sk a) (i : ℤ) (h : ℕ) : (stop a)^[h] (S.P i)=S.P (i+h) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Function.iterate_succ_apply',ih,S.next]; congr 1; omega

def aligned (S : Sk a) (h : ℕ) (x : ℤ) := (stop a)^[h] x=S.P (S.basin x+h)

theorem align_more (S : Sk a) {x h} (hh : aligned S h x) (t : ℕ) :
    aligned S (h+t) x := by
  unfold aligned at *; rw [Nat.add_comm,Function.iterate_add_apply,hh,onP]
  congr 1; omega

theorem skeleton_step (S : Sk a) (x : ℤ) :
    S.basin x≤S.basin (x+1) ∧ S.basin (x+1)≤S.basin x+1 := by
  refine ⟨S.sorted (by omega),?_⟩
  by_contra! h
  have E := S.coord (S.basin x+1)
  have H := S.sorted.reflect_lt (show S.basin x<S.basin (S.P (S.basin x+1)) by omega)
  have J := S.sorted.reflect_lt (show S.basin (S.P (S.basin x+1))<S.basin (x+1) by omega)
  omega

theorem even_align (S : Sk a) (h : ℕ) : evenLE a h ↔ ∀ x, aligned S h x := by
  rw [even_at]
  constructor
  · intro jumps x
    let i := S.basin x-1
    have pre := S.sorted.reflect_lt (show S.basin (S.P i)<S.basin x by rw [S.coord]; dsimp [i]; omega)
    obtain ⟨t,H⟩ := walk jumps (S.P i) (x-S.P i).toNat
    rw [show S.P i+((x-S.P i).toNat:ℤ)=x by omega,onP,onP] at H
    have eqn := congrArg S.basin H
    rw [coords,S.coord] at eqn
    exact H.trans (congrArg S.P eqn.symm)
  · intro H x
    have one := skeleton_step S x
    have A := H x; have B := H (x+1); unfold aligned at A B
    rw [A,B,S.next]
    rcases (show S.basin (x+1)=S.basin x ∨ S.basin (x+1)=S.basin x+1 by omega) with h|h
    · left; rw [h]
    · right; congr 1; omega

structure Segment (a : Presentation n) (S : Sk a) (D : ℕ) where
  x : ℤ
  reaches : aligned S D x
  deep : ∀ j, j<D → ¬aligned S j x

theorem extract_segment (S : Sk a) {D k : ℕ} (hd : 0<D) (hk : 2*(D-1)<k)
    (hg : globalLE a k) (he : ¬globalLE a (k-1)) : Nonempty (Segment a S D) := by
  classical
  have fail : ¬evenLE a (D-1) := by
    intro H
    apply he
    apply global_grows a (k:=2*(D-1)) (by omega)
    simpa [globalLE] using H
  rw [even_align S] at fail
  push Not at fail
  obtain ⟨u,hu⟩ := fail
  have end' := (even_align S _).1 (has_even a hg) u
  have ex : ∃ j, aligned S j u := ⟨_,end'⟩
  let t := Nat.find ex
  have ht : aligned S t u := Nat.find_spec ex
  have early (j) (hj : j<t) : ¬aligned S j u := Nat.find_min ex hj
  have tD : D≤t := by
    by_contra! bad
    have HH := align_more S ht (D-1-t)
    rw [show t+(D-1-t)=D-1 by omega] at HH; contradiction
  let x := (stop a)^[t-D] u
  have combine (j : ℕ) : aligned S j x ↔ aligned S (j+(t-D)) u := by
    unfold aligned; rw [Function.iterate_add_apply]; dsimp [x]; rw [coords,show S.basin u+(t-D:ℕ)+j=S.basin u+(j+(t-D):ℕ) by omega]; simp
  refine ⟨⟨x,(combine D).2 (by rwa [show D+(t-D)=t by omega]),?_⟩⟩
  intro j hj H
  exact early (j+(t-D)) (by omega) ((combine j).1 H)
end CorrectValley

/-! Distinct residue classes on the periodic orbit and transient trajectory. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley
variable {n D : ℕ} {a : Presentation n} {S : Sk a}
def orbit (T : Segment a S D) (j : ℕ) := (stop a)^[j] T.x

theorem trace_step (T : Segment a S D) (j : ℕ) : stop a (orbit T j)=orbit T (j+1) :=
  (Function.iterate_succ_apply' ..).symm

theorem tr_coord (T : Segment a S D) (j : ℕ) : S.basin (orbit T j)=S.basin T.x+j := coords .. 
theorem unequalP (T : Segment a S D) {j} (hj : j<D) (i q : ℤ) :
    orbit T j≠S.P i+q*n := by
  intro H
  rw [←two_period S.period] at H
  have E := congrArg S.basin H
  rw [tr_coord,S.coord] at E
  exact T.deep j hj (H.trans (congrArg S.P E.symm))

theorem tr_distinct (T : Segment a S D) {i j} (hi : i<D) (hj : j<D) {q : ℤ}
    (H : orbit T i=orbit T j+q*n) : i=j := by
  have go (i j : ℕ) (q : ℤ) (hij : i<j) (hD : j<D) (h : orbit T i=orbit T j+q*n) : False := by
    have E := congrArg ((stop a)^[D-j]) h
    rw [s_iter_deck a _ _ _] at E
    have comp (m l : ℕ) : (stop a)^[m] (orbit T l)=orbit T (m+l) := (Function.iterate_add_apply ..).symm
    rw [comp,comp,show D-j+j=D by omega] at E
    have ep : orbit T D=S.P (S.basin T.x+D) := T.reaches
    rw [ep] at E
    exact unequalP T (by omega) _ _ E
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (go _ _ _ h hj H)
  · exact h
  · exact False.elim (go _ _ (-q) h hi (by rw [H,neg_mul]; omega))

def sample (T : Segment a S D) (i : ℕ) := if i<S.r then S.P i else orbit T (i-S.r)

theorem samples_separate (T : Segment a S D) {i j : ℕ} (hi : i<S.r+D) (hj : j<S.r+D)
    {q : ℤ} (H : sample T i=sample T j+q*n) : i=j := by
  unfold sample at H
  split at H <;> rename_i A <;> split at H <;> rename_i B
  · rw [←two_period S.period] at H
    have E := S.strict.injective H
    have hq := congrArg (fun z : ℤ => z%S.r) E
    simp only [Int.add_mul_emod_self_right] at hq
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hq
    omega
  · exact False.elim (unequalP T (j:=j-S.r) (by omega) i (-q) (by rw [H,neg_mul]; omega))
  · exact False.elim (unequalP T (j:=i-S.r) (by omega) j q H)
  · have J := tr_distinct T (i:=i-S.r) (j:=j-S.r) (by omega) (by omega) H
    omega

theorem subcollection (n m : ℕ) (hn : 0<n) (points : ℕ → ℤ) (F : ℤ → ℤ)
    (shift : ∀ x q : ℤ, F (x+q*n)=F x) (pos : ∀ x, 0≤F x)
    (separate : ∀ i j : ℕ, i<m → j<m → ∀ q : ℤ, points i=points j+q*n → i=j) :
    m≤n ∧ (∑ i ∈ Finset.range m,F (points i))≤∑ j : Fin n,F j.val := by
  let g (i : ℕ) : Fin n := ⟨((points i)%n).toNat,by
    have := Int.emod_lt_of_pos (points i) (show 0<(n:ℤ) by omega); omega⟩
  have repr (i : ℕ) : points i=(g i).val+((points i)/n)*n := by
    have pos' := Int.emod_nonneg (points i) (show (n:ℤ)≠0 by omega)
    change points i=((((points i)%(n:ℤ)).toNat:ℤ))+((points i)/n)*n
    rw [Int.toNat_of_nonneg pos',mul_comm (points i/(n:ℤ)),Int.emod_add_mul_ediv]
  have inj : Set.InjOn g (Finset.range m) := by
    intro i hi j hj eqn
    apply separate i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ((points i)/n-(points j)/n)
    have H := repr i; rw [eqn] at H; have J := repr j
    rw [sub_mul]; omega
  have card := Finset.card_le_card_of_injOn (t:=Finset.univ) g (fun _ _ => Finset.mem_univ _) inj
  refine ⟨by simpa using card,?_⟩
  calc
    _ = ∑ i ∈ Finset.range m,F (g i).val := by
      apply Finset.sum_congr rfl; intro i _
      conv_lhs => rw [repr i,shift]
    _ = ∑ v ∈ (Finset.range m).image g,F v.val := (Finset.sum_image (f:=fun v : Fin n => F v.val) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro i _ _; exact pos _)

theorem trace_budget (T : Segment a S D) (hn : 0<n) :
    S.r+D≤n ∧ (n:ℤ)+orbit T D-orbit T 0≤dimension a := by
  have hp (x q : ℤ) : lengthAt a (x+q*n)=lengthAt a x := by unfold lengthAt; rw [s_deck a _ _]; omega
  have H := subcollection n (S.r+D) hn (sample T) (lengthAt a) hp
    (fun x => by have := a.positive x; dsimp [lengthAt,stop]; omega)
    (fun _ _ hi hj _ h => samples_separate T hi hj h)
  have ps (m : ℕ) : (∑ i ∈ Finset.range m,lengthAt a (S.P i))=S.P m-S.P 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold lengthAt; rw [S.next]; push_cast; omega
  have vs (m : ℕ) : (∑ i ∈ Finset.range m,lengthAt a (orbit T i))=orbit T m-orbit T 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold lengthAt; rw [trace_step]; omega
  have cost := H.2
  rw [←dim_sum,Finset.sum_range_add] at cost
  have first : (∑ i ∈ Finset.range S.r,lengthAt a (sample T i))=_ :=
    Finset.sum_congr rfl (fun i hi => congrArg (lengthAt a) (if_pos (Finset.mem_range.mp hi) : sample T i=S.P i))
  rw [first,ps] at cost
  simp only [sample,show ∀ i : ℕ, ¬S.r+i<S.r by omega,if_false,Nat.add_sub_cancel_left] at cost
  rw [vs] at cost
  have p0 := S.period 0; simp only [zero_add] at p0
  exact ⟨H.1,by omega⟩
end CorrectValley

/-! Counting trajectory vertices in an intermediate fiber. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley
variable {n D : ℕ} {a : Presentation n} {S : Sk a}
theorem floor_exists (S : Sk a) (j : ℤ) : ∃ x, IsLeast {t : ℤ | S.basin t=j} x := by
  apply BddBelow.exists_isLeast_of_nonempty
  · refine ⟨S.P (j-1),?_⟩
    intro x hx; change S.basin x=j at hx
    exact (S.sorted.reflect_lt (show S.basin (S.P (j-1))<S.basin x by rw [S.coord,hx]; omega)).le
  · exact ⟨S.P j,S.coord j⟩
noncomputable def base (S : Sk a) (j : ℤ) := Classical.choose (floor_exists S j)
theorem basic (S : Sk a) (j : ℤ) : IsLeast {t : ℤ | S.basin t=j} (base S j) := Classical.choose_spec _
theorem inCol (S : Sk a) {x j : ℤ} (h : S.basin x=j) :
    base S j≤x ∧ x<base S (j+1) := by
  have e : S.basin (base S (j+1))=j+1 := (basic ..).1
  exact ⟨(basic ..).2 h,S.sorted.reflect_lt (by omega)⟩

def width (D r h : ℕ) : ℕ := 2+h/r+(D-1-h)/r

theorem col_bound (T : Segment a S D) (h : ℕ) (hh : h<D) :
    (width D S.r h:ℤ) ≤base S (S.basin T.x+h+1)-base S (S.basin T.x+h) := by
  classical
  let r := S.r
  have pos : 0<r := S.pos
  let A := h/r
  let B := (D-1-h)/r
  let j : ℤ := S.basin T.x+h
  let idx (p : ℕ) := h%r+p*r
  let C (p : ℕ) := orbit T (idx p)+((A:ℤ)-p)*n
  have eqn (p : ℕ) : (idx p:ℤ) = h+((p:ℤ)-A)*r := by
    have E := Nat.mod_add_div h r
    dsimp [idx,A]; push_cast; rw [sub_mul]
    have EE : (h%r:ℕ)+(h/r)*r=h := by simpa [Nat.mul_comm r] using E
    have e := congrArg (fun v : ℕ => (v:ℤ)) EE
    push_cast at e; omega
  have ok (p : ℕ) (hp : p≤A+B) : idx p<D := by
    have h0 := Nat.mod_add_div h r
    have h1 := Nat.div_mul_le_self (D-1-h) r
    have h2 := Nat.mul_le_mul_right r hp
    dsimp [idx,A,B] at *; rw [Nat.add_mul] at h2; rw [Nat.mul_comm r] at h0; omega
  have coord (p : ℕ) : S.basin (C p)=j := by
    dsimp [C,j]; rw [two_period S.shift,tr_coord,eqn,sub_mul,sub_mul]; dsimp [r] at *; omega
  let loc (p : ℕ) := if p=A+B+1 then S.P j else C p
  let box := Finset.Ico (base S j) (base S (j+1))
  have inc : Set.MapsTo loc (Finset.range (A+B+2)) box := by
    intro p hp; apply Finset.mem_Ico.mpr
    apply inCol; dsimp [loc]; split <;> first | exact S.coord _ | exact coord _
  have inj : Set.InjOn loc (Finset.range (A+B+2)) := by
    intro p hp v hv e
    have pmax := Finset.mem_range.mp hp; have vmax := Finset.mem_range.mp hv
    dsimp [loc] at e; split at e <;> rename_i e1 <;> split at e <;> rename_i e2
    · omega
    · have H := unequalP T (ok v (by omega)) j (-((A:ℤ)-v))
      apply False.elim; apply H; rw [e,neg_mul]; dsimp [C]; omega
    · have H := unequalP T (ok p (by omega)) j (-((A:ℤ)-p))
      apply False.elim; apply H; rw [←e,neg_mul]; dsimp [C]; omega
    · have Z := tr_distinct T (ok p (by omega)) (ok v (by omega)) (q:=(p:ℤ)-v) (by
        dsimp [C] at e; rw [sub_mul,sub_mul] at e; rw [sub_mul]; omega)
      dsimp [idx] at Z
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel Z)
  have c := Finset.card_le_card_of_injOn loc inc inj
  dsimp [box] at c; rw [Finset.card_range,Int.card_Ico] at c
  change ((2+A+B:ℕ):ℤ)≤base S (j+1)-base S j
  have L := inCol S (S.coord j); omega

def Q (r m : ℕ) := ∑ i ∈ Finset.range m, i/r
def oddCost (n r D : ℕ) : ℤ := n+2*(D:ℤ)-1+Q r (D-1)+Q r D
def evenCost (n r D : ℕ) : ℤ := n+2*(D:ℤ)+Q r D+Q r (D+1)
end CorrectValley

/-! Summing across the fibers gives a universal lower bound. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley
theorem middle_sum {r D : ℕ} (hd : 0<D) :
    (∑ t ∈ Finset.range (D-1), width D r (t+1)) =
      2*(D-1)+Q r D+Q r (D-1) := by
  have A : (∑ t ∈ Finset.range (D-1), (t+1)/r)=Q r D := by
    unfold Q; conv_rhs => rw [show D=D-1+1 by omega,Finset.sum_range_succ']
    simp
  have B : (∑ t ∈ Finset.range (D-1),(D-1-(t+1))/r)=Q r (D-1) := by
    have hh := Finset.sum_range_reflect (fun t => t/r) (D-1)
    unfold Q; rw [←hh]; apply Finset.sum_congr rfl; intro t ht; congr 1; omega
  simp only [width,Finset.sum_add_distrib,A,B,Finset.sum_const,Finset.card_range,smul_eq_mul]; omega

theorem universal_high_lower {n D k : ℕ} (hn : 0<n) (hd : 0<D) (hk : 2*(D-1)<k)
    (a : Presentation n) (hg : globalLE a k) (he : ¬globalLE a (k-1)) :
    D<n ∧ oddCost n (n-D) D ≤dimension a := by
  obtain ⟨S⟩ := skeleton_exists hn a hg
  obtain ⟨T⟩ := extract_segment S hd hk hg he
  have budget := trace_budget T hn
  have rd := budget.1; have pos := S.pos
  let J := S.basin T.x
  have accum (z : ℕ) (hz : z≤D-1) :
      (∑ t ∈ Finset.range z,(width D S.r (t+1):ℤ)) ≤base S (J+1+z)-base S (J+1) := by
    induction z with
    | zero => simp
    | succ z ih =>
      have prev := ih (by omega)
      have h := col_bound T (z+1) (by omega)
      change _≤base S (J+(z+1:ℕ)+1)-base S (J+(z+1:ℕ)) at h
      rw [show J+(z+1:ℕ)=J+1+z by omega,show J+1+z+1=J+1+(z+1:ℕ) by omega] at h
      rw [Finset.sum_range_succ]; omega
  have top := accum (D-1) le_rfl
  rw [show J+1+((D-1:ℕ):ℤ)=J+D by omega,←Nat.cast_sum,middle_sum hd] at top
  have l := (inCol S (tr_coord T 0)).2; have u := (inCol S (tr_coord T D)).1
  change _<base S (J+(0:ℕ)+1) at l; simp only [Nat.cast_zero,add_zero] at l
  change base S (J+D)≤_ at u
  have Qle (m : ℕ) : Q (n-D) m≤Q S.r m := by
    apply Finset.sum_le_sum; intro i hi; exact Nat.div_le_div_left (by omega) pos
  have q1 := Qle (D-1); have q2 := Qle D
  obtain ⟨_,bd⟩ := budget
  unfold oddCost
  push_cast at top
  exact ⟨by omega,by omega⟩
end CorrectValley

/-! A periodic line of fibers with r cycle vertices and D transient vertices. -/
open scoped BigOperators
namespace CorrectValley.Grid
def phase (r : ℕ) (i : ℤ) := (i%r).toNat
def cnt (r D t : ℕ) := (D-1-t)/r+1
def partialWidth (r D h : ℕ) : ℤ := ∑ t ∈ Finset.range h,((cnt r D t:ℤ)+1)
def start (r D : ℕ) (i : ℤ) := partialWidth r D (phase r i)+(i/r)*(r+D:ℕ)

theorem phprop {r : ℕ} (hr : 0<r) (i : ℤ) :
    phase r i<r ∧ (phase r i:ℤ)=i%r := by
  have h := Int.emod_nonneg i (show (r:ℤ)≠0 by omega)
  have j := Int.emod_lt_of_pos i (show (0:ℤ)<r by omega)
  unfold phase; omega

theorem cnt_iff {r D t u : ℕ} (hr : 0<r) (ht : t<r) (hD : r≤D) :
    u<cnt r D t ↔ t+u*r<D := by
  unfold cnt; rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le hr]; omega

theorem count_class {r D t : ℕ} (hr : 0<r) (hD : r≤D) (ht : t<r) :
    ((Finset.range D).filter (fun i => i%r=t)).card=cnt r D t := by
  apply Eq.symm
  rw [←Finset.card_range (cnt r D t)]
  apply Finset.card_bij (fun j _ => t+j*r)
  · intro j hj
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr ((cnt_iff hr ht hD).1 (Finset.mem_range.mp hj)),by simp [Nat.mod_eq_of_lt ht]⟩
  · intro _ _ _ _ h; exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)
  · intro v hv
    obtain ⟨hv,H⟩ := Finset.mem_filter.mp hv
    have E := Nat.mod_add_div v r
    rw [H,Nat.mul_comm r] at E
    exact ⟨v/r,Finset.mem_range.mpr ((cnt_iff hr ht hD).2 (by rw [E]; exact Finset.mem_range.mp hv)),E⟩

theorem prefix_end {r D : ℕ} (hr : 0<r) (hD : r≤D) : partialWidth r D r=(r+D:ℕ) := by
  have total := Finset.sum_fiberwise_of_maps_to (s:=Finset.range D) (t:=Finset.range r)
    (g:=fun i => i%r) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hr)) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range] at total
  have cardEq : (∑ t ∈ Finset.range r,cnt r D t)=D := by
    conv_rhs => rw [←total]
    apply Finset.sum_congr rfl; intro t ht
    exact (count_class hr hD (Finset.mem_range.mp ht)).symm
  unfold partialWidth; rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : (∑ t ∈ Finset.range r,cnt r D t)+r=r+D)

theorem period {r D : ℕ} (hr : 0<r) (i : ℤ) (q : ℤ) : start r D (i+q*r)=start r D i+q*(r+D:ℕ) := by
  simp [start,phase,Int.add_mul_ediv_right _ _ (by omega : (r:ℤ)≠0),add_mul]; ring

theorem step {r D : ℕ} (hr : 0<r) (hD : r≤D) (i : ℤ) :
    start r D (i+1)=start r D i+(cnt r D (phase r i):ℤ)+1 := by
  let p := phase r i
  have hp := phprop hr i
  have E : i=(p:ℤ)+(i/r)*r := by dsimp [p]; rw [hp.2,mul_comm (i/(r:ℤ)),Int.emod_add_mul_ediv]
  have loc (t : ℕ) (ht : t<r) : start r D t=partialWidth r D t := by
    simp [start,phase,Int.ediv_eq_zero_of_lt (by omega : 0≤(t:ℤ)) (by omega : (t:ℤ)<r),
      Int.emod_eq_of_lt (by omega : 0≤(t:ℤ)) (by omega : (t:ℤ)<r)]
  have end' : start r D r=partialWidth r D r := by
    have H := period (D:=D) hr 0 1
    rw [prefix_end hr hD]; simpa [start,phase,partialWidth,Int.ediv_self (by omega : (r:ℤ)≠0)] using H
  have l (t : ℕ) (ht : t≤r) : start r D t=partialWidth r D t := by rcases ht.eq_or_lt with h|h; subst t; exact end'; exact loc t h
  have hleft := period (D:=D) hr (p+1:ℕ) (i/r)
  rw [show ((p+1:ℕ):ℤ)+i/r*r=i+1 by omega,l _ (by dsimp [p]; omega)] at hleft
  have hright := period (D:=D) hr p (i/r)
  rw [←E,loc _ hp.1] at hright
  rw [hleft,hright]; unfold partialWidth; rw [Finset.sum_range_succ]; dsimp [p]; ring

theorem strict {r D : ℕ} (hr : 0<r) (hD : r≤D) : StrictMono (start r D) := by
  apply strictMono_int_of_lt_succ; intro i; rw [step hr hD]; omega

theorem start0 (r D : ℕ) : start r D 0=0 := by simp [start,phase,partialWidth]
theorem col_exists {r D : ℕ} (hr : 0<r) (hD : r≤D) (x : ℤ) :
    ∃ i : ℤ, start r D i≤x ∧ x<start r D (i+1) := by
  let B := start r D
  have hB := strict hr hD
  have plus (t : ℕ) : (t:ℤ)≤B t := by
    induction t with
    | zero => simp [B,start0]
    | succ t ih => have H := hB (show (t:ℤ)<(t+1:ℕ) by omega); change B _<B _ at H; omega
  have neg (t : ℕ) : B (-(t:ℤ))≤ -(t:ℤ) := by
    induction t with
    | zero => simp [B,start0]
    | succ t ih => have H := hB (show -((t+1:ℕ):ℤ)< -(t:ℤ) by omega); change B _<B _ at H; omega
  let X : Set ℤ := {i | B i≤x}
  have bd : BddAbove X := by
    refine ⟨x.toNat,?_⟩; intro i hi; change B i≤x at hi
    by_contra! h
    have H := hB h
    have P := plus x.toNat; change B _<B _ at H; omega
  have ne : X.Nonempty := ⟨-((-x).toNat:ℤ),by change B _≤x; have := neg (-x).toNat; omega⟩
  obtain ⟨i,hi⟩ := bd.exists_isGreatest_of_nonempty ne
  exact ⟨i,hi.1,by by_contra! bad; have := hi.2 (show i+1∈X from bad); omega⟩

noncomputable def column {r D : ℕ} (hr : 0<r) (hD : r≤D) (x : ℤ) := Classical.choose (col_exists hr hD x)
theorem within {r D : ℕ} (hr : 0<r) (hD : r≤D) (x : ℤ) :
    start r D (column hr hD x)≤x ∧ x<start r D (column hr hD x+1) := Classical.choose_spec (col_exists hr hD x)
theorem identify {r D : ℕ} (hr : 0<r) (hD : r≤D) {i x : ℤ}
    (h : start r D i≤x ∧ x<start r D (i+1)) : column hr hD x=i := by
  have H := within hr hD x; have st := strict hr hD
  by_contra! bad; rcases lt_or_gt_of_ne bad with lt|gt
  · have := st.monotone (show column hr hD x+1≤i by omega); omega
  · have := st.monotone (show i+1≤column hr hD x by omega); omega
end CorrectValley.Grid

/-! Coordinates for the two orders of vertices within each fiber. -/
open scoped BigOperators
namespace CorrectValley.Grid
variable {r D : ℕ}
def valid (r D : ℕ) (i : ℤ) (j : ℕ) := j=D ∨ (j<D ∧ j%r=phase r i)
def rank (r D : ℕ) (i : ℤ) (j : ℕ) := if j=D then cnt r D (phase r i) else j/r
def point (b : Bool) (r D : ℕ) (i : ℤ) (j : ℕ) :=
  start r D i + (if b then (rank r D i j:ℤ) else (cnt r D (phase r i):ℤ)-rank r D i j)

theorem rep (j r : ℕ) : j=j%r+(j/r)*r := by rw [Nat.mul_comm (j/r),Nat.mod_add_div]
theorem vRank {i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) :
    rank r D i j≤cnt r D (phase r i) ∧ (rank r D i j=cnt r D (phase r i) ↔ j=D) := by
  rcases v with h|⟨h,w⟩
  · simp [rank,h]
  · have E := rep j r; rw [w] at E
    have L := (cnt_iff hr (phprop hr i).1 hD).2 (show phase r i+(j/r)*r<D by omega)
    simp [rank,ne_of_lt h,ne_of_lt L,L.le]

theorem rank_lt {i j v} (hr : 0<r) (hD : r≤D) (J : valid r D i j) (V : valid r D i v) :
    rank r D i j<rank r D i v ↔ j<v := by
  by_cases je : j=D
  · have A := (vRank hr hD V).1; have B : v≤D := V.elim (fun e=>e.le) (fun p=>p.1.le)
    have e : rank r D i j=cnt r D (phase r i) := by simp [rank,je]
    omega
  by_cases ve : v=D
  · have A := vRank hr hD J; have B : j<D := (J.resolve_left je).1
    have e : rank r D i v=cnt r D (phase r i) := by simp [rank,ve]
    omega
  obtain ⟨hj,E⟩ := J.resolve_left je
  obtain ⟨hv,F⟩ := V.resolve_left ve
  have p := rep j r; have q := rep v r; rw [E] at p; rw [F] at q
  simp only [rank,if_neg je,if_neg ve]
  constructor
  · intro h; have := Nat.mul_lt_mul_of_pos_right h hr; omega
  · intro h; by_contra! bad; have := Nat.mul_le_mul_right r bad; omega

theorem point_col {b i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) :
    column hr hD (point b r D i j)=i := by
  apply identify hr hD
  have R := (vRank hr hD v).1; rw [step hr hD]; cases b <;> simp [point] <;> omega

theorem point_inj {b i j v} (hr : 0<r) (hD : r≤D) (J : valid r D i j) (V : valid r D i v)
    (e : point b r D i j=point b r D i v) : j=v := by
  have A := rank_lt hr hD J V; have B := rank_lt hr hD V J
  cases b <;> simp [point] at e <;> omega

theorem point_surj (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :
    ∃ j, valid r D (column hr hD x) j ∧ point b r D (column hr hD x) j=x := by
  let i := column hr hD x
  let c := cnt r D (phase r i)
  let z := x-start r D i
  have H := within hr hD x; change _≤x ∧ x<start r D (i+1) at H
  rw [step hr hD] at H
  let u := (if b then z else (c:ℤ)-z).toNat
  have hu : u≤c := by dsimp [u,z,c,i] at *; cases b <;> simp <;> omega
  have good (j : ℕ) (e : rank r D i j=u) : point b r D i j=x := by
    unfold point; rw [e]; dsimp [u,z,c,i] at *; cases b <;> simp <;> omega
  by_cases eqn : u=c
  · exact ⟨D,Or.inl rfl,good D (by simp [rank,eqn,c])⟩
  · let j := phase r i+u*r
    have hj : j<D := (cnt_iff hr (phprop hr i).1 hD).1 (by change u<c; omega)
    have jmod : j%r=phase r i := by simp [j,Nat.mod_eq_of_lt (phprop hr i).1]
    refine ⟨j,Or.inr ⟨hj,jmod⟩,good j ?_⟩
    simp [rank,ne_of_lt hj,j,Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt (phprop hr i).1]

noncomputable def age (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :=
  Classical.choose (point_surj b hr hD x)
theorem age_spec (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :
    valid r D (column hr hD x) (age b hr hD x) ∧ point b r D (column hr hD x) (age b hr hD x)=x :=
  Classical.choose_spec (point_surj b hr hD x)
theorem age_point {b i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) :
    age b hr hD (point b r D i j)=j := by
  have E := age_spec b hr hD (point b r D i j)
  rw [point_col hr hD v] at E
  exact point_inj hr hD E.1 v E.2

theorem phase_add (hr : 0<r) (i : ℤ) : phase r (i+1)=(phase r i+1)%r := by
  have A := (phprop hr (i+1)).2; have B := (phprop hr i).2
  apply Int.ofNat_inj.mp
  push_cast; rw [A,B,Int.emod_add_emod]
theorem vnext {i j} (hr : 0<r) (v : valid r D i j) : valid r D (i+1) (min D (j+1)) := by
  by_cases h : D≤j+1
  · exact Or.inl (min_eq_left h)
  · rw [min_eq_right (by omega)]
    rcases v with e|⟨_,E⟩
    · omega
    · exact Or.inr ⟨by omega,by rw [phase_add hr,Nat.add_mod,Nat.add_mod (phase r i),E,Nat.mod_eq_of_lt (phprop hr i).1]⟩

noncomputable def next (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :=
  point b r D (column hr hD x+1) (min D (age b hr hD x+1))
theorem next_point {b i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) :
    next b hr hD (point b r D i j)=point b r D (i+1) (min D (j+1)) := by
  simp only [next,point_col hr hD v,age_point hr hD v]
theorem vshift {i j} (q : ℤ) : valid r D (i+q*r) j ↔ valid r D i j := by simp [valid,phase]
theorem ptshift {b i j} (hr : 0<r) (q : ℤ) :
    point b r D (i+q*r) j=point b r D i j+q*(r+D:ℕ) := by
  unfold point; rw [period hr]; simp [rank,phase]; ring
end CorrectValley.Grid

/-! The successor maps give connected Kupisch presentations. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley.Grid
variable {r D : ℕ}
theorem columns_mono (hr : 0<r) (hD : r≤D) : Monotone (column hr hD) := by
  intro x y xy
  have X := within hr hD x; have Y := within hr hD y
  by_contra! bad
  have H := (strict hr hD).monotone (show column hr hD y+1≤column hr hD x by omega)
  omega
theorem col_lt {x y : ℤ} (hr : 0<r) (hD : r≤D) (h : column hr hD x<column hr hD y) : x<y :=
  (columns_mono hr hD).reflect_lt h
theorem next_col (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :
    column hr hD (next b hr hD x)=column hr hD x+1 :=
  point_col hr hD (vnext hr (age_spec b hr hD x).1)
theorem next_mono (b : Bool) (hr : 0<r) (hD : r≤D) : Monotone (next b hr hD) := by
  intro x y h
  rcases ((columns_mono hr hD) h).eq_or_lt with eqn|lt
  · let i := column hr hD x
    let j := age b hr hD x
    let v := age b hr hD y
    obtain ⟨J,X⟩ := age_spec b hr hD x
    obtain ⟨V,Y⟩ := age_spec b hr hD y
    rw [←eqn] at V Y
    change valid r D i j at J; change valid r D i v at V
    change point b r D i j=x at X; change point b r D i v=y at Y
    have E := rank_lt hr hD J V; have F := rank_lt hr hD V J
    have J' := vnext hr J; have V' := vnext hr V
    have E' := rank_lt hr hD J' V'; have F' := rank_lt hr hD V' J'
    rw [←X,←Y,next_point hr hD J,next_point hr hD V]
    cases b <;> simp only [point,Bool.false_eq_true,if_false,if_true] at * <;> omega
  · apply le_of_lt; apply col_lt hr hD; rw [next_col,next_col]; omega

theorem next_periodic (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :
    next b hr hD (x+(r+D:ℕ))=next b hr hD x+(r+D:ℕ) := by
  obtain ⟨j,v,e⟩ := point_surj b hr hD x
  let i := column hr hD x
  change valid r D i j at v; change point b r D i j=x at e
  have pt (u : ℤ) (t : ℕ) : point b r D (u+r) t=point b r D u t+(r+D:ℕ) := by simpa using ptshift (b:=b) (i:=u) (j:=t) (D:=D) hr 1
  have v' : valid r D (i+r) j := by simpa using (vshift (r:=r) (D:=D) (i:=i) (j:=j) 1).2 v
  rw [←e,←pt,next_point hr hD v',next_point hr hD v,show i+r+1=i+1+r by omega,pt]

theorem single_gap (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ)
    (one : next b hr hD x=x+1) : age b hr hD x=D-1 ∧ age b hr hD x<D := by
  let i := column hr hD x; let j := age b hr hD x
  obtain ⟨v,H⟩ := age_spec b hr hD x
  change valid r D i j at v; change point b r D i j=x at H
  have l := within hr hD x
  have l' := within hr hD (next b hr hD x)
  rw [next_col] at l'
  have A : x+1=start r D (i+1) := by change _≤x ∧ x<start r D (i+1) at l; change start r D (i+1)≤_ ∧ _ at l'; omega
  have B : point b r D (i+1) (min D (j+1))=start r D (i+1) := one.trans A
  have C : point b r D i j +1=start r D i+cnt r D (phase r i)+1 := by rw [H,A,step hr hD]
  have W := vRank hr hD v; have V := vRank hr hD (vnext hr v)
  have z : 0<cnt r D (phase r i) := Nat.succ_pos _
  have z' : 0<cnt r D (phase r (i+1)) := Nat.succ_pos _
  change j=D-1 ∧ j<D
  have jm : j≤D := v.elim (fun e => e.le) (fun h => h.1.le)
  cases b with
  | false =>
    simp only [point,Bool.false_eq_true,if_false] at B C
    have E : min D (j+1)=D := V.2.mp (by omega)
    have jj : j≠D := fun e => by have := W.2.mpr e; omega
    omega
  | true =>
    simp only [point,if_true] at B C
    have eqn : j=D := W.2.mp (by omega)
    have EE : min D (j+1)=D := by omega
    have := V.2.mpr EE
    omega

noncomputable def alg (b : Bool) (r D : ℕ) (hr : 0<r) (hD : r≤D) : Presentation (r+D) where
  g x := next b hr hD x-(r+D:ℕ)
  mono := by intro x y h; exact sub_le_sub_right (next_mono b hr hD h) _
  periodic x := by rw [next_periodic]; omega
  positive x := by
    have z := next_col b hr hD x
    have := col_lt hr hD (show column hr hD x<column hr hD (next b hr hD x) by omega)
    omega
  connected x y xy yx X Y := by
    have U := single_gap b hr hD x (by omega)
    have V := single_gap b hr hD y (by omega)
    let i := column hr hD x; let h := column hr hD y
    have J := age_spec b hr hD x; have K := age_spec b hr hD y
    have jv := J.1.resolve_left (ne_of_lt U.2)
    have kv := K.1.resolve_left (ne_of_lt V.2)
    have E : phase r i=phase r h := by dsimp [i,h]; rw [←jv.2,←kv.2,U.1,V.1]
    have I := congrArg (fun v : ℕ => (v:ℤ)) E
    change (phase r i:ℤ)=phase r h at I
    rw [(phprop hr i).2,(phprop hr h).2] at I
    obtain ⟨q,eqn⟩ := Int.modEq_iff_dvd.mp (show Int.ModEq (r:ℤ) i h from I)
    have same : h=i+q*r := by rw [mul_comm] at eqn; omega
    have ex := J.2; have ey := K.2
    change point b r D i _=x at ex; change point b r D h _=y at ey
    rw [U.1] at ex; rw [V.1,same,ptshift hr,ex] at ey
    have div : ((r+D:ℕ):ℤ) ∣ y-x := ⟨q,by rw [mul_comm]; omega⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) div; omega

theorem alg_stop {b i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) :
    stop (alg b r D hr hD) (point b r D i j)=point b r D (i+1) (min D (j+1)) := by
  change ((r+D:ℕ):ℤ)+(next b hr hD (point b r D i j)-(r+D:ℕ))=_
  rw [next_point hr hD v]; omega

noncomputable def skel (b : Bool) (hr : 0<r) (hD : r≤D) : Sk (alg b r D hr hD) where
  r := r
  pos := hr
  P i := point b r D i D
  strict := by intro i j h; apply col_lt hr hD; rw [point_col hr hD (Or.inl rfl),point_col hr hD (Or.inl rfl)]; exact h
  period i := by simpa using ptshift (D:=D) (i:=i) (j:=D) (b:=b) hr 1
  next i := by rw [alg_stop hr hD (Or.inl rfl),min_eq_left (by omega)]
  basin := column hr hD
  sorted := columns_mono hr hD
  coord i := point_col hr hD (Or.inl rfl)
  equivariant x := by
    obtain ⟨j,v,e⟩ := point_surj b hr hD x
    conv_lhs => rw [←e,alg_stop hr hD v,point_col hr hD (vnext hr v)]
  shift x := by
    obtain ⟨j,v,e⟩ := point_surj b hr hD x
    let i := column hr hD x
    have q := ptshift (D:=D) (i:=i) (j:=j) (b:=b) hr 1
    simp only [one_mul] at q
    change point b r D i j=x at e
    rw [e] at q; rw [←q,point_col hr hD (by simpa using (vshift 1).2 v)]
end CorrectValley.Grid

/-! The two fiber orders give consecutive odd and even global dimensions. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley
theorem odd_at {n} (a : Presentation n) (m : ℕ) : oddLE a m ↔
    ∀ x, (stop a)^[m] (x+1)=(stop a)^[m+1] x ∨ (stop a)^[m+1] x=(stop a)^[m+1] (x+1) := by
  unfold oddLE; simp only [s_iter,Nat.cast_succ,add_mul,one_mul]
  constructor <;> intro H x <;> specialize H x <;> rcases H with H|H <;> omega
namespace Grid
variable {r D : ℕ}
theorem iter_pt {b i j} (hr : 0<r) (hD : r≤D) (v : valid r D i j) (h : ℕ) :
   (stop (alg b r D hr hD))^[h] (point b r D i j)=point b r D (i+h) (min D (j+h)) ∧ valid r D (i+h) (min D (j+h)) := by
  induction h with
  | zero =>
    have e : j≤D := v.elim (fun u=>u.le) (fun p=>p.1.le)
    simpa [min_eq_right e] using v
  | succ h ih =>
    rw [Function.iterate_succ_apply',ih.1,alg_stop hr hD ih.2]
    have h' := vnext hr ih.2
    rw [show i+h+1=i+(h+1:ℕ) by omega,show min D (min D (j+h)+1)=min D (j+(h+1)) by omega] at h' ⊢
    exact ⟨rfl,h'⟩

theorem rootV (r D : ℕ) (hD : 0<D) : valid r D 0 0 := Or.inr ⟨hD,by simp [phase]⟩

noncomputable def maxTrace (b : Bool) (hr : 0<r) (hD : r≤D) :
    Segment (alg b r D hr hD) (skel b hr hD) D where
  x := point b r D 0 0
  reaches := by
    unfold aligned
    change _=point b r D (column hr hD _+D) D
    rw [point_col hr hD (rootV r D (by omega)),(iter_pt hr hD (rootV r D (by omega)) D).1]; simp
  deep j hj := by
    unfold aligned
    change ¬ _=point b r D (column hr hD _+j) D
    have V := iter_pt (b:=b) hr hD (rootV r D (by omega)) j
    rw [point_col hr hD (rootV r D (by omega)),V.1]
    intro e
    have H := point_inj hr hD V.2 (Or.inl rfl) e
    omega

theorem iter_all (b : Bool) (hr : 0<r) (hD : r≤D) (x : ℤ) :
    (stop (alg b r D hr hD))^[D] x=point b r D (column hr hD x+D) D := by
  obtain ⟨j,v,e⟩ := point_surj b hr hD x
  conv_lhs => rw [←e,(iter_pt hr hD v D).1,min_eq_left (by omega)]

theorem odd_good (hr : 0<r) (hD : r≤D) : oddLE (alg false r D hr hD) (D-1) := by
  rw [odd_at]
  intro x
  rw [show D-1+1=D by omega,iter_all,iter_all]
  let i := column hr hD x
  have E := skeleton_step (skel false hr hD) x
  change i≤column hr hD (x+1) ∧ column hr hD (x+1)≤i+1 at E
  rcases (show column hr hD (x+1)=i ∨ column hr hD (x+1)=i+1 by omega) with same|new
  · right; rw [same]
  · left
    have X := within hr hD x
    have Y := within hr hD (x+1)
    rw [new] at Y
    have st : x+1=start r D (i+1) := by change _≤x ∧ x<start r D (i+1) at X; omega
    have p : point false r D (i+1) D=start r D (i+1) := by simp [point,rank]
    conv_lhs => rw [st,←p,(iter_pt hr hD (Or.inl rfl) (D-1)).1]
    rw [min_eq_left (by omega)]
    change point false r D _ D=point false r D (i+D) D
    congr 1; omega

theorem even_bad_prev (hr : 0<r) (hD : r≤D) : ¬oddLE (alg true r D hr hD) (D-1) := by
  intro H
  let T := maxTrace true hr hD
  have x0 : T.x=start r D 0 := by simp [T,maxTrace,point,rank,show 0≠D by omega]
  have xp : point true r D (-1) D=T.x-1 := by
    have W := step hr hD (-1); rw [show (-1:ℤ)+1=0 by decide] at W
    rw [x0]; simp [point,rank]; omega
  have xcol : column hr hD T.x=0 := point_col hr hD (rootV r D (by omega))
  have HH := (odd_at _ _).1 H (T.x-1)
  rw [sub_add_cancel,show D-1+1=D by omega] at HH
  have prev : (stop (alg true r D hr hD))^[D] (T.x-1)=point true r D (-1+D) D := by
    rw [←xp,(iter_pt hr hD (Or.inl rfl) D).1,min_eq_left (by omega)]
  rw [prev,iter_all,xcol] at HH
  rcases HH with h|h
  · apply T.deep (D-1) (by omega)
    change _=point true r D (column hr hD T.x+(D-1:ℕ)) D
    rw [xcol,show (0:ℤ)+((D-1:ℕ):ℤ)= -1+D by omega]; exact h
  · have eqn := congrArg (column hr hD) h
    rw [point_col hr hD (Or.inl rfl),point_col hr hD (Or.inl rfl)] at eqn; omega

theorem membership (b : Bool) (hr : 0<r) (hD : r≤D) :
    dimension (alg b r D hr hD) ∈ dims (r+D) (if b then 2*D else 2*D-1) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    have G : globalLE (alg false r D hr hD) (2*(D-1)+1) := by
      simpa [globalLE,show (2*(D-1)+1)%2=1 by omega,show (2*(D-1)+1)/2=D-1 by omega] using odd_good hr hD
    let T := maxTrace false hr hD
    refine ⟨_,rfl,by rwa [show 2*D-1=2*(D-1)+1 by omega],Or.inr ?_⟩
    intro h
    rw [show 2*D-1-1=2*(D-1) by omega] at h
    have E : evenLE (alg false r D hr hD) (D-1) := by simpa [globalLE] using h
    exact T.deep _ (by omega) ((even_align _ _).1 E T.x)
  | true =>
    simp only [if_true]
    refine ⟨_,rfl,?_,Or.inr ?_⟩
    · have H := (even_align (skel true hr hD) D).2 (iter_all true hr hD)
      simpa [globalLE] using H
    · intro H
      rw [show 2*D-1=2*(D-1)+1 by omega] at H
      exact even_bad_prev hr hD (by simpa [globalLE,show (2*(D-1)+1)%2=1 by omega,show (2*(D-1)+1)/2=D-1 by omega] using H)
end Grid
end CorrectValley

/-! Summation over all vertices when the trajectory and the cycle exhaust a period. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley
variable {n D : ℕ} {a : Presentation n} {S : Sk a}
theorem complete_sum (n m : ℕ) (hn : 0<n) (points : ℕ → ℤ) (F : ℤ → ℤ)
    (shift : ∀ x q : ℤ, F (x+q*n)=F x) (pos : ∀ x, 0≤F x)
    (full : m=n) (separate : ∀ i j : ℕ, i<m → j<m → ∀ q : ℤ, points i=points j+q*n → i=j) :
    (∑ i ∈ Finset.range m,F (points i))=∑ j : Fin n,F j.val := by
  let g (i : ℕ) : Fin n := ⟨((points i)%n).toNat,by
    have := Int.emod_lt_of_pos (points i) (show 0<(n:ℤ) by omega); omega⟩
  have repr (i : ℕ) : points i=(g i).val+((points i)/n)*n := by
    have pos' := Int.emod_nonneg (points i) (show (n:ℤ)≠0 by omega)
    change points i=((((points i)%(n:ℤ)).toNat:ℤ))+((points i)/n)*n
    rw [Int.toNat_of_nonneg pos',mul_comm (points i/(n:ℤ)),Int.emod_add_mul_ediv]
  have inj : Set.InjOn g (Finset.range m) := by
    intro i hi j hj eqn
    apply separate i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ((points i)/n-(points j)/n)
    have H := repr i; rw [eqn] at H; have J := repr j
    rw [sub_mul]; omega
  have un : (Finset.range m).image g=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn inj,Finset.card_range]; simpa using full
  calc
    _ = ∑ i ∈ Finset.range m,F (g i).val := by
      apply Finset.sum_congr rfl; intro i _
      conv_lhs => rw [repr i,shift]
    _ = ∑ v ∈ (Finset.range m).image g,F v.val := (Finset.sum_image (f:=fun v : Fin n => F v.val) inj).symm
    _ = _ := by rw [un]

theorem trace_cost (T : Segment a S D) (hn : 0<n) (full : S.r+D=n) :
    (n:ℤ)+orbit T D-orbit T 0=dimension a := by
  have hp (x q : ℤ) : lengthAt a (x+q*n)=lengthAt a x := by unfold lengthAt; rw [s_deck a _ _]; omega
  have H := complete_sum n (S.r+D) hn (sample T) (lengthAt a) hp
    (fun x => by have := a.positive x; dsimp [lengthAt,stop]; omega)
    full (fun _ _ hi hj _ h => samples_separate T hi hj h)
  have ps (m : ℕ) : (∑ i ∈ Finset.range m,lengthAt a (S.P i))=S.P m-S.P 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold lengthAt; rw [S.next]; push_cast; omega
  have vs (m : ℕ) : (∑ i ∈ Finset.range m,lengthAt a (orbit T i))=orbit T m-orbit T 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold lengthAt; rw [trace_step]; omega
  have cost := H
  rw [←dim_sum,Finset.sum_range_add] at cost
  have first : (∑ i ∈ Finset.range S.r,lengthAt a (sample T i))=_ :=
    Finset.sum_congr rfl (fun i hi => congrArg (lengthAt a) (if_pos (Finset.mem_range.mp hi) : sample T i=S.P i))
  rw [first,ps] at cost
  simp only [sample,show ∀ i : ℕ, ¬S.r+i<S.r by omega,if_false,Nat.add_sub_cancel_left] at cost
  rw [vs] at cost
  have p0 := S.period 0; simp only [zero_add] at p0
  omega
end CorrectValley

/-! Exact dimensions of the two comparison algebras. -/
open OMA.S_mo_355705 Valley355
open scoped BigOperators
namespace CorrectValley.Grid
variable {r D : ℕ}
theorem phase_nat (r h : ℕ) : phase r h=h%r := by unfold phase; rw [←Int.natCast_mod,Int.toNat_natCast]
theorem cnt_at (hr : 0<r) {h : ℕ} (hH : h<D) : cnt r D (phase r h)+1=width D r h := by
  rw [phase_nat]; unfold cnt width
  have e := rep h r
  have E : D-1-h%r=(D-1-h)+(h/r)*r := by omega
  rw [E,Nat.add_mul_div_right _ _ hr]; omega
theorem cnt_end (hr : 0<r) (hD : r≤D) : cnt r D (phase r D)=D/r := by
  rw [phase_nat]; have e := rep D r
  have A : ¬D/r<cnt r D (D%r) := fun l => (Nat.lt_irrefl D) (by simpa only [←e] using (cnt_iff hr (Nat.mod_lt D hr) hD).1 l)
  have Q : 1≤D/r := (Nat.le_div_iff_mul_le hr).2 (by simpa using hD)
  have E : D%r+(D/r-1)*r<D := by
    have h := Nat.sub_mul (D/r) 1 r
    have R := Nat.mul_le_mul_right r Q; simp only [one_mul] at *
    omega
  have K := (cnt_iff hr (Nat.mod_lt D hr) hD).2 E; omega

theorem gap_sum (hr : 0<r) (hD : r≤D) (t z : ℕ) (hz : t+z≤D) :
    start r D (t+z:ℕ)-start r D t=∑ j ∈ Finset.range z,(width D r (t+j):ℤ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h := ih (by omega)
    have s := step hr hD (t+z:ℕ); have w := cnt_at hr (show t+z<D by omega)
    rw [Finset.sum_range_succ]
    rw [show ((t+(z+1):ℕ):ℤ)=((t+z:ℕ):ℤ)+1 by omega]
    omega

theorem wide_sum : (∑ j ∈ Finset.range D,width D r j)=2*D+2*Q r D := by
  unfold width Q
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_reflect (fun t=>t/r) D]
  simp; ring

theorem dimension_exact (b : Bool) (hr : 0<r) (hD : r≤D) :
    dimension (alg b r D hr hD)=if b then evenCost (r+D) r D else oddCost (r+D) r D := by
  let T := maxTrace b hr hD
  have E := trace_cost T (by omega) rfl
  have h (q : ℕ) : orbit T q=point b r D q (min D q) := by
    change (stop (alg b r D hr hD))^[q] (point b r D 0 0)=_
    simpa using (iter_pt (b:=b) hr hD (rootV r D (by omega)) q).1
  rw [h D,h 0,min_self,min_eq_right (Nat.zero_le _)] at E
  simp only [point,rank,if_pos rfl,if_neg (show 0≠D by omega),Nat.zero_div,Nat.cast_zero,
    phase_nat,Nat.zero_mod,sub_zero,add_zero] at E
  have ph0 : phase r 0=0 := by simp [phase]
  simp only [if_true,ph0,sub_self,add_zero] at E
  cases b with
  | false =>
    have M := gap_sum hr hD 1 (D-1) (by omega)
    rw [show 1+(D-1)=D by omega,←Nat.cast_sum] at M
    have C : (∑ j ∈ Finset.range (D-1),width D r (1+j))=∑ j ∈ Finset.range (D-1),width D r (j+1) := by simp [Nat.add_comm]
    rw [C,middle_sum (by omega)] at M
    have W := step hr hD 0; simp [phase] at W
    simp only [Bool.false_eq_true,if_false] at E ⊢
    unfold oddCost; push_cast at M; omega
  | true =>
    have M := gap_sum hr hD 0 D (by omega)
    simp only [zero_add,←Nat.cast_sum,wide_sum] at M
    have C := cnt_end hr hD; rw [phase_nat] at C
    have Qstep : Q r (D+1)=Q r D + D/r := Finset.sum_range_succ ..
    simp only [if_true] at E ⊢
    unfold evenCost; rw [Qstep]; push_cast at M ⊢; omega
end CorrectValley.Grid

/-! A hereditary line provides a witness in degree one. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley

def hereditary (n : ℕ) (hn : 2≤n) : Presentation n where
  g t := (t/n)*n
  mono := by
    intro x y h
    exact mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by omega : 0<(n:ℤ)) h) (by omega)
  periodic x := by rw [Int.add_ediv_of_dvd_right (dvd_refl (n:ℤ)),Int.ediv_self (by omega : (n:ℤ)≠0),add_mul,one_mul]
  positive t := by
    have H := Int.emod_add_mul_ediv t n; have J := Int.emod_lt_of_pos t (show 0<(n:ℤ) by omega)
    rw [mul_comm (n:ℤ)] at H; omega
  connected i j hij hji hi hj := by
    have hd : (n:ℤ) ∣ j-i := ⟨j/n-i/n,by rw [mul_sub,mul_comm (n:ℤ),mul_comm (n:ℤ)]; omega⟩
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

theorem one_exists {n : ℕ} (hn : 2≤n) : (dims n 1).Nonempty := by
  let a := hereditary n hn
  have O : oddLE a 0 := by
    apply Peak355.odd_local (by omega) a 0
    intro t ht ht'
    change t+1 = (n:ℤ)+(t/n)*n ∨ (t/n)*n=((t+1)/n)*n
    rw [Int.ediv_eq_zero_of_lt ht ht',zero_mul,add_zero]
    by_cases H : t+1<n
    · right; rw [Int.ediv_eq_zero_of_lt (by omega) H,zero_mul]
    · left; omega
  refine ⟨_,a,rfl,by simpa [globalLE] using O,Or.inr ?_⟩
  intro H
  have he : evenLE a 0 := by simpa [globalLE] using H
  have ht := he 0
  change (0:ℤ)+1=0 ∨ (0:ℤ)+1=n+(0/(n:ℤ))*n at ht
  simp at ht; omega
end CorrectValley

/-! Comparison at every adjacent pair and existence of the minima. -/
open OMA.S_mo_355705 Valley355
namespace CorrectValley
theorem high_witness {n D : ℕ} (hd : D<n) (hw : n-D≤D) (b : Bool) :
    (if b then evenCost n (n-D) D else oddCost n (n-D) D) ∈ dims n (if b then 2*D else 2*D-1) := by
  have H := Grid.membership b (r:=n-D) (by omega) hw
  rw [Grid.dimension_exact] at H
  rwa [show n-D+D=n by omega] at H

theorem increasing {n k : ℕ} (hn : 2≤n) (hk : n-1≤k) (hmax : k+1≤2*n-2) {x y : ℤ}
    (hx : IsLeast (dims n k) x) (hy : IsLeast (dims n (k+1)) y) : x≤y := by
  by_cases mid : k=n-1
  · subst k
    rw [show n-1+1=n by omega] at hy
    have ex := hx.unique (line_minimum hn); have ey := hy.unique (cycle_minimum hn); omega
  obtain ⟨a,rfl,hglob,prev⟩ := hy.1
  have he : ¬globalLE a (k+1-1) := prev.resolve_left (by omega)
  by_cases odd : k%2=1
  · let D := k/2+1
    have kd : k=2*D-1 := by dsimp [D]; omega
    have end' := universal_high_lower (by omega : 0<n) (D:=D) (by omega) (k:=k+1) (by omega) a hglob he
    have W := high_witness (n:=n) (D:=D) (by omega) (by omega) false
    simp only [Bool.false_eq_true,if_false,←kd] at W
    exact (hx.2 W).trans end'.2
  · let m := k/2
    have eqn : k=2*m := by dsimp [m]; omega
    have H := universal_high_lower (by omega : 0<n) (D:=m+1) (by omega) (k:=k+1) (by omega) a hglob he
    have W := high_witness (n:=n) (D:=m) (by omega) (by omega) true
    simp only [if_true,←eqn] at W
    apply (hx.2 W).trans
    apply le_trans _ H.2
    have monoQ (d : ℕ) : Q (n-m) d ≤ Q (n-(m+1)) d := by
      apply Finset.sum_le_sum; intro i hi; exact Nat.div_le_div_left (by omega) (by omega)
    have A := monoQ m; have B := monoQ (m+1)
    unfold oddCost evenCost; simp only [Nat.add_sub_cancel]; push_cast; omega

theorem min_exists {n k : ℕ} (hn : 2≤n) (hk : 1≤k) (hK : k≤2*n-2) : ∃ x, IsLeast (dims n k) x := by
  apply BddBelow.exists_isLeast_of_nonempty
  · refine ⟨2*(n:ℤ)-1,?_⟩
    rintro _ ⟨a,rfl,_,_⟩; exact all_lower a
  · by_cases small : k<n
    · by_cases one : k=1
      · subst k; exact one_exists hn
      · exact ⟨_,attain_left (by omega) small⟩
    · by_cases odd : k%2=1
      · let D := k/2+1
        have H := high_witness (n:=n) (D:=D) (by dsimp [D]; omega) (by dsimp [D]; omega) false
        simpa only [Bool.false_eq_true,if_false,show 2*D-1=k by dsimp [D]; omega] using (show (dims n (2*D-1)).Nonempty from ⟨_,H⟩)
      · have H := high_witness (n:=n) (D:=k/2) (by omega) (by omega) true
        exact ⟨_,by simpa only [if_true,show 2*(k/2)=k by omega] using H⟩

/-- Corrected Question 1. Every minimum exists. The decreasing comparisons
have k<n−1 and the increasing comparisons have n−1≤k. -/
theorem corrected_minima : ∀ n : ℕ, 2≤n →
    (∀ k, 1≤k → k≤2*n-2 → ∃ x, IsLeast (dims n k) x) ∧
    ∀ k, 1≤k → k+1≤2*n-2 → ∀ x y : ℤ,
      IsLeast (dims n k) x → IsLeast (dims n (k+1)) y →
      (k<n-1 → y≤x) ∧ (n-1≤k → x≤y) := by
  intro n hn
  refine ⟨fun _ => min_exists hn,?_⟩
  intro k hk hk' x y hx hy
  exact ⟨fun h => decreasing hk (by omega) hx hy,fun h => increasing hn h hk' hx hy⟩
end CorrectValley

theorem OMA.solution : type_of% @OMA.S_mo_355705.main :=
  ⟨CorrectValley.corrected_minima, Peak355.maxima⟩
