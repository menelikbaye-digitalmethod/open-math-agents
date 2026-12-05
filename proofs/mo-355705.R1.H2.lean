import OMAReductions.R_mo_355705_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Int.SuccPred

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

theorem OMA.solution : OMA.R_mo_355705_R1.H2 := Peak355.maxima
