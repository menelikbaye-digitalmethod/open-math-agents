import OMAReductions.R_OeisA261307_conjecture_R1

-- Reduction OeisA261307.conjecture.R1.H1.R1 of step OeisA261307.conjecture.R1.H1
-- Credit: @git-xuan

namespace OMA.R_OeisA261307_conjecture_R1_H1_R1

open OeisA261307
open OMA.R_OeisA261307_conjecture_R1

theorem constant_gcd (n x : ℕ) :
    Nat.gcd x (7*n+6) = Nat.gcd x (7*(n+x)+6) := by
  rw [show 7*(n+x)+6 = (7*n+6)+7*x by omega,Nat.gcd_add_mul_right_right]

theorem last_segment (n : ℕ) (hn : 2<n) (hx : 0<a n) :
    ∃ i t : ℕ, 0 < i ∧ n=i+1+t ∧ a (i+1)=a n+t ∧
      (a i=0 ∨ 1<Nat.gcd (a i) (7*i+6)) ∧
      ∀ s : ℕ, 0<s → s≤t → Nat.Coprime (a n+s) (7*(n+a n)+6) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases base : n=2
    · subst n
      exact ⟨2,0,by decide,rfl,rfl,Or.inl (by decide),by omega⟩
    have prev : 2<n := by omega
    by_cases hz : a n=0
    · exact ⟨n,0,by omega,rfl,rfl,Or.inl hz,by omega⟩
    have hp : 0<a n := by omega
    let g := Nat.gcd (a n) (7*n+6)
    have gp : 0<g := Nat.gcd_pos_of_pos_left _ hp
    by_cases gu : g=1
    · have dec := positive_step n (by omega) hp
      change a (n+1)=a n-g at dec
      have up : a n=a (n+1)+1 := by omega
      obtain ⟨i,t,pi,tim,val,kind,clear⟩ := ih prev hp
      refine ⟨i,t+1,pi,by omega,by omega,kind,?_⟩
      intro s hs hst
      have stable : 7*(n+1+a (n+1))+6=7*(n+a n)+6 := by omega
      rw [stable]
      by_cases first : s=1
      · subst s
        rw [←up]
        exact (constant_gcd n (a n)).symm.trans gu
      · have eq : a (n+1)+s=a n+(s-1) := by omega
        rw [eq]
        exact clear _ (by omega) (by omega)
    · exact ⟨n,0,by omega,rfl,rfl,Or.inr (show 1<g by omega),by omega⟩

theorem previous_multiple {x t b r : ℕ} (hr : 1<r) (div : r∣b)
    (clear : ∀ s : ℕ, 0<s → s≤t → Nat.Coprime (x+s) b) : t<r := by
  by_contra! wide
  have modlt := Nat.mod_lt x (by omega : 0<r)
  have h := clear (r-x%r) (by omega) (by omega)
  have hd : r∣x+(r-x%r) := by
    refine ⟨x/r+1,?_⟩
    have split := Nat.mod_add_div x r
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have one := Nat.dvd_gcd hd div
  rw [h.gcd_eq_one,Nat.dvd_one] at one
  omega

theorem restart_small {i t x k : ℕ} (hx : 1<x) (hv : 7*i+6=x+t)
    (factor : k*x=7*(i+1+t)+6)
    (clear : ∀ s : ℕ, 0<s → s≤t → Nat.Coprime (x+s) ((k+7)*x)) :
    i+1+t≤33 := by
  have tx := previous_multiple hx (dvd_mul_left x (k+7)) clear
  have tk := previous_multiple (by omega : 1<k+7) (dvd_mul_right (k+7) x) clear
  have rel : k*x=x+8*t+7 := by omega
  have ku : k<9 := by
    by_contra! h
    have := Nat.mul_le_mul_right x h
    omega
  have kl : 2≤k := by
    by_contra! h
    have := Nat.mul_le_mul_right x (show k≤1 by omega)
    omega
  have := Nat.mul_le_mul_right x kl
  omega

theorem small_has_no_abrupt : ∀ n : Fin 34, 2<n.val → 1<a n.val → ¬a n.val∣7*n.val+6 := by
  decide +kernel

theorem parity_sum (n : ℕ) (hn : 2<n) : (n+a n)%2=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases base : n=2
    · subst n
      decide
    have prev := ih (by omega)
    by_cases zero : a n=0
    · rw [restart_value n (by omega) zero]
      omega
    have hp : 0<a n := by omega
    let g := Nat.gcd (a n) (7*n+6)
    have ge : g≤a n := Nat.gcd_le_left _ hp
    have oddg : g%2=1 := by
      by_contra! ne
      have ev : 2∣g := by omega
      have da := ev.trans (Nat.gcd_dvd_left (a n) (7*n+6))
      have db := ev.trans (Nat.gcd_dvd_right (a n) (7*n+6))
      omega
    rw [positive_step n (by omega) hp]
    change (n+1+(a n-g))%2=1
    omega

theorem lag_divisor {i t x k g : ℕ} (factor : k*x=7*(i+1+t)+6)
    (old : g∣7*i+6) (post : g∣x+t) : g∣(k+7)*t+7 := by
  have all : g∣k*(x+t) := post.trans (dvd_mul_left _ _)
  have split : k*(x+t)=(7*i+6)+((k+7)*t+7) := by
    rw [Nat.mul_add] 
    nlinarith only [factor]
  rw [split] at all
  exact (Nat.dvd_add_right old).mp all

def H1 : Prop :=
  ∀ i x t k : ℕ, 0 < i → 1<x → 0<t → Even k → Odd x →
    let g := Nat.gcd (a i) (7*i+6)
    1<g → a i=x+t+g → k*x=7*(i+1+t)+6 → g∣(k+7)*t+7 →
    t<x.minFac → t<(k+7).minFac →
    (∀ s : ℕ, 0<s → s≤t → Nat.Coprime (x+s) ((k+7)*x)) →
    x.Prime → Nat.Prime (k*x+7)

def H2 : Prop :=
  ∀ i x t k : ℕ, 0 < i → 1<x → 0<t → Even k → Odd x →
    let g := Nat.gcd (a i) (7*i+6)
    1<g → a i=x+t+g → k*x=7*(i+1+t)+6 → g∣(k+7)*t+7 →
    t<x.minFac → t<(k+7).minFac →
    (∀ s : ℕ, 0<s → s≤t → Nat.Coprime (x+s) ((k+7)*x)) →
    ¬x.Prime → t^2<x → Nat.Prime (k*x+7)

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1.H1 := by
  intro primeCase compCase n hn hx divides
  let x := a n
  change 1<x at hx
  obtain ⟨k,hk⟩ := divides
  have factor : k*x=7*n+6 := by rw [Nat.mul_comm]; exact hk.symm
  obtain ⟨i,t,hi,tim,hval,kind,clear⟩ := last_segment n hn (by omega)
  change a (i+1)=x+t at hval
  have pot : 7*(n+a n)+6=(k+7)*x := by
    rw [Nat.add_mul,factor]
    dsimp [x]
    omega
  rw [pot] at clear
  change ∀ s : ℕ, 0<s → s≤t → Nat.Coprime (x+s) ((k+7)*x) at clear
  have fi : k*x=7*(i+1+t)+6 := tim ▸ factor
  have nz : a i ≠ 0 := by
    intro zero
    have hv := restart_value i hi zero
    have small := restart_small hx (hv.symm.trans hval) fi clear
    exact small_has_no_abrupt ⟨n,by omega⟩ hn hx ⟨k,hk⟩
  let g := Nat.gcd (a i) (7*i+6)
  have jump : 1<g := kind.resolve_left nz
  have prev := positive_step i hi (by omega)
  change a (i+1)=a i-g at prev
  have le : g≤a i := Nat.gcd_le_left _ (by omega)
  have start : a i=x+t+g := by omega
  have divisor : g∣x+t := by
    have old := Nat.gcd_dvd_left (a i) (7*i+6)
    change g∣a i at old
    rw [start] at old
    exact (Nat.dvd_add_left (dvd_refl g)).mp old
  have old : g∣7*i+6 := Nat.gcd_dvd_right _ _
  have lg := lag_divisor fi old divisor
  have pos : 0<t := by
    by_contra! no
    have z : t=0 := by omega
    rw [z,mul_zero,zero_add] at lg
    have six : g∣6 := (Nat.dvd_add_right (lg.trans (dvd_mul_right 7 i))).mp old
    have one := Nat.dvd_gcd lg six
    change g∣1 at one
    have := Nat.dvd_one.mp one
    omega
  have par := parity_sum n hn
  change (n+x)%2=1 at par
  have px : x%2=1 := by
    by_contra! h
    have two : 2∣x := by omega
    have even := two.trans (dvd_mul_left x k)
    rw [factor] at even
    omega
  have kpar : k%2=0 := by
    have fm := congrArg (·%2) factor
    simpa [Nat.mul_mod,px,show (7*n+6)%2=0 by omega] using fm
  have tx := previous_multiple (Nat.minFac_prime (by omega : x≠1)).one_lt
    ((Nat.minFac_dvd x).trans (dvd_mul_left x (k+7))) clear
  have tk := previous_multiple (Nat.minFac_prime (by omega : k+7≠1)).one_lt
    ((Nat.minFac_dvd (k+7)).trans (dvd_mul_right (k+7) x)) clear
  have same : 7*(n+1)+6=k*x+7 := by omega
  rw [same]
  by_cases xp : x.Prime
  · exact primeCase i x t k hi hx pos (Nat.even_iff.mpr kpar) (Nat.odd_iff.mpr px)
      jump start fi lg tx tk clear xp
  · have sq := Nat.minFac_sq_le_self (by omega : 0<x) xp
    have strict := Nat.pow_lt_pow_left tx (by decide : (2:ℕ)≠0)
    exact compCase i x t k hi hx pos (Nat.even_iff.mpr kpar) (Nat.odd_iff.mpr px)
      jump start fi lg tx tk clear xp (strict.trans_le sq)

end OMA.R_OeisA261307_conjecture_R1_H1_R1

