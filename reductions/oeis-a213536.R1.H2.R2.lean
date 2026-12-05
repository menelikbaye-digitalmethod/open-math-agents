import OMAReductions.R_oeis_a213536_R1

namespace OMA.R_oeis_a213536_R1_H2_R2
open OMA.S_oeis_a213536

/- The recurrence lower bound and its parity invariant below use the argument
   in Mapika's merged reduction oeis-a213536.R1, PR 92267. -/
private theorem wall {b c g t : ℤ} (hb : (b=6 ∧ g≠3) ∨ (b=8 ∧ g≠5))
    (hc : c=7 ∨ c=3) (hg : 0<g) (odd : g%2=1) (ht : 0≤t)
    (even : t%2=0) (dvd : g ∣ t-(b-c)) : g≤t+1 := by
  by_contra! no
  have small : g < 7 → False := by
    intro hh
    have cases : g=3 ∨ g=5 := by omega
    rcases hb with ⟨rfl,hn⟩|⟨rfl,hn⟩ <;> rcases hc with rfl|rfl <;> rcases cases with rfl|rfl <;> omega
  have hSeven : 7≤g := le_of_not_gt small
  have lo : 0≤t-(b-c) ∨ 0≤-(t-(b-c)) := by omega
  have range : -g < t-(b-c) ∧ t-(b-c)<g := by rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hc with rfl|rfl <;> omega
  have eq : t-(b-c)=0 := by
    rcases lo with hp|hn
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hp range.2 dvd
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt hn (by omega : -(t-(b-c))<g) (by obtain ⟨k,hk⟩ := dvd; exact ⟨-k, by rw [hk, mul_neg]⟩)
      omega
  rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hc with rfl|rfl <;> omega



private theorem odd_dvd_eight {g : ℕ} (odd : g%2=1) (h : g ∣ 8) : g=1 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 8) h
  have poss : g=1 ∨ g=3 ∨ g=5 ∨ g=7 := by omega
  rcases poss with rfl|rfl|rfl|rfl <;> omega


private theorem period_data {N P : ℕ} (pos : 0<P) (per : ∀ n, N≤n → d (n+P)=d n) :
    30∣P ∧ (∀ j, 2*j+14≤a (j+1)) ∧ (∀ j, a (j+1)%2=j%2) ∧
    (∀ j, a (j+2)=a (j+1)+d (j+2)) ∧
    (∀ j, d (j+2)=Nat.gcd (if j%2=0 then j+7 else j+3) (a (j+1))) := by
  let raw (j : ℕ) := a (j+1)
  let arg (j : ℕ) := if j%2=0 then j+7 else j+3
  let jump (j : ℕ) := Nat.gcd (arg j) (raw j)
  have step (j : ℕ) : raw (j+1) = raw j + jump j := by
    change a (j+2) = a (j+1) + _
    rw [a]
    simp [jump,arg,raw]
  have when_hit {j : ℕ} (hp : j%2=0) (e : raw j = 2*j+14) :
      jump j=j+7 := by
    unfold jump arg
    rw [if_pos hp,e,show 2*j+14 = (j+7)*2 by omega,Nat.gcd_mul_right_right]
  have invariant (j : ℕ) : 2*j+14 ≤ raw j ∧ raw j%2 = j%2 := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      have pos : 0 < arg j := by unfold arg; split <;> omega
      have posd : 0 < jump j := Nat.gcd_pos_of_pos_left _ pos
      have od : jump j % 2 = 1 := by
        by_contra h
        have dvd : 2 ∣ jump j := Nat.dvd_of_mod_eq_zero (by omega)
        by_cases he : j%2=0
        · have hd := dvd.trans (Nat.gcd_dvd_left (arg j) (raw j))
          simp [arg, he] at hd
          omega
        · have hd := dvd.trans (Nat.gcd_dvd_right (arg j) (raw j))
          omega
      by_cases eq : raw j=2*j+14
      · have dj := when_hit (by omega) eq
        rw [step,dj,eq]
        omega
      · rw [step]
        omega
  have difference (j : ℕ) : d (j+2) = jump j := by
    unfold d
    rw [show j+2-1=j+1 by omega]
    change raw (j+1)-raw j=jump j
    rw [step]; omega
  have odd_jump (j : ℕ) : jump j % 2 = 1 := by
    have a0 := (invariant j).2
    have a1 := (invariant (j+1)).2
    rw [step] at a1
    omega
  have divides_period {P N j : ℕ} (hj : N ≤ j) (hp : ∀ i, N ≤ i → jump (i+P) = jump i) :
      jump j ∣ 2*P := by
    have twice : jump (j+P+P) = jump j := (hp (j+P) (by omega)).trans (hp j hj)
    have h1 := Nat.gcd_dvd_left (arg j) (raw j)
    have h2 := Nat.gcd_dvd_left (arg (j+P+P)) (raw (j+P+P))
    change jump j ∣ arg j at h1
    change jump (j+P+P) ∣ arg (j+P+P) at h2
    rw [twice] at h2
    have hh := Nat.dvd_sub h2 h1
    have eq : arg (j+P+P)-arg j=2*P := by unfold arg;split <;> split <;> omega
    rwa [eq] at hh
  let excess (j : ℕ) : ℤ := (raw j:ℤ)-j
  have bounded {P N b : ℕ} (hP : 0<P)
      (hb : (b=6 ∧ ¬3∣P) ∨ (b=8 ∧ ¬5∣P))
      (hp : ∀ j, N≤j → jump (j+P)=jump j) : False := by
    let K := raw N + 1
    let B : ℕ := (2*P)*K+b
    have evenB : B%2=0 := by
      have eq : 2*P*K=2*(P*K) := by rw [Nat.mul_assoc]
      dsimp [B]
      rw [eq]
      rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    have hbound : ∀ j, N≤j → excess j ≤ B := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        have h : K≤(2*P)*K := Nat.le_mul_of_pos_left K (by omega)
        unfold excess B K at *
        omega
      | succ j hj ih =>
        let c : ℕ := if j%2=0 then 7 else 3
        have hc : c=7 ∨ c=3 := by dsimp [c];split <;> simp
        have harg : arg j=j+c := by dsimp [arg,c]; split <;> rfl
        let g := jump j
        have hgo : g%2=1 := odd_jump j
        have hDiv := divides_period hj hp
        change g ∣ 2*P at hDiv
        have hcase : ((b:ℤ)=6 ∧ (g:ℤ)≠3) ∨ ((b:ℤ)=8 ∧ (g:ℤ)≠5) := by
          rcases hb with ⟨rfl,hd⟩|⟨rfl,hd⟩
          · left; constructor; rfl
            intro he; have eq : g=3 := by omega
            rw [eq] at hDiv
            omega
          · right; constructor; rfl
            intro he; have eq : g=5 := by omega
            rw [eq] at hDiv
            omega
        have hGa : g ∣ arg j := Nat.gcd_dvd_left _ _
        have hGr : g ∣ raw j := Nat.gcd_dvd_right _ _
        rw [harg] at hGa
        have hGa' : (g:ℤ) ∣ (j:ℤ)+c := by exact_mod_cast hGa
        have hGr' : (g:ℤ) ∣ (raw j:ℤ) := by exact_mod_cast hGr
        have hex : (g:ℤ) ∣ excess j-c := by
          have h := Int.dvd_sub hGr' hGa'
          convert h using 1 <;> unfold excess <;> omega
        have hm : g ∣ 2*P*K := dvd_mul_of_dvd_left hDiv K
        have hm' : (g:ℤ) ∣ ((B:ℤ)-b) := by
          have h : (g:ℤ) ∣ ((2*P*K:ℕ):ℤ) := by exact_mod_cast hm
          convert h using 1 <;> dsimp [B] <;> omega
        have hsub : (g:ℤ) ∣ ((B:ℤ)-excess j)-((b:ℤ)-c) := by
          have h := Int.dvd_sub hm' hex
          convert h using 1 <;> omega
        have parity := (invariant j).2
        have exeven : excess j%2=0 := by unfold excess; omega
        have w := wall (g:=(g:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ)) (t:=(B:ℤ)-excess j)
            hcase (by omega) (by omega) (by omega) (by omega) (by omega) hsub
        have s := step j
        dsimp [g,excess] at *
        omega
    let j := N+B+1
    have hi := hbound j (by dsimp [j];omega)
    have lo := (invariant j).1
    dsimp [excess,j] at *
    omega
  have three_five_dvd_period {N P : ℕ} (hP : 0<P)
      (h : ∀ n, N≤n → d (n+P)=d n) : 3∣P ∧ 5∣P := by
    have hp (j : ℕ) (hj : N≤j) : jump (j+P)=jump j := by
      rw [← difference, ← difference]
      rw [show j+P+2=j+2+P by omega]
      exact h _ (by omega)
    constructor
    · by_contra h3
      exact bounded (b:=6) hP (Or.inl ⟨rfl,h3⟩) hp
    · by_contra h5
      exact bounded (b:=8) hP (Or.inr ⟨rfl,h5⟩) hp
  have thirty_dvd_period {N P : ℕ} (hP : 0<P)
      (h : ∀ n, N≤n → d (n+P)=d n) : 30∣P := by
    obtain ⟨h3,h5⟩ := three_five_dvd_period hP h
    by_contra no
    have oddP : P%2=1 := by omega
    have hp (j : ℕ) (hj : N≤j) : jump (j+P)=jump j := by
      rw [← difference, ← difference]
      rw [show j+P+2=j+2+P by omega]
      exact h _ (by omega)
    have unit (j : ℕ) (hj : N≤j) : jump j=1 := by
      let g := jump j
      have hd := divides_period hj hp
      have hd' : (g:ℤ) ∣ 2*(P:ℤ) := by exact_mod_cast hd
      have h1 : g ∣ arg j := Nat.gcd_dvd_left _ _
      have h2 : jump (j+P) ∣ arg (j+P) := Nat.gcd_dvd_left _ _
      rw [hp j hj] at h2
      have h1' : (g:ℤ) ∣ (arg j:ℤ) := by exact_mod_cast h1
      have h2' : (g:ℤ) ∣ (arg (j+P):ℤ) := by exact_mod_cast h2
      have hdif := Int.dvd_sub h2' h1'
      have heq : (arg (j+P):ℤ) - arg j = (P:ℤ)-4 ∨ (arg (j+P):ℤ) - arg j = (P:ℤ)+4 := by
        unfold arg; split <;> split <;> omega
      have hg8 : (g:ℤ) ∣ 8 := by
        rcases heq with he|he <;> rw [he] at hdif
        · have twice := Int.dvd_add hdif hdif
          have d8 := Int.dvd_sub hd' twice
          convert d8 using 1 <;> omega
        · have twice := Int.dvd_add hdif hdif
          have d8 := Int.dvd_sub twice hd'
          convert d8 using 1 <;> omega
      exact odd_dvd_eight (odd_jump j) (by exact_mod_cast hg8)
    have flat (j : ℕ) (hj : N≤j) : raw j+N=raw N+j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [step, unit j hj];omega
    let j := raw N+N+1
    have hi := flat j (by dsimp [j];omega)
    have lo := (invariant j).1
    dsimp [j] at *
    omega
  exact ⟨thirty_dvd_period pos per, fun j => (invariant j).1, fun j => (invariant j).2,
    fun j => (difference j) ▸ step j, difference⟩

/-- At each eligible modulus, every orbit of the one-block map reaches a fixed
point within the finite state count. Both the input and the tested horizon
are bounded for each modulus. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 30 ∣ m → ∀ x : ℕ → ℕ, x 0 % 2 = 0 →
  (∀ i, i ≤ (m+1)*m → x i < m) →
  (∀ i, i < (m+1)*m → x (i+1) =
    (x i + Nat.gcd m (Nat.gcd (if i%2=0 then i+7 else i+3) (x i))) % m) →
  ∃ k, k ≤ m ∧ x ((k+1)*m) = x (k*m)

/-- Any fixed block of the modular map has average increment below two. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 30 ∣ m → ∀ x : ℕ → ℕ, x 0 % 2 = 0 →
  (∀ i, i ≤ m → x i < m) →
  (∀ i, i < m → x (i+1) =
    (x i + Nat.gcd m (Nat.gcd (if i%2=0 then i+7 else i+3) (x i))) % m) →
  x m = x 0 →
  (∑ i ∈ Finset.range m, Nat.gcd m (Nat.gcd (if i%2=0 then i+7 else i+3) (x i))) < 2*m

private theorem gcd_shift_reduce {m b u v : ℕ} (mb : m∣b) (h : Nat.gcd (u+b) v ∣ m) :
    Nat.gcd m (Nat.gcd u (v%m)) = Nat.gcd (u+b) v := by
  let g := Nat.gcd (u+b) v
  let z := Nat.gcd m (Nat.gcd u (v%m))
  have zm : z∣m := Nat.gcd_dvd_left _ _
  have zuv : z∣Nat.gcd u (v%m) := Nat.gcd_dvd_right _ _
  have zu := zuv.trans (Nat.gcd_dvd_left _ _)
  have zv := zuv.trans (Nat.gcd_dvd_right _ _)
  have gu : g∣u+b := Nat.gcd_dvd_left _ _
  have gv : g∣v := Nat.gcd_dvd_right _ _
  exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.dvd_add zu (zm.trans mb)) ((Nat.dvd_mod_iff zm).mp zv))
    (Nat.dvd_gcd h (Nat.dvd_gcd ((Nat.dvd_add_left (h.trans mb)).mp gu) ((Nat.dvd_mod_iff h).mpr gv)))

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1.H2 := by
  rintro hcycles hfixed ⟨N,m,hm,per⟩
  obtain ⟨thirty,lower,parity,step,gcdEq⟩ := period_data hm per
  have even : m%2=0 := by omega
  let A (i : ℕ) := if i%2=0 then i+7 else i+3
  have shift (b : ℕ) (hb : b%2=0) (i : ℕ) : A (b+i)=A i+b := by
    unfold A
    split <;> split <;> omega
  have divides (j : ℕ) (hj : N≤j) : d (j+2)∣m := by
    have e : d (j+m+2)=d (j+2) := by rw [show j+m+2=j+2+m by omega,per _ (by omega)]
    have d1 : d (j+2)∣A j := gcdEq j ▸ Nat.gcd_dvd_left _ _
    have d2 : d (j+m+2)∣A (j+m) := gcdEq (j+m) ▸ Nat.gcd_dvd_left _ _
    rw [e, Nat.add_comm j m, shift m even j] at d2
    exact (Nat.dvd_add_right d1).mp d2
  let x (b i : ℕ) := a (b+i+1)%m
  let g (b i : ℕ) := Nat.gcd m (Nat.gcd (A i) (x b i))
  have identifies (b i : ℕ) (hb : m∣b) (hn : N≤b) : g b i = d (b+i+2) := by
    have ev : b%2=0 := by obtain ⟨k,rfl⟩ := hb; rw [Nat.mul_mod,even,zero_mul,Nat.zero_mod]
    have h := gcdEq (b+i)
    change d (b+i+2)=Nat.gcd (A (b+i)) (a (b+i+1)) at h
    rw [shift b ev i] at h
    rw [h]
    exact gcd_shift_reduce hb (h ▸ divides (b+i) (by omega))
  have evolves (b i : ℕ) (hb : m∣b) (hn : N≤b) : x b (i+1)=(x b i+g b i)%m := by
    rw [identifies b i hb hn]
    dsimp [x]
    rw [show b+(i+1)+1=b+i+2 by omega,step, Nat.mod_add_mod]
  let start := m*(N+1)
  have mstart : m∣start := dvd_mul_right _ _
  have ns : N ≤ start := by
    have := Nat.le_mul_of_pos_left (N+1) hm
    dsimp [start];omega
  have parity0 (b : ℕ) (hb : m∣b) : x b 0%2=0 := by
    dsimp [x];rw [Nat.add_zero,Nat.mod_mod_of_dvd _ (show 2∣m by omega),parity]
    exact Nat.mod_eq_zero_of_dvd ((show 2∣m by omega).trans hb)
  obtain ⟨k,_,fixed⟩ := hcycles m hm thirty (x start) (parity0 start mstart) (fun i _ => Nat.mod_lt _ hm)
    (fun i _ => evolves start i mstart ns)
  let b := start+k*m
  have mb : m∣b := Nat.dvd_add mstart (dvd_mul_left _ _)
  have nb : N≤b := by dsimp [b];omega
  have fix : x b m=x b 0 := by
    dsimp [x,b] at fixed ⊢
    simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_zero] using fixed
  have small := hfixed m hm thirty (x b) (parity0 b mb) (fun i _ => Nat.mod_lt _ hm) (fun i _ => evolves b i mb nb) fix
  let S := ∑ i ∈ Finset.range m, g b i
  change S<2*m at small
  have total (t : ℕ) : a (b+t+1) = a (b+1) + ∑ i ∈ Finset.range t, g b i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show b+(t+1)+1=b+t+2 by omega, step, ih, Finset.sum_range_succ,
          identifies b t mb nb]
      omega
  have adv (j : ℕ) (hj : b≤j) : a (j+m+1)=a (j+1)+S := by
    induction j, hj using Nat.le_induction with
    | base => exact total m
    | succ j hj ih =>
      rw [show j+1+m+1=j+m+2 by omega, step, ih,show j+1+1=j+2 by omega,step,
        show j+m+2=j+2+m by omega,per _ (by omega)]
      omega
  have many (t : ℕ) : a (b+t*m+1)=a (b+1)+t*S := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,adv _ (by omega),ih]
      omega
  let t := a (b+1)+1
  have hi := many t
  have lo := lower (b+t*m)
  have cap := Nat.mul_le_mul_left t (show S+1≤2*m by omega)
  rw [Nat.mul_add,Nat.mul_one,show t*(2*m)=2*(t*m) by rw [Nat.mul_left_comm]] at cap
  dsimp [t] at *
  omega

end OMA.R_oeis_a213536_R1_H2_R2
