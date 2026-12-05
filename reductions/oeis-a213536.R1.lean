import OMAStatements.S_oeis_a213536

/-!
# Records, unit windows, and eventual periodicity in Joseph Benstock's recurrence

Benstock posed A213536 in 2012. The related two-shift twin-prime construction in
Vladimir Shevelev, arXiv:0911.5478, Theorem 1, motivated the preceding-window test.
The offsets in Benstock's recurrence are n+5 and n+1. We prove the local cousin-prime
criterion, the infinitude of off-line nonunit jumps and the finite-state equivalence
between infinitely many strict records and aperiodicity of the difference sequence.
The two remaining hypotheses concern the other records and aperiodicity.
-/
namespace Benstock
open OMA.S_oeis_a213536
private def raw (j : ℕ) := a (j+1)
private def arg (j : ℕ) := if j%2=0 then j+7 else j+3
private def jump (j : ℕ) := Nat.gcd (arg j) (raw j)
private theorem step (j : ℕ) : raw (j+1) = raw j + jump j := by
  change a (j+2) = a (j+1) + _
  rw [a]
  simp [jump,arg,raw]
private theorem when_hit {j : ℕ} (hp : j%2=0) (e : raw j = 2*j+14) :
    jump j=j+7 := by
  unfold jump arg
  rw [if_pos hp,e,show 2*j+14 = (j+7)*2 by omega,Nat.gcd_mul_right_right]
private theorem invariant (j : ℕ) : 2*j+14 ≤ raw j ∧ raw j%2 = j%2 := by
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

private def Quiet (N : ℕ) := ∀ j, N ≤ j → raw j ≠ 2*j+14 → jump j=1

private theorem line {N j m : ℕ} (hq : Quiet N) (hj : N ≤ j)
    (he : raw j=j+m+14) : ∀ t, j ≤ t → t ≤ m → raw t=t+m+14 := by
  intro t h
  induction t, h using Nat.le_induction with
  | base => exact fun _ => he
  | succ t h ih =>
    intro ht
    have r := ih (by omega)
    have d := hq t (by omega) (by omega)
    rw [step,r,d]
    omega

private theorem next_hit {N j : ℕ} (hq : Quiet N) (hj : N ≤ j) (big : 20 ≤ j)
    (hit : raw j=2*j+14) :
    raw (2*j+6)=2*(2*j+6)+14 ∧ (2*j+6+7)%5 ≠ 0 ∧ (2*j+6+11)%5 ≠ 0 := by
  let m := 2*j+6
  have parity := (invariant j).2
  have d := when_hit (by omega) hit
  have es : raw (j+1)=j+1+m+14 := by rw [step,hit,d]; dsimp [m]; omega
  have interval := line hq (show N ≤ j+1 by omega) es
  have hm := interval m (by dsimp [m]; omega) (by omega)
  refine ⟨by dsimp [m] at hm; omega,?_,?_⟩
  · let t := 10*(j/10+1)+8
    have hb : j+1 ≤ t ∧ t < m := by dsimp [t,m]; omega
    have rt := interval t hb.1 hb.2.le
    have dt := hq t (by omega) (by omega)
    intro hz
    have rem : m%5=3 := by change (m+7)%5=0 at hz; omega
    have e : 5 ∣ arg t := Nat.dvd_of_mod_eq_zero (by unfold arg; split <;> dsimp [t] at * <;> omega)
    have f : 5 ∣ raw t := Nat.dvd_of_mod_eq_zero (by rw [rt]; dsimp [t]; omega)
    have bad := Nat.dvd_gcd e f
    change 5 ∣ jump t at bad
    rw [dt] at bad
    omega
  · let t := 10*(j/10+1)+7
    have hb : j+1 ≤ t ∧ t < m := by dsimp [t,m]; omega
    have rt := interval t hb.1 hb.2.le
    have dt := hq t (by omega) (by omega)
    intro hz
    have rem : m%5 = 4 := by change (m+11)%5=0 at hz; omega
    have e : 5 ∣ arg t := Nat.dvd_of_mod_eq_zero (by unfold arg; split <;> dsimp [t] at * <;> omega)
    have f : 5 ∣ raw t := Nat.dvd_of_mod_eq_zero (by rw [rt]; dsimp [t]; omega)
    have bad := Nat.dvd_gcd e f
    change 5 ∣ jump t at bad
    rw [dt] at bad
    omega

private theorem no_quiet (N : ℕ) : ¬Quiet N := by
  intro q
  let j := N+20
  let m := raw j - j - 14
  have h := (invariant j).1
  have hm : j ≤ m := by dsimp [m]; omega
  have em : raw j=j+m+14 := by dsimp [m]; omega
  have hit := line q (show N ≤ j by dsimp [j]; omega) em m hm (by omega)
  have lo : 20 ≤ m ∧ N ≤ m := by dsimp [j] at hm; omega
  have e₀ : raw m=2*m+14 := by omega
  obtain ⟨e₁,r₁⟩ := next_hit q lo.2 lo.1 e₀
  obtain ⟨e₂,r₂⟩ := next_hit q (by omega) (by omega) e₁
  obtain ⟨e₃,r₃⟩ := next_hit q (by omega) (by omega) e₂
  obtain ⟨_,r₄⟩ := next_hit q (by omega) (by omega) e₃
  have M := Nat.mod_add_div m 5
  have bound := Nat.mod_lt m (by decide : 0 < 5)
  interval_cases hm5 : m%5 <;> omega

/-- Infinitely many nonunit jumps occur away from the line that forces a full record. -/
theorem infinitely_many_minor :
    {n : ℕ | 2 ≤ n ∧ 1 < d n ∧ a (n-1) ≠ 2*n+10}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  have nq := no_quiet (N+1)
  unfold Quiet at nq
  push Not at nq
  obtain ⟨j,lo,ne,inc⟩ := nq
  have pos : 0 < arg j := by unfold arg; split <;> omega
  have dj : d (j+2)=jump j := by
    unfold d
    rw [show j+2-1=j+1 by omega]
    change raw (j+1)-raw j=jump j
    rw [step]; omega
  have gt := Nat.gcd_pos_of_pos_left (raw j) pos
  change 0 < jump j at gt
  refine ⟨j+2,⟨by omega,by omega,?_⟩,by omega⟩
  rw [show j+2-1=j+1 by omega]
  change raw j ≠ 2*(j+2)+10
  omega

end Benstock

namespace Benstock
open OMA.S_oeis_a213536

private theorem difference (j : ℕ) : d (j+2) = jump j := by
  unfold d
  rw [show j+2-1=j+1 by omega]
  change raw (j+1)-raw j=jump j
  rw [step]; omega

theorem fundamental_record {n : ℕ} (hn : 2 ≤ n) (hit : a (n-1)=2*n+10) :
    IsRecord n ∧ d n=n+5 := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  have hj : raw j=2*j+14 := by simpa [raw, Nat.add_mul, Nat.mul_add] using hit
  have parity := (invariant j).2
  have hjump := when_hit (by omega) hj
  rw [difference,hjump]
  refine ⟨⟨by omega,?_⟩,by omega⟩
  intro m hm hmj
  obtain ⟨i,rfl⟩ : ∃ i,m=i+2 := ⟨m-2,by omega⟩
  rw [difference,difference,hjump]
  have pos : 0 < arg i := by unfold arg; split <;> omega
  have ub := Nat.gcd_le_left (raw i) pos
  change jump i ≤ arg i at ub
  unfold arg at ub
  split at ub <;> omega

private theorem offset {j t : ℕ} (ht : t ≤ j)
    (ones : ∀ i, t ≤ i → i < j → jump i=1) : raw j = raw t + (j-t) := by
  induction j, ht using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := ih (fun k hk hki => ones k hk (by omega))
    rw [step,prev,ones i hi (by omega)]
    omega

private theorem odd_shift {q : ℕ} (prime : q.Prime) (odd : q%2=1) :
    ∃ r : ℕ, 0<r ∧ r≤2*q ∧ r%2=1 ∧ q ∣ r+8 := by
  by_cases h : 9 ≤ q
  · exact ⟨q-8,by omega,by omega,by omega,by rw [show q-8+8=q by omega]⟩
  · have q2 := prime.two_le
    have cases : q=3 ∨ q=5 ∨ q=7 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide,by decide,by decide⟩
    · exact ⟨7,by decide,by decide,by decide,by decide⟩
    · exact ⟨13,by decide,by decide,by decide,by decide⟩

private theorem local_test {j : ℕ} (hit : raw j=2*j+14) (width : 2*(j+11).sqrt ≤ j)
    (ones : ∀ t, j ≤ t+2*(j+11).sqrt → t<j → jump t=1) :
    (j+7).Prime ∧ (j+11).Prime := by
  have even := (invariant j).2
  have j0 : j%2=0 := by omega
  have impossible (q t : ℕ) (hp : q.Prime) (lo : j≤t+2*(j+11).sqrt) (hi : t<j)
      (qa : q ∣ arg t) (qo : q ∣ raw t - arg t) : False := by
    have le : arg t ≤ raw t := by
      have b := (invariant t).1
      unfold arg; split <;> omega
    have qr := Nat.dvd_add qa qo
    rw [show arg t+(raw t-arg t)=raw t by omega] at qr
    have g := Nat.dvd_gcd qa qr
    change q ∣ jump t at g
    rw [ones t lo hi] at g
    exact hp.not_dvd_one g
  have aff (t : ℕ) (lo : j≤t+2*(j+11).sqrt) (hi : t≤j) : raw t=t+j+14 := by
    have h := offset hi (fun i hti hij => ones i (by omega) hij)
    omega
  constructor <;> by_contra hn
  · let q := (j+7).minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hq : q ∣ j+7 := Nat.minFac_dvd _
    have sq := Nat.minFac_sq_le_self (by omega : 0<j+7) hn
    have qb : q≤(j+11).sqrt := Nat.le_sqrt.mpr (by dsimp [q]; nlinarith)
    have qp := hp.pos
    let t := j-2*q
    have lo : j≤t+2*(j+11).sqrt := by dsimp [t]; omega
    have hi : t<j := by dsimp [t]; omega
    have eq : t+2*q=j := by dsimp [t]; omega
    have ar : arg t=t+7 := if_pos (by omega)
    apply impossible q t hp lo hi
    · rw [ar,show t+7=(j+7)-2*q by omega]
      exact Nat.dvd_sub hq (dvd_mul_left _ _)
    · rw [aff t lo hi.le,ar,show t+j+14-(t+7)=j+7 by omega]
      exact hq
  · let q := (j+11).minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hq : q ∣ j+11 := Nat.minFac_dvd _
    have sq := Nat.minFac_sq_le_self (by omega : 0<j+11) hn
    have qb : q≤(j+11).sqrt := Nat.le_sqrt.mpr (by dsimp [q]; nlinarith)
    have odd : q%2=1 := hp.eq_two_or_odd.resolve_left (fun e => by rw [e] at hq; omega)
    obtain ⟨r,rp,rb,ro,rd⟩ := odd_shift hp odd
    let t := j-r
    have lo : j≤t+2*(j+11).sqrt := by dsimp [t]; omega
    have hi : t<j := by dsimp [t]; omega
    have eq : t+r=j := by dsimp [t]; omega
    have ar : arg t=t+3 := if_neg (by omega)
    apply impossible q t hp lo hi
    · rw [ar,show t+3=(j+11)-(r+8) by omega]
      exact Nat.dvd_sub hq rd
    · rw [aff t lo hi.le,ar,show t+j+14-(t+3)=j+11 by omega]
      exact hq

theorem clean_fundamental {n : ℕ} (hn : 2≤n) (hit : a (n-1)=2*n+10)
    (width : 2+2*(n+9).sqrt ≤ n)
    (ones : ∀ t, n≤t+2*(n+9).sqrt → t<n → d t=1) :
    (d n).Prime ∧ (d n+4).Prime := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  have hj : raw j=2*j+14 := by simpa [raw,Nat.mul_add] using hit
  rw [show j+2+9=j+11 by omega] at width ones
  have tests := local_test hj (by omega) (fun t lo hi => (difference t) ▸ ones (t+2) (by omega) (by omega))
  rw [(fundamental_record hn hit).2]
  exact tests

end Benstock

namespace Benstock
open OMA.S_oeis_a213536
private theorem d_at (j : ℕ) : d (j+2) = jump j := by
  unfold d
  rw [show j+2-1=j+1 by omega]
  change raw (j+1)-raw j=jump j
  rw [step]; omega

/-- A factorial modulus retains every gcd in a bounded orbit. -/
private theorem bounded_period {B : ℕ} (bound : ∀ j, jump j ≤ B) :
    ∃ N T : ℕ, 0<T ∧ ∀ n, N ≤ n → d (n+T) = d n := by
  let L := (B+2).factorial
  have lp : 0 < L := Nat.factorial_pos _
  have parity : 2 ∣ L := Nat.dvd_factorial (by decide) (by omega)
  have divides (i : ℕ) : jump i ∣ L := by
    have pos : 0 < arg i := by unfold arg; split <;> omega
    exact Nat.dvd_factorial (Nat.gcd_pos_of_pos_left _ pos) ((bound i).trans (by omega))
  have equal {i j : ℕ} (hd : i ≡ j [MOD L]) (ha : raw i ≡ raw j [MOD L]) : jump i=jump j := by
    have par := hd.of_dvd parity
    have ag : arg i ≡ arg j [MOD L] := by
      unfold arg
      change i%2=j%2 at par
      rw [par]
      split
      · exact hd.add_right 7
      · exact hd.add_right 3
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((ag.dvd_iff (divides i)).mp (Nat.gcd_dvd_left _ _))
        ((ha.dvd_iff (divides i)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd ((ag.dvd_iff (divides j)).mpr (Nat.gcd_dvd_left _ _))
        ((ha.dvd_iff (divides j)).mpr (Nat.gcd_dvd_right _ _))
  let state (i : ℕ) : Fin L × Fin L :=
    (⟨i%L,Nat.mod_lt _ lp⟩,⟨raw i%L,Nat.mod_lt _ lp⟩)
  obtain ⟨u,v,huv,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := state) (fun _ => Set.mem_univ _)
  have i0 : u ≡ v [MOD L] := congrArg (fun z : Fin L × Fin L => z.1.val) he
  have a0 : raw u ≡ raw v [MOD L] := congrArg (fun z : Fin L × Fin L => z.2.val) he
  have same (j : ℕ) : raw (u+j) ≡ raw (v+j) [MOD L] := by
    induction j with
    | zero => simpa using a0
    | succ j ih =>
      simp only [Nat.add_succ,step]
      have d := equal (i0.add_right j) ih
      rw [d]
      exact ih.add_right _
  refine ⟨u+2,v-u,by omega,?_⟩
  intro n hn
  let j := n-(u+2)
  have hn' : n=u+j+2 := by dsimp [j]; omega
  have hT : n+(v-u)=v+j+2 := by omega
  rw [hT,hn',d_at,d_at]
  exact (equal (i0.add_right j) (same j)).symm

private theorem unbounded_records (h : ∀ B : ℕ, ∃ n, B < d n) :
    {n | IsRecord n}.Infinite := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  let B := (Finset.range (N+3)).sup d
  let k := Nat.find (h B)
  have hk : B < d k := Nat.find_spec (h B)
  have past (i : ℕ) (hi : i<N+3) : d i≤B := Finset.le_sup (Finset.mem_range.mpr hi)
  have late : N+3 ≤ k := by by_contra! hh; exact (Nat.not_le_of_lt hk) (past k hh)
  refine ⟨k,⟨by omega,?_⟩,by omega⟩
  intro i _ hi
  exact lt_of_le_of_lt (not_lt.mp (Nat.find_min (h B) hi)) hk

theorem records_iff_aperiodic : {n | IsRecord n}.Infinite ↔
    ¬∃ N T : ℕ, 0<T ∧ ∀ n, N≤n → d (n+T)=d n := by
  constructor
  · rintro inf ⟨N,T,Tpos,period⟩
    let B := (Finset.range (N+T)).sup d
    have bound (i : ℕ) : d i≤B := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases lt : i<N+T
        · exact Finset.le_sup (Finset.mem_range.mpr lt)
        · have eq := period (i-T) (by omega)
          rw [show i-T+T=i by omega] at eq
          exact eq ▸ ih (i-T) (by omega)
    have f : {n | IsRecord n}.Finite := by
      apply Set.Finite.of_injOn (t := ↑(Finset.range (B+1))) (f:=d)
      · exact fun n _ => Finset.mem_range.mpr (by have := bound n; omega)
      · intro n hn m hm h
        change IsRecord n at hn
        change IsRecord m at hm
        rcases lt_trichotomy n m with l|e|g
        · exact False.elim ((ne_of_lt (hm.2 n hn.1 l)) h)
        · exact e
        · exact False.elim ((ne_of_lt (hn.2 m hm.1 g)) h.symm)
      · exact Finset.finite_toSet _
    exact inf f
  · intro nonperiod
    apply unbounded_records
    intro B
    by_contra! h
    apply nonperiod
    exact bounded_period (B:=B) fun j => d_at j ▸ h (j+2)
end Benstock

namespace OMA.R_oeis_a213536_R1
open OMA.S_oeis_a213536

private theorem early (n : ℕ) (le : n≤8) (rec : IsRecord n) :
    (d n).Prime ∧ (d n+4).Prime := by
  have lo := rec.1
  have c := rec.2 2 (by decide)
  interval_cases n <;> first | decide +kernel | exact False.elim (by have := c (by decide); contradiction)

/-- Only records after the two initial ones that escape the fundamental, quiet-window
test remain. The three alternatives are expressed directly in the registered recurrence. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → IsRecord n →
    (a (n-1) ≠ 2*n+10 ∨ n < 2+2*(n+9).sqrt ∨
      ∃ t : ℕ, n ≤ t+2*(n+9).sqrt ∧ t<n ∧ d t≠1) →
    (d n).Prime ∧ (d n+4).Prime

/-- The difference sequence has no eventually repeating finite block. -/
def H2 : Prop := ¬ ∃ N T : ℕ, 0<T ∧ ∀ n, N≤n → d (n+T)=d n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213536.main := by
  intro exceptions np
  refine ⟨?_,Benstock.records_iff_aperiodic.mpr np⟩
  intro n rec
  by_cases small : n≤8
  · exact early n small rec
  by_cases hit : a (n-1)=2*n+10
  · by_cases wide : 2+2*(n+9).sqrt ≤ n
    · by_cases quiet : ∀ t, n ≤ t+2*(n+9).sqrt → t<n → d t=1
      · exact Benstock.clean_fundamental rec.1 hit wide quiet
      · push Not at quiet
        exact exceptions n (by omega) rec (Or.inr (Or.inr quiet))
    · exact exceptions n (by omega) rec (Or.inr (Or.inl (by omega)))
  · exact exceptions n (by omega) rec (Or.inl hit)
end OMA.R_oeis_a213536_R1
