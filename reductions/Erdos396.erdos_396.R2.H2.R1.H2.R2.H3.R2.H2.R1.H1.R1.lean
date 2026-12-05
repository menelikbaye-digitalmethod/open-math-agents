import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1

import Mathlib

/-!
# Small bases in the relative carry problem

For X = 4^m and 2s² ≤ m, at most 2MX / 2^s progression indices below X
can have all first 4s digits of M(t+1)-1 below half of some base in [3, 2^s].
The proof compresses those digits to a smaller alphabet and retains the
quotient. The estimate holds for all integer bases in the indicated range.

Put d = floor(sqrt(m/8)). If the smooth population exceeds X / 2^d,
the above estimate absorbs all primes up to 4^d. The first child asks for
the relative estimate on the remaining band. The second asks for the full
estimate only at the indices where the smooth population is at most X / 2^d.
Each child follows by restriction from the original statement.

The square-root smoothness and low-prime band are from the parent reduction.
The method of counting restricted base-p digits is classical; see Pomerance,
Divisors of the middle binomial coefficient, and Ford and Konyagin,
Divisibility of the central binomial coefficient.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1

/-- Compress the lowest d digits from base p to base a, keeping the remaining quotient. -/
theorem digit_embedding (p a d : ℕ) :
    ∃ f : ℕ → ℕ, (∀ n, (∀ j<d, n/p^j%p<a) → f n<a^d*(n/p^d+1)) ∧
      Set.InjOn f {n : ℕ | ∀ j<d,n/p^j%p<a} := by
  induction d with
  | zero =>
    exact ⟨id,by simp,fun _ _ _ _ e => e⟩
  | succ d ih =>
    obtain ⟨f,hs,hi⟩ := ih
    have low {n : ℕ} (h : ∀ j<d+1,n/p^j%p<a) : n%p<a := by
      simpa only [pow_zero,Nat.div_one] using h 0 (by omega)
    have tail {n : ℕ} (h : ∀ j<d+1,n/p^j%p<a) : ∀ j<d,(n/p)/p^j%p<a := by
      intro j hj
      simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using h (j+1) (by omega)
    refine ⟨fun n => n%p+a*f (n/p),?_,?_⟩
    · intro n h
      have lt := hs (n/p) (tail h)
      have le := Nat.mul_le_mul_left a (Nat.succ_le_iff.mpr lt)
      rw [Nat.div_div_eq_div_mul,←pow_succ'] at le
      have h0 := low h
      rw [pow_succ']
      nlinarith
    · intro x hx y hy e
      have h0x := low hx
      have h0y := low hy
      change x%p+a*f (x/p)=y%p+a*f (y/p) at e
      have fn : f (x/p)=f (y/p) := by
        rcases lt_trichotomy (f (x/p)) (f (y/p)) with lt|eq|gt
        · have z := Nat.mul_le_mul_left a (Nat.succ_le_iff.mpr lt)
          rw [Nat.mul_succ] at z
          omega
        · exact eq
        · have z := Nat.mul_le_mul_left a (Nat.succ_le_iff.mpr gt)
          rw [Nat.mul_succ] at z
          omega
      have dxy := hi (tail hx) (tail hy) fn
      rw [fn] at e
      have rxy := Nat.add_right_cancel e
      calc
        x = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
        _ = y%p+p*(y/p) := by rw [dxy,rxy]
        _ = y := Nat.mod_add_div y p

/-- An upper bound valid for every finite subset of the digit cylinder below Y. -/
theorem count_digit_cylinder {Y p a d : ℕ} (T : Finset ℕ)
    (sub : ∀ n∈T,n<Y) (good : ∀ n∈T, ∀ j<d,n/p^j%p<a) :
    T.card ≤ a^d*(Y/p^d+1) := by
  classical
  obtain ⟨f,hf,hi⟩ := digit_embedding p a d
  have inj : Set.InjOn f (T : Set ℕ) := fun x hx y hy e => hi (good x hx) (good y hy) e
  have contain : T.image f⊆Finset.range (a^d*(Y/p^d+1)) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_range.mpr
    apply (hf n (good n hn)).trans_le
    exact Nat.mul_le_mul_left _ (by gcongr; exact (sub n hn).le)
  simpa only [Finset.card_image_of_injOn inj,Finset.card_range] using Finset.card_le_card contain

private theorem half_square {p : ℕ} (hp : 3≤p) :
    2*((p+1)/2)^2 ≤ p^2 := by
  have hh : 3*((p+1)/2)≤2*p := by omega
  have zz := Nat.pow_le_pow_left hh 2
  nlinarith

/-- At a single base, count the exceptional integers using the first four times s digits. -/
theorem single_base {s Y p : ℕ} (hp : 3≤p) (fit : p^(4*s)≤Y) (T : Finset ℕ)
    (sub : ∀ n∈T,n<Y) (fail : ∀ n∈T,∀ j<4*s,2*(n/p^j%p)<p) :
    4^s*T.card≤2*Y := by
  let a := (p+1)/2
  have count := count_digit_cylinder (p:=p) (a:=a) (d:=4*s) T sub (fun n hn j hj => by
    have lt := fail n hn j hj
    dsimp [a]
    omega)
  have sq : 4*a^4≤p^4 := by
    have h := Nat.pow_le_pow_left (half_square hp) 2
    dsimp [a]
    nlinarith
  have rad : 4^s*a^(4*s)≤p^(4*s) := by
    simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left sq s
  have whole : p^(4*s)*(Y/p^(4*s)+1)≤2*Y := by
    have floor := Nat.div_mul_le_self Y (p^(4*s))
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (p^(4*s)) (Y/p^(4*s))]
    omega
  calc
    4^s*T.card ≤ 4^s*(a^(4*s)*(Y/p^(4*s)+1)) := Nat.mul_le_mul_left _ count
    _ = (4^s*a^(4*s))*(Y/p^(4*s)+1) := by rw [Nat.mul_assoc]
    _ ≤ p^(4*s)*(Y/p^(4*s)+1) := Nat.mul_le_mul_right _ rad
    _ ≤ 2*Y := whole

/-- No primality, shift divisibility, square-root smoothness, or coprimality hypothesis is needed. -/
theorem small_base_band {s m M : ℕ} (hM : 0<M) (hsm : 2*s^2 ≤ m)
    (T : Finset ℕ) (sub : T⊆Finset.range (4^m))
    (bad : ∀ t∈T, ∃ p : ℕ, 3≤p ∧ p≤2^s ∧ ∀ j<4*s, 2*((M*(t+1)-1)/p^j%p)<p) :
    2^s*T.card≤2*M*4^m := by
  classical
  let N := fun t : ℕ => M*(t+1)-1
  let Y := M*4^m
  have inj : Function.Injective N := by
    intro x y h
    have h1 : 0<M*(x+1) := Nat.mul_pos hM (by omega)
    have h2 : 0<M*(y+1) := Nat.mul_pos hM (by omega)
    change M*(x+1)-1=M*(y+1)-1 at h
    have eq : M*(x+1)=M*(y+1) := by omega
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hM eq)
  have small (t : ℕ) (ht : t∈T) : N t<Y := by
    have lt := Finset.mem_range.mp (sub ht)
    have eq := Nat.mul_le_mul_left M (show t+1≤4^m by omega)
    have h1 : 0<M*(t+1) := Nat.mul_pos hM (by omega)
    dsimp [N,Y]
    omega
  choose! P hP using bad
  let U := Finset.Icc 3 (2^s)
  have map (t : ℕ) (ht : t∈T) : P t∈U := Finset.mem_Icc.mpr ⟨(hP t ht).1,(hP t ht).2.1⟩
  have each (p : ℕ) (hp : p∈U) : 4^s*(T.filter (fun t => P t=p)).card≤2*Y := by
    obtain ⟨p3,ps⟩ := Finset.mem_Icc.mp hp
    let F := T.filter (fun t => P t=p)
    have fit : p^(4*s)≤Y := by
      calc
        p^(4*s) ≤ (2^s)^(4*s) := Nat.pow_le_pow_left ps _
        _ = 2^(2*(2*s^2)) := by rw [←pow_mul]; congr 1; ring
        _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hsm)
        _ = 4^m := by rw [pow_mul]; rfl
        _ ≤ Y := Nat.le_mul_of_pos_left _ hM
    have digit (n : ℕ) (hn : n∈F.image N) : ∀ j<4*s,2*(n/p^j%p)<p := by
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨ht,hp'⟩ := Finset.mem_filter.mp ht
      simpa only [←hp'] using (hP t ht).2.2
    have below (n : ℕ) (hn : n∈F.image N) : n<Y := by
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
      exact small t (Finset.mem_filter.mp ht).1
    simpa only [Finset.card_image_of_injective _ inj] using single_base p3 fit (F.image N) below digit
  have total := Finset.sum_le_sum (s:=U) each
  rw [←Finset.mul_sum] at total
  have parts := Finset.sum_fiberwise_of_maps_to (s:=T) (t:=U) map (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at parts
  rw [parts,Finset.sum_const,smul_eq_mul] at total
  have inc : U⊆Finset.Icc 1 (2^s) := fun p hp => Finset.mem_Icc.mpr
    ⟨(by decide : 1≤3).trans (Finset.mem_Icc.mp hp).1,(Finset.mem_Icc.mp hp).2⟩
  have len : U.card≤2^s := by simpa [Nat.card_Icc] using Finset.card_le_card inc
  have z := total.trans (Nat.mul_le_mul_right (2*Y) len)
  have pow4 : (4:ℕ)^s = 2^s*2^s := by rw [←Nat.mul_pow]
  rw [pow4,Nat.mul_assoc] at z
  have final := Nat.le_of_mul_le_mul_left z (by positivity : 0<(2:ℕ)^s)
  simpa only [Y,Nat.mul_assoc] using final

open Finset

private theorem dilution {M X D L a e : ℕ} (mpos : 0<M) (lpos : 0<L) (dpos : 0<D)
    (hsize : 4*M*L≤D) (dense : X≤D*(L*a)) (error : D*D*e≤2*M*X) : 2*e≤a := by
  have h : D*(D*e)≤D*((2*M*L)*a) := by
    calc
      _ = D*D*e := by ring
      _ ≤ 2*M*X := error
      _ ≤ 2*M*(D*(L*a)) := Nat.mul_le_mul_left _ dense
      _ = _ := by ring
  have c := Nat.le_of_mul_le_mul_left h dpos
  have v : (2*M*L)*(2*e)≤(2*M*L)*a := by
    calc
      _ = (4*M*L)*e := by ring
      _ ≤ D*e := Nat.mul_le_mul_right _ hsize
      _ ≤ _ := c
  exact Nat.le_of_mul_le_mul_left v (by positivity)

private theorem le_two_pow (d : ℕ) : d≤2^d := by
  induction d with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have pos : 0<(2:ℕ)^n := by positivity
    omega

/-- A relative estimate above the growing cutoff at indices with a dense smooth population. -/
def H1 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0<L ∧ ∀ B≥B₀, 2≤B → k<B →
    ∀ M : ℕ, k+1<M → (∀ p : ℕ, p.Prime → p∣M → p≤B) →
    ∃ H : ℕ, ∀ m≥H,
      let N := fun t : ℕ => M*(t+1)-1
      let smooth := fun t => ∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣N t-i → p^2≤2*N t
      let d := (m/8).sqrt
      (∃ A : Finset ℕ,A⊆range (4^m) ∧ (∀ t∈A,smooth t) ∧ 4^m<2^d*A.card) →
      ∃ J : Finset ℕ, J⊆range (4^m) ∧ (∀ t∈J,smooth t) ∧
        (∀ t∈J, ∀ p : ℕ, p.Prime → B<p → 4^d<p → p^3≤N t → ∀ i≤k,
          p∣N t-i → ∃ r : ℕ, p≤2*((N t/p^r)%p)) ∧
        ∀ A : Finset ℕ, A⊆range (4^m) → (∀ t∈A,smooth t) → A.card≤L*J.card

/-- The original digit condition only at indices with a sparse total smooth population. -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0<L ∧ ∀ B≥B₀, 2≤B → k<B →
    ∀ M : ℕ, k+1<M → (∀ p : ℕ, p.Prime → p∣M → p≤B) →
    ∃ H : ℕ, ∀ m≥H,
      let N := fun t : ℕ => M*(t+1)-1
      let smooth := fun t => ∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣N t-i → p^2≤2*N t
      let d := (m/8).sqrt
      (∀ A : Finset ℕ, A⊆range (4^m) → (∀ t∈A,smooth t) → 2^d*A.card≤4^m) →
      ∃ J : Finset ℕ, J⊆range (4^m) ∧ (∀ t∈J,smooth t) ∧
        (∀ t∈J, ∀ p : ℕ, p.Prime → B<p → p^3≤N t → ∀ i≤k,
          p∣N t-i → ∃ r : ℕ, p≤2*((N t/p^r)%p)) ∧
        ∀ A : Finset ℕ, A⊆range (4^m) → (∀ t∈A,smooth t) → A.card≤L*J.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1.H1 := by
  classical
  intro hband hthin k
  obtain ⟨L,C,lpos,one⟩ := hband k
  obtain ⟨L',C',l'pos,two⟩ := hthin k
  refine ⟨max (2*L) L',max C C',(by omega),?_⟩
  intro B hB h2 hk M hM hprime
  obtain ⟨H,med⟩ := one B (by omega) h2 hk M hM hprime
  obtain ⟨H',sparse⟩ := two B (by omega) h2 hk M hM hprime
  refine ⟨max (max H H') (8*(4*M*L)^2),?_⟩
  intro m hm
  let d := (m/8).sqrt
  let N := fun t : ℕ => M*(t+1)-1
  let sm := fun t => ∀ p : ℕ,p.Prime → B<p → ∀ i≤k,p∣N t-i → p^2≤2*N t
  let low := fun t => ∀ p : ℕ,p.Prime → B<p → p^3≤N t → ∀ i≤k,
    p∣N t-i → ∃ r : ℕ,p≤2*((N t/p^r)%p)
  change ∃ J : Finset ℕ,J⊆range (4^m) ∧ (∀ t∈J,sm t) ∧ (∀ t∈J,low t) ∧
    ∀ A : Finset ℕ,A⊆range (4^m) → (∀ t∈A,sm t) → A.card ≤ max (2*L) L'*J.card
  by_cases rare : ∀ A : Finset ℕ,A⊆range (4^m) → (∀ t∈A,sm t) → 2^d*A.card≤4^m
  · obtain ⟨J,sub,good,dig,count⟩ := sparse m (by omega) rare
    exact ⟨J,sub,good,dig,fun A hA hS => (count A hA hS).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  · push Not at rare
    obtain ⟨A,hA,hS,dense⟩ := rare
    obtain ⟨J,sub,good,high,count⟩ := med m (by omega) ⟨A,hA,hS,dense⟩
    let E := J.filter (fun t => ¬low t)
    have es : E⊆J := Finset.filter_subset _ _
    have mpos : 0<M := by omega
    have dfit : 2*(2*d)^2≤ m := by
      have sq : d^2 ≤ m/8 := Nat.sqrt_le' _
      have bound := (Nat.le_div_iff_mul_le (by decide : 0<8)).mp sq
      nlinarith
    have pow4 : (2:ℕ)^(2*d)=4^d := by rw [pow_mul]; rfl
    have pow2 : (4:ℕ)^d=2^d*2^d := by rw [←Nat.mul_pow]
    have bad (t : ℕ) (ht : t∈E) : ∃ p : ℕ,3≤p ∧ p≤2^(2*d) ∧
        ∀ j<4*(2*d), 2*((M*(t+1)-1)/p^j%p)<p := by
      obtain ⟨hj,ng⟩ := Finset.mem_filter.mp ht
      dsimp only [low] at ng
      push Not at ng
      obtain ⟨p,pr,pB,pc,i,ik,pd,nd⟩ := ng
      have small : p≤4^d := by
        by_contra! big
        obtain ⟨r,hr⟩ := high t hj p pr pB big pc i ik pd
        exact (nd r).not_ge hr
      exact ⟨p,by omega,pow4 ▸ small,fun j _ => nd j⟩
    have err := small_base_band mpos dfit E (es.trans sub) bad
    rw [pow4,pow2] at err
    have scale : 4*M*L≤2^d := by
      apply (show 4*M*L≤d from ?_).trans (le_two_pow d)
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
      have depth : 8*(4*M*L)^2≤ m := by omega
      convert depth using 1
      ring
    have many : 4^m≤2^d*(L*J.card) := dense.le.trans (Nat.mul_le_mul_left _ (count A hA hS))
    have half := dilution mpos lpos (by positivity : 0<(2:ℕ)^d) scale many err
    refine ⟨J\E,(Finset.sdiff_subset.trans sub),(fun t ht => good t (Finset.mem_sdiff.mp ht).1),?_,?_⟩
    · intro t ht
      obtain ⟨hj,he⟩ := Finset.mem_sdiff.mp ht
      by_contra ng
      exact he (Finset.mem_filter.mpr ⟨hj,ng⟩)
    · intro V hv hs
      have cv := count V hv hs
      have retain : J.card≤2*(J\E).card := by
        rw [Finset.card_sdiff_of_subset es]
        omega
      apply cv.trans
      calc
        L*J.card ≤ L*(2*(J\E).card) := Nat.mul_le_mul_left _ retain
        _ = (2*L)*(J\E).card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1
