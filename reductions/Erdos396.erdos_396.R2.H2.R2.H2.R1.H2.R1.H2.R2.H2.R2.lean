import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @Denyven

/-!
# An independent prime-residue model for higher carries

Use two cutoffs on prefixes T = 2^(dL). H1 controls the loss when restoring
the primes through 2^L. H2 compares survival above that cutoff with the product
of the independent residue-avoidance factors 1 - (k+1)/p over the remaining
prime bands. The proof does not assume independence of the arithmetic events.
H2 is the open comparison, and only arbitrarily late prefixes are required.

The primes in the jth dyadic block divide the central binomial coefficient
at 2^j. Hence j times their number is at most 2 times 2^j. Bernoulli's
inequality gives a factor at least (j/(j+1))^(4(k+1)) per block, which
telescopes to (d+1)^(-4(k+1)).
This polynomial cost is absorbed by the exponential precision in H1, with
room for the floor and square-root losses in the statement.

The classical small-prime setting is discussed by Ford and Konyagin, arXiv:1909.03903.
The ordinary eighteen-site case appears in @sobrien032's PR #53419. The affine
prime-band estimate in @Denyven's PR #84892 yields H1 after conversion to depth
precision. The cofactor statement being reduced is @weed1231's #71058.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

open Finset
open scoped Classical

theorem sharp_prime_card {Q : Finset ℕ} {j : ℕ} (big : 2≤j)
    (data : ∀ p∈Q, p.Prime ∧ 2^j≤p ∧ p<2^(j+1)) : j*Q.card≤2*2^j := by
  let N := 2^j
  have four : 4≤N := Nat.pow_le_pow_right (by decide : 0<2) big
  have enters (p : ℕ) (hp : p∈Q) : N<p := by
    obtain ⟨pr,lo,_⟩ := data p hp
    refine lt_of_le_of_ne lo ?_
    intro equal
    have even : 2∣p := equal ▸ dvd_pow_self 2 (by omega : j≠0)
    rcases (Nat.dvd_prime pr).mp even with h | h <;> omega
  have divisor : (∏p∈Q,p)∣(N+N).choose N :=
    prod_primes_dvd _ (fun p hp => (data p hp).1.prime) (fun p hp =>
      (data p hp).1.dvd_choose_add (enters p hp) (enters p hp) (by
        have reach := (data p hp).2.2
        change p<2^(j+1) at reach
        rw [pow_succ] at reach
        dsimp [N]; omega))
  have cap := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _)) divisor
  have weight : (2^j)^Q.card≤∏p∈Q,p := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (data p hp).2.1)
  have exp : 2^(j*Q.card)≤2^(2*2^j) := calc
    _ = (2^j)^Q.card := pow_mul ..
    _ ≤ 2^(N+N) := (weight.trans cap).trans (Nat.choose_le_two_pow _ _)
    _ = 2^(2*2^j) := by dsimp [N]; rw [two_mul (2^j)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp

private theorem sharp_lower_power {a j : ℕ} (pos : 0<j) (small : 4*a≤j) :
    ((j:ℚ)/(j+1))^(4*a) ≤ 1-2*(a:ℚ)/j := by
  have jp : 0<(j:ℚ) := by exact_mod_cast pos
  have cut : 4*(a:ℚ)≤j := by exact_mod_cast small
  have ap : 0≤(a:ℚ) := by positivity
  let r : ℚ := 1+1/j
  have rp : 0<r := by dsimp [r]; positivity
  have invnon : 0≤1/(j:ℚ) := by positivity
  have basic := one_add_mul_le_pow (a:=(1/(j:ℚ))) (by linarith : -2≤1/(j:ℚ)) (4*a)
  have raised : 1+4*(a:ℚ)/j≤r^(4*a) := by
    simpa [r,div_eq_mul_inv,mul_assoc] using basic
  have wh : 2*(a:ℚ)/j≤1 := (div_le_one jp).mpr (by linarith)
  have necessary : 1≤(1-2*(a:ℚ)/j)*(1+4*(a:ℚ)/j) := by
    have k := mul_nonneg ap (sub_nonneg.mpr cut)
    field_simp [jp.ne']
    nlinarith
  have combined := necessary.trans (mul_le_mul_of_nonneg_left raised (sub_nonneg.mpr wh))
  have invert : ((j:ℚ)/(j+1))=1/r := by
    dsimp [r]
    field_simp
  rw [invert,one_div_pow]
  exact (div_le_iff₀ (pow_pos rp _)).mpr combined

/-- Use the central binomial coefficient of 2^j to halve the block exponent. -/
theorem sharp_model_block {a j : ℕ} (positive : 0<a) (pos : 0<j) (small : 4*a≤j) {Q : Finset ℕ}
    (data : ∀ p∈Q, p.Prime ∧ 2^j≤p ∧ p<2^(j+1)) :
    ((j:ℚ)/(j+1))^(4*a) ≤ ∏ p∈Q,(1-(a:ℚ)/p) := by
  let b : ℚ := 2^j
  have bp : 0<b := by dsimp [b]; positivity
  have jp : 0<(j:ℚ) := by exact_mod_cast pos
  have ap : 0≤(a:ℚ) := by positivity
  have smaller : a≤2^j := (show a≤j by omega).trans j.lt_two_pow_self.le
  have scale : (a:ℚ)≤b := by dsimp [b]; exact_mod_cast smaller
  have ratio : (a:ℚ)/b≤1 := (div_le_one bp).mpr scale
  have card : (j:ℚ)*Q.card≤2*b := by
    dsimp [b]
    exact_mod_cast sharp_prime_card (by omega) data
  have dent : (Q.card:ℚ)*((a:ℚ)/b)≤2*a/j := by
    apply (le_div_iff₀ jp).mpr
    calc _ = ((a:ℚ)/b)*(j*Q.card) := by ring
         _ ≤ ((a:ℚ)/b)*(2*b) := mul_le_mul_of_nonneg_left card (div_nonneg ap bp.le)
         _ = 2*a := by field_simp
  have convex := one_add_mul_le_pow (a:=-((a:ℚ)/b)) (by linarith : -2 ≤ -((a:ℚ)/b)) Q.card
  have all : (1-(a:ℚ)/b)^Q.card ≤ ∏p∈Q,(1-(a:ℚ)/p) := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr ratio)
    intro p hp
    have lower : b≤p := by dsimp [b]; exact_mod_cast (data p hp).2.1
    exact sub_le_sub_left (div_le_div_of_nonneg_left ap bp lower) 1
  calc ((j:ℚ)/(j+1))^(4*a) ≤ 1-2*(a:ℚ)/j := sharp_lower_power pos small
       _ ≤ 1-Q.card*((a:ℚ)/b) := sub_le_sub_left dent 1
       _ = 1+Q.card*(-((a:ℚ)/b)) := by ring
       _ ≤ (1+ -((a:ℚ)/b))^Q.card := convex
       _ = (1-(a:ℚ)/b)^Q.card := by rw [sub_eq_add_neg]
       _ ≤ _ := all


theorem sharp_model_blocks {a L : ℕ} (positive : 0<a) (pos : 0<L) (start : 4*a≤L)
    (m : ℕ) (Q : Finset ℕ)
    (data : ∀ p∈Q, p.Prime ∧ 2^L≤p ∧ p<2^(L+m)) :
    ((L:ℚ)/(L+m))^(4*a) ≤ ∏p∈Q,(1-(a:ℚ)/p) := by
  classical
  induction m generalizing Q with
  | zero =>
    have empty : Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨_,lo,hi⟩ := data p hp
      simp only [Nat.add_zero] at hi
      exact hi.not_ge lo)
    have nz : (L:ℚ)≠0 := by exact_mod_cast pos.ne'
    simp [empty,nz]
  | succ m ih =>
    let j := L+m
    let F := Q.filter (fun p => p<2^j)
    let G := Q.filter (fun p => ¬p<2^j)
    have hf := ih F (by
      intro p hp
      obtain ⟨mem,sm⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,(data p mem).2.1,sm⟩)
    have hg : ((j:ℚ)/(j+1))^(4*a) ≤ ∏p∈G,(1-(a:ℚ)/p) :=
      sharp_model_block positive (by dsimp [j]; omega) (by dsimp [j]; omega) (by
        intro p hp
        obtain ⟨mem,nlow⟩ := mem_filter.mp hp
        exact ⟨(data p mem).1,by omega,(data p mem).2.2⟩)
    have jp : 0<(j:ℚ) := by exact_mod_cast (show 0<j by dsimp [j]; omega)
    have lownon : 0≤((L:ℚ)/(L+m))^(4*a) := by positivity
    have first : 0≤∏p∈F,(1-(a:ℚ)/p) := lownon.trans hf
    have combine := mul_le_mul hf hg (by positivity) first
    have parts := Finset.prod_filter_mul_prod_filter_not Q (fun p => p<2^j) (fun p => 1-(a:ℚ)/p)
    change (∏p∈F,(1-(a:ℚ)/p))*(∏p∈G,(1-(a:ℚ)/p)) = _ at parts
    rw [parts] at combine
    have ratio : (L:ℚ)/(L+(m+1:ℕ)) = ((L:ℚ)/(L+m))*((j:ℚ)/(j+1)) := by
      have castj : (j:ℚ)=(L:ℚ)+m := by dsimp [j]; push_cast; rfl
      push_cast
      rw [←castj,show (L:ℚ)+(m+1)=(j:ℚ)+1 by rw [castj]; ring]
      field_simp
    rw [ratio,mul_pow]
    exact combine

theorem sharp_euler_interval {a L r : ℕ} (positive : 0<a) (pos : 0<L) (start : 4*a≤L) (rpos : 0<r)
    (Q : Finset ℕ) (data : ∀ p∈Q, p.Prime ∧ 2^L≤p ∧ p<2^(r*L)) :
    (1:ℚ)≤ (r:ℚ)^(4*a)*∏p∈Q,(1-(a:ℚ)/p) := by
  have len : L≤r*L := Nat.le_mul_of_pos_left L rpos
  have sum : L+(r*L-L)=r*L := by omega
  have h := sharp_model_blocks positive pos start (r*L-L) Q (by
    intro p hp
    rw [sum]
    exact data p hp)
  have lp : 0<(L:ℚ) := by exact_mod_cast pos
  have rp : 0<(r:ℚ) := by exact_mod_cast rpos
  have den : (L:ℚ)+(r*L-L:ℕ) = (r:ℚ)*L := by exact_mod_cast sum
  rw [den,show (L:ℚ)/(r*L)=1/r by field_simp,one_div_pow] at h
  have z := (div_le_iff₀ (pow_pos rp _)).mp h
  simpa only [mul_comm] using z

theorem exists_precision (A a b s L : ℕ) :
    ∃ h≥L, A*(a*h+b)^s≤2^h := by
  let n := A+(a+b)+L+3*s+1
  let h := 2^(2*n)
  have nexp : n≤2^n := n.lt_two_pow_self.le
  have nh : n≤h := nexp.trans (Nat.pow_le_pow_right (by decide) (show n≤2*n by omega))
  have hpos : 0<h := by dsimp [h]; positivity
  have ca : A≤2^n := (show A≤n by dsimp [n]; omega).trans nexp
  have cb : a+b≤2^n := (show a+b≤n by dsimp [n]; omega).trans nexp
  have lin : a*h+b≤2^(3*n) := calc
    _ ≤ a*h+b*h := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpos) _
    _ = (a+b)*h := (Nat.add_mul _ _ _).symm
    _ ≤ 2^n*h := Nat.mul_le_mul_right _ cb
    _ = 2^(3*n) := by dsimp [h]; rw [←pow_add]; congr 1; omega
  have order : 1+3*s≤n := by dsimp [n]; omega
  have ex : n+3*n*s≤h := calc
    _ = n*(1+3*s) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left n order
    _ ≤ 2^n*2^n := Nat.mul_le_mul nexp nexp
    _ = h := by dsimp [h]; rw [←pow_add]; congr 1; omega
  refine ⟨h,(show L≤n by dsimp [n]; omega).trans nh,?_⟩
  calc
    _ ≤ 2^n*(2^(3*n))^s := Nat.mul_le_mul ca (Nat.pow_le_pow_left lin _)
    _ = 2^(n+3*n*s) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^h := Nat.pow_le_pow_right (by decide) ex

theorem sqrt_cost {S M T : ℕ} (size : S^2*M≤T) :
    S*Nat.sqrt (M*T)≤T := by
  have bound : (S*Nat.sqrt (M*T))^2≤T^2 := calc
    _ = S^2*(Nat.sqrt (M*T))^2 := mul_pow .. 
    _ ≤ S^2*(M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (S^2*M)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right T size
    _ = T^2 := (pow_two _).symm
  nlinarith

theorem positive_slack {m a B M T f g x : ℕ} (tp : 0<T)
    (supply : T ≤ m * g) (loss : 8*m*x≤T) (cover : g≤f+x)
    (base : 8*m*a≤B) (size : (8*m*a)^2*M≤T) (unit : 8*m*a≤T) :
    a*(T/B+Nat.sqrt (M*T)+1)<f := by
  let S := 8*m*a
  have cost₁ : S*(T/B)≤T :=
    (Nat.mul_le_mul_right (T/B) base).trans (by simpa [mul_comm] using Nat.div_mul_le_self T B)
  have cost₂ : S*Nat.sqrt (M*T)≤T := sqrt_cost size
  have cost : 8*(m*(a*(T/B+Nat.sqrt (M*T)+1)))≤3*T := calc
    _ = S*(T/B)+S*Nat.sqrt (M*T)+S := by dsimp [S]; ring
    _ ≤ T+T+T := Nat.add_le_add (Nat.add_le_add cost₁ cost₂) unit
    _ = 3*T := by ring
  have cov := supply.trans (Nat.mul_le_mul_left m cover)
  rw [Nat.mul_add] at cov
  have lost : 8*(m*x)≤T := by simpa only [Nat.mul_assoc] using loss
  by_contra! no
  have cmp := Nat.mul_le_mul_left m no
  omega

theorem higher_cofactor {n p i : ℕ} (hp : 0<p) (last : n%p=i) :
    p∣n-i ∧ ((∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)) ↔
      ∃ j : ℕ, 1≤j ∧ p^(j+1)≤2*(p*((n-i)/p%p^j)+i)) := by
  have split := Nat.mod_add_div n p
  have multiple : n-i=p*(n/p) := by omega
  have quotient : (n-i)/p=n/p := by rw [multiple,Nat.mul_div_cancel_left _ hp]
  have read (j : ℕ) : n%p^(j+1)=p*((n-i)/p%p^j)+i := by
    rw [pow_succ',Nat.mod_mul,quotient,last,Nat.add_comm]
  refine ⟨⟨n/p,multiple⟩,?_,?_⟩
  · rintro ⟨j,hj,hc⟩
    cases j with
    | zero => omega
    | succ j =>
      exact ⟨j,by omega,by simpa only [read] using hc⟩
  · rintro ⟨j,hj,hc⟩
    exact ⟨j+1,by omega,by simpa only [read] using hc⟩

theorem model_supply {T c A g : ℕ} {P : ℚ}
    (integral : (1:ℚ)≤(A:ℚ)*P)
    (compare : (T:ℚ)*P≤(c:ℚ)*g) : T≤(c*A)*g := by
  have bound : (T:ℚ)≤((c:ℚ)*A)*g := calc
    _ = (T:ℚ)*1 := (mul_one _).symm
    _ ≤ (T:ℚ)*((A:ℚ)*P) := mul_le_mul_of_nonneg_left integral (by positivity)
    _ = (A:ℚ)*((T:ℚ)*P) := by ring
    _ ≤ (A:ℚ)*((c:ℚ)*g) := mul_le_mul_of_nonneg_left compare (by positivity)
    _ = ((c:ℚ)*A)*g := by ring
  exact_mod_cast bound

set_option maxHeartbeats 900000 in
private theorem strict_budget (Pass : ℕ → ℕ → ℕ → Prop)
    (short : ∀ k h d B M L : ℕ, 4*h+4*Nat.clog 2 (8*(k+1))+18≤d →
      2*k+2≤B → k+1<M → (∀ p : ℕ, p.Prime → p∣M → p≤B) →
      let T := 2^(d*L)
      2^h*((range T).filter (fun t => Pass k (2^L) (M*(t+1)-1) ∧
        ¬Pass k B (M*(t+1)-1))).card≤T)
    (long : ∀ k : ℕ, ∃ c : ℕ, 0<c ∧ ∃ d₀ : ℕ, 0<d₀ ∧
      ∀ d≥d₀, ∀ M : ℕ, k+1<M → ∀ L₀ : ℕ, ∃ L≥L₀,
        let T := 2^(d*L)
        let Q := (Ico (2^L) (2^((d+1)*L))).filter Nat.Prime
        let G := (range T).filter (fun t => Pass k (2^L) (M*(t+1)-1))
        (T:ℚ)*(∏p∈Q,(1-((k+1:ℕ):ℚ)/p)) ≤ (c:ℚ)*G.card) :
    ∀ k : ℕ, ∃ B : ℕ, 2*k+2≤B ∧ ∀ M : ℕ, k+1<M →
      (∀ p : ℕ, p.Prime → p∣M → p≤B) → ∃ T : ℕ, ∃ E : Finset ℕ,
      E⊆range T ∧ E.card+(k+1)*(T/B+Nat.sqrt (M*T)+1)<T ∧
      ∀ t<T, t∉E → Pass k B (M*(t+1)-1) := by
  classical
  intro k
  obtain ⟨c,pc,d₀,pd₀,corr⟩ := long k
  let a := k+1
  let e := 4*Nat.clog 2 (8*a)+18
  obtain ⟨h,hh,precision⟩ := exists_precision (8*c) 4 (e+1) (4*a) d₀
  let d := 4*h+e
  have order : d₀≤d := by dsimp [d]; omega
  have pd : 0<d := by omega
  have dep : 4*h+4*Nat.clog 2 (8*(k+1))+18≤d := by dsimp [d,e,a]; omega
  let m := c*(d+1)^(4*a)
  have adequate : 8*m≤2^h := by
    dsimp [m,d]
    simpa only [Nat.add_assoc,Nat.mul_assoc] using precision
  let B := max (2*k+2) (8*m*a)
  have bbase : 2*k+2≤B := Nat.le_max_left .. 
  have budget : 8*m*a≤B := Nat.le_max_right .. 
  refine ⟨B,bbase,?_⟩
  intro M hm factors
  let L₀ := max (max 1 (4*a)) (max M ((8*m*a)^2*M+8*m*a))
  obtain ⟨L,hl,compare⟩ := corr d order M hm L₀
  have entry := (Nat.le_max_left (max 1 (4*a)) (max M ((8*m*a)^2*M+8*m*a))).trans hl
  have lpos : 0<L := by omega
  have atstart : 4*a≤L := by omega
  have large := (Nat.le_max_right (max 1 (4*a)) (max M ((8*m*a)^2*M+8*m*a))).trans hl
  let T := 2^(d*L)
  have horizon : L≤T :=
    (Nat.le_mul_of_pos_left L pd).trans (d*L).lt_two_pow_self.le
  have size : (8*m*a)^2*M≤T := by omega
  have unit : 8*m*a≤T := by omega
  have tp : 0<T := by dsimp [T]; positivity
  let Q := (Ico (2^L) (2^((d+1)*L))).filter Nat.Prime
  let G := (range T).filter (fun t => Pass k (2^L) (M*(t+1)-1))
  let F := (range T).filter (fun t => Pass k B (M*(t+1)-1))
  let X := (range T).filter (fun t => Pass k (2^L) (M*(t+1)-1) ∧ ¬Pass k B (M*(t+1)-1))
  let P := ∏p∈Q,(1-(a:ℚ)/p)
  change (T:ℚ)*P≤(c:ℚ)*G.card at compare
  have integral : (1:ℚ)≤((d+1:ℕ):ℚ)^(4*a)*P :=
    sharp_euler_interval (Nat.succ_pos k) lpos atstart (Nat.succ_pos d) Q (by
      intro p hp
      obtain ⟨iv,prime⟩ := mem_filter.mp hp
      exact ⟨prime,mem_Ico.mp iv⟩)
  have integral' : (1:ℚ)≤(((d+1)^(4*a):ℕ):ℚ)*P := by
    simpa only [Nat.cast_pow] using integral
  have supply : T ≤ m * G.card := model_supply integral' compare
  have loss : 2^h*X.card≤T := short k h d B M L dep bbase hm factors
  have small : 8*m*X.card≤T := (Nat.mul_le_mul_right _ adequate).trans loss
  have cover : G⊆F∪X := by
    intro t ht
    obtain ⟨inside,pass⟩ := mem_filter.mp ht
    by_cases yes : Pass k B (M*(t+1)-1)
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,yes⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,pass,yes⟩)
  have enough := positive_slack tp supply small ((card_le_card cover).trans (card_union_le _ _))
    budget size unit
  have fs : F⊆range T := Finset.filter_subset _ _
  have below : F.card≤T := by simpa only [card_range] using card_le_card fs
  refine ⟨T,range T \ F,Finset.sdiff_subset,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset fs,card_range]
    change T-F.card+a*(T/B+Nat.sqrt (M*T)+1)<T
    omega
  · intro t ht outside
    have inc : t∈F := by
      by_contra no
      exact outside (mem_sdiff.mpr ⟨mem_range.mpr ht,no⟩)
    exact (mem_filter.mp inc).2

/-- Exponentially small error when restoring the lower prime bands. -/
def H1 : Prop :=
  let Pass : ℕ → ℕ → ℕ → Prop := fun k C n =>
    ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
      ∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)
  ∀ k h d B M L : ℕ, 4*h+4*Nat.clog 2 (8*(k+1))+18≤d →
      2*k+2≤B → k+1<M → (∀ p : ℕ, p.Prime → p∣M → p≤B) →
      let T := 2^(d*L)
      2^h*((range T).filter (fun t => Pass k (2^L) (M*(t+1)-1) ∧
        ¬Pass k B (M*(t+1)-1))).card≤T

/-- On arbitrarily late dyadic prefixes, compare higher-carry survival with the
product of the independent local residue densities. -/
def H2 : Prop :=
  let Pass : ℕ → ℕ → ℕ → Prop := fun k C n =>
    ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
      ∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)
  ∀ k : ℕ, ∃ c : ℕ, 0<c ∧ ∃ d₀ : ℕ, 0<d₀ ∧
      ∀ d≥d₀, ∀ M : ℕ, k+1<M → ∀ L₀ : ℕ, ∃ L≥L₀,
        let T := 2^(d*L)
        let Q := (Ico (2^L) (2^((d+1)*L))).filter Nat.Prime
        let G := (range T).filter (fun t => Pass k (2^L) (M*(t+1)-1))
        (T:ℚ)*(∏p∈Q,(1-((k+1:ℕ):ℚ)/p)) ≤ (c:ℚ)*G.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro short long
  let Pass : ℕ → ℕ → ℕ → Prop := fun k C n =>
    ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
      ∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)
  have supply := strict_budget Pass short long
  intro k
  obtain ⟨B,base,find⟩ := supply k
  refine ⟨B,by omega,by omega,?_⟩
  intro M hm factors
  obtain ⟨T,E,inside,small,good⟩ := find M hm factors
  refine ⟨T,E,inside,small,?_⟩
  intro t ht outside p prime high i hi low
  have flip := higher_cofactor prime.pos low
  exact Or.inr (flip.2.mp ((good t ht outside) p prime high i hi flip.1))

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
