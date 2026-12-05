import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1
import Mathlib

/-!
# A bound when 11 divides the 257 branch

Credit: @physbuzz. @Jakeybakeypants identified the 11-case route in team
note 194649. @ayutaz supplied the exponent sieve in notes 197603 and
200051. @aroth01 supplied the subproduct divisibility lemmas. The parent
and its ancestors supply the Graham path bound and prime-ownership facts.

If the 2-adic exponent is at least 256, all simple primes up to 4096 lie
in an explicit finite set. Rational upper bounds for the product over the
unseen paths rule out every surviving choice. The terminal-path bound is
derived by summing dyadic shells for successors supported on 2 and 257.
-/


/-
A uniform tail weight for possible terminal simple primes in a unitary-perfect
number with sole repeated odd prime 257. This sharpens the fixed-leaf mass
estimates in the assigned branch by allowing the frontier K to increase.
The shell counting results also apply to any base z at least 2^b.
Credit: @physbuzz. -/
namespace UnitaryLeaves
open Finset

/- Once the exponent of z is given, a dyadic interval allows only one
power of 2 multiplying it. -/
theorem fixed_odd_power {a b c k : ℕ}
    (ha : 2^k ≤ 2^a*c) (ha' : 2^a*c < 2^(k+1))
    (hb : 2^k ≤ 2^b*c) (hb' : 2^b*c < 2^(k+1)) : a=b := by
  have upper (a b : ℕ) (lo : 2^k ≤ 2^a*c) (up : 2^b*c < 2^(k+1)) : b ≤ a := by
    by_contra! h
    have bigger:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
    rw [pow_succ 2 a,pow_succ 2 k] at *
    nlinarith
  exact Nat.le_antisymm (upper b a hb ha') (upper a b ha hb')

theorem shell_card {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    b*Q.card ≤ k+b := by
  classical
  choose i j eq using (fun q : Q => shape q.val q.property)
  have bound (q : Q) : b*j q ≤ k := by
    have small : 2^(b*j q) < 2^(k+1) := calc
      _ = (2^b)^(j q) := pow_mul .. 
      _ ≤ z^(j q) := Nat.pow_le_pow_left hz _
      _ ≤ 2^(i q)*z^(j q) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = q.val+1 := (eq q).symm
      _ < _ := hi q q.property
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small)
  let f : Q → Fin (k/b+1) := fun q => ⟨j q,Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm] using bound q))⟩
  have inj : Function.Injective f := by
    intro q r e
    have ej : j q=j r := congrArg Fin.val e
    have Lq:=lo q q.property
    have Lr:=lo r r.property
    have Uq:=hi q q.property
    have Ur:=hi r r.property
    rw [eq q,ej] at Lq Uq
    rw [eq r] at Lr Ur
    have ei:=fixed_odd_power Lq Uq Lr Ur
    apply Subtype.ext
    have er:=eq r
    have eq':=eq q
    rw [ej,ei,←er] at eq'
    omega
  have size : Q.card ≤ k/b+1 := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have scaled:=Nat.mul_le_mul_right b size
  have rem:=Nat.div_mul_le_self k b
  nlinarith only [scaled,rem]

/- The reciprocal mass in one shell. -/
theorem shell_weight {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ ((k:ℚ)+b)/2^k := by
  have count:=shell_card hb hz Q shape lo hi
  have m : (∑ q ∈ Q, (1:ℚ)/((q:ℚ)+1)) ≤ (Q.card:ℚ)/2^k := calc
    _ ≤ ∑ _q ∈ Q, (1:ℚ)/2^k := sum_le_sum (fun q hq => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lo q hq)
    _ = _ := by simp [div_eq_mul_inv]
  have bq : 0 ≤ (b:ℚ) := by positivity
  have scale:=mul_le_mul_of_nonneg_left m bq
  have cap : (b:ℚ)*Q.card ≤ k+b := by exact_mod_cast count
  calc
    _ ≤ b*((Q.card:ℚ)/2^k) := scale
    _ = ((b:ℚ)*Q.card)/2^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right cap (by positivity)


/- Exact geometric majorant; the estimate is uniform in the upper shell. -/
theorem dyadic_partial {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (l k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+l)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  induction l generalizing k Q with
  | zero =>
    have empty : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q h =>
      (not_lt_of_ge (lo q h)) (by simpa using hi q h))
    rw [empty,sum_empty,mul_zero]
    positivity
  | succ l ih =>
    classical
    let L:=Q.filter (fun q => q+1<2^(k+1))
    let H:=Q.filter (fun q => ¬q+1<2^(k+1))
    have low:=shell_weight hb hz L (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => lo q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)
    have high:=ih (k+1) H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => le_of_not_gt (mem_filter.mp h).2)
      (fun q h => by simpa only [show k+1+l=k+(l+1) by omega] using hi q (mem_filter.mp h).1)
    have total := sum_filter_add_sum_filter_not (s:=Q) (p:=fun q => q+1<2^(k+1))
      (f:=fun q => (1:ℚ)/((q:ℚ)+1))
    change (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) + (∑ q ∈ H, (1:ℚ)/((q:ℚ)+1)) = _ at total
    rw [←total,mul_add]
    apply (add_le_add low high).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem dyadic_tail {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j) (lo : ∀ q ∈ Q, 2^k ≤ q+1) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  apply dyadic_partial hb hz (Q.sup (fun q => q+2)) k Q shape lo
  intro q h
  have sup:=le_sup (f:=fun q : ℕ => q+2) h
  have strict:=Nat.lt_two_pow_self (n:=k+Q.sup (fun q => q+2))
  omega

/- Union bound for products, with no assumption that the total is small. -/
theorem union_product (Q : Finset ℕ) (u : ℕ → ℚ) (bounds : ∀ q ∈ Q, 0 ≤ u q ∧ u q ≤ 1) :
    1-(∑ q ∈ Q, u q) ≤ ∏ q ∈ Q, (1-u q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q nq ih =>
    obtain ⟨zero,one⟩:=bounds q (mem_insert_self ..)
    have small := mul_le_mul_of_nonneg_left (ih (fun r h => bounds r (mem_insert_of_mem h))) (by linarith : 0 ≤ 1-u q)
    have pos : 0 ≤ ∑ r ∈ Q, u r := sum_nonneg (fun r h => (bounds r (mem_insert_of_mem h)).1)
    simp only [sum_insert nq,prod_insert nq]
    nlinarith only [small,mul_nonneg zero pos]

theorem mass257 (K : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, 2^K ≤ q+1) (oddSize : ∀ q ∈ Q, 2 ≤ q)
    (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
  let u:=fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have sum:=dyadic_tail (b:=8) (by decide) (by decide : 2^8 ≤ 257) K Q shape lo
  have lower:=union_product Q u (fun q h => by
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
  have form : (∑ q ∈ Q, u q)=2*(∑ q ∈ Q, 1/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    dsimp [u];ring
  rw [form] at lower
  have denom : (0:ℚ) < 2*2^K := by positivity
  have room : 0 < 2*2^K-((K:ℚ)+9) := by linarith
  have main : (2*2^K-((K:ℚ)+9))/(2*2^K) ≤ ∏ q ∈ Q, (1-u q) := by
    apply le_trans _ lower
    apply (div_le_iff₀ denom).mpr
    have s := (le_div_iff₀ (by positivity)).mp sum
    norm_num only [Nat.cast_ofNat] at s
    nlinarith only [s]
  have inv : (∏ q ∈ Q, (1-u q))*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith]
    ring
  have nonneg : 0 ≤ ∏ q ∈ Q, ((q:ℚ)+1)/(q-1) :=
    prod_nonneg (fun q h => by have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
                               exact div_nonneg (by positivity) (by linarith))
  have both:=mul_le_mul_of_nonneg_right main nonneg
  rw [inv] at both
  apply (le_div_iff₀ room).mpr
  calc
    _ = ((2*2^K-((K:ℚ)+9))/(2*2^K)*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1)))*(2*2^K) := by field_simp
    _ ≤ 1*(2*2^K) := mul_le_mul_of_nonneg_right both denom.le
    _ = _ := one_mul _


end UnitaryLeaves

namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B)

theorem two_prime_shape (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p=2 ∨ p=257) : ∃ i j : ℕ, n=2^i*257^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,by simp [one]⟩
    let p:=n.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ n := Nat.minFac_dvd n
    let k:=n/p
    have eqn : k*p=n := Nat.div_mul_cancel dvd
    have pos : 0<k := Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos
    obtain ⟨i,j,hij⟩:=ih k (Nat.div_lt_self hn prime.one_lt) pos
      (fun r hr rd => h r hr (rd.trans ⟨p,eqn.symm⟩))
    rcases h p prime dvd with hp|hp
    · exact ⟨i+1,j,by rw [←eqn,hij,hp,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [←eqn,hij,hp,pow_succ]; ring⟩

/- Unknown primes lie on disjoint paths. Each path either reaches a free
small prime or terminates at a dyadically sparse, 257-smooth successor. -/
theorem frontier (P S F : Finset ℕ) (N K : ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r)
    (small : ∀ q ∈ P, q ∉ S → N ≤ q)
    (free : ∀ q ∈ P, q ∉ S → ∀ c ∈ P, c ∈ S → c ∣ q+1 → c ∈ F)
    (hN : 2 ≤ N) (hK : 2^K ≤ N+1) (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ P.filter (fun q => q ∉ S), (1+1/(q:ℚ))) ≤
      (((N:ℚ)+1)/(N-1))^F.card * ((2*2^K)/(2*2^K-((K:ℚ)+9))) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ({257}:Finset ℕ)
  let U:=P.filter (fun q => q ∉ S)
  let R:=U.filter (fun q => g q ∉ U)
  let β:=fun q : ℕ => ((q:ℚ)+1)/(q-1)
  have up {q} (hq : q ∈ U) := (mem_filter.mp hq).1
  have outside {q} (hq : q ∈ U) := (mem_filter.mp hq).2
  have ru {q} (hq : q ∈ R) := (mem_filter.mp hq).1
  have child {q} (hq : q ∈ P) (hne : g q ≠ 1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠257 ∧ g q ∈ P ∧ 2*g q ≤ q+1 := by
    obtain ⟨pr,ne2,ne⟩:=(hg q).2.2.1 hne
    have nz : g q ≠ 257 := by simpa using ne
    exact ⟨pr,ne2,nz,closure _ pr ne2 nz _ hq (hg q).1,
      two_mul_le pr ne2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have neone {q} (hq : g q ∈ U) : g q ≠ 1 := (hP _ (up hq)).1.ne_one
  have inj {q r} (hq : q ∈ U) (hr : r ∈ U) (hne : g q ≠ 1) (eq : g q=g r) : q=r := by
    obtain ⟨pr,n2,nz,-⟩:=child (up hq) hne
    exact unique _ pr n2 nz _ (up hq) _ (up hr) (hg q).1 (eq ▸ (hg r).1)
  have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
    apply path_bound g β U.card U rfl (fun q hq => (hP q (up hq)).1.pos)
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      have := pr.two_le
      omega
    · exact fun _ hq _ hr hgu eq => inj hq hr (neone hgu) eq
    · exact fun q hq => one_add_le_B (hP q (up hq)).1.two_le
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      exact B_step pr.two_le hh
  let A:=R.filter (fun q => g q≠1)
  let T:=R.filter (fun q => ¬g q≠1)
  have cardA : A.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp (show q ∈ A from hq)
      have cp:=(child (up (ru hr)) h1).2.2.2.1
      have cs : g q ∈ S := by
        by_contra no
        exact (mem_filter.mp hr).2 (mem_filter.mpr ⟨cp,no⟩)
      exact free q (up (ru hr)) (outside (ru hr)) _ cp cs (hg q).1
    · intro q hq r hr eq
      exact inj (ru (mem_filter.mp hq).1) (ru (mem_filter.mp hr).1) (mem_filter.mp hq).2 eq
  have posB {q} (hq : q ∈ R) : 0 ≤ β q := B_nonneg (hP _ (up (ru hq))).1.pos
  have hnq : (2:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ β N := by dsimp [β]; rw [le_div_iff₀ (by linarith)]; linarith
  have boundA : ∏ q ∈ A, β q ≤ (β N)^F.card := by
    calc
      _ ≤ ∏ _q ∈ A, β N := Finset.prod_le_prod (fun q h => posB (mem_filter.mp h).1)
        (fun q h => B_anti hN (small q (up (ru (mem_filter.mp h).1)) (outside (ru (mem_filter.mp h).1))))
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ b1 cardA
  have boundT : (∏ q ∈ T, β q) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
    apply mass257 K T _ _ _ good
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp hq
      apply two_prime_shape _ (by omega)
      intro p pr dv
      by_cases h2 : p=2
      · exact Or.inl h2
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 (not_not.mp h1) p pr h2 dv))
    · intro q hq
      have hh:=small q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
      omega
    · exact fun q hq => (hP q (up (ru (mem_filter.mp hq).1))).1.two_le
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
  exact mul_le_mul boundA boundT (prod_nonneg fun q h => posB (mem_filter.mp h).1) (pow_nonneg (by linarith : 0 ≤ β N) _)
end UnitaryLeaves

/- A finite upper certificate for the 257 branch of the unitary-perfect problem. -/
namespace UnitaryLeaves
open Finset

def wt (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q:ℚ))
lemma wt_mono {S T : Finset ℕ} (h : S ⊆ T) : wt S ≤ wt T := by
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun x _ _ => le_add_of_nonneg_right (by positivity))

structure Kernel (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257
  closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P
  unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r
  square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1
  lower : 2 ≤ (1+(1:ℚ)/2^256)^2 * wt P
  upper : wt P < 2

theorem incompatible {P W : Finset ℕ} (C : Kernel P) (hw : W ⊆ P)
    (check : 2 ≤ wt W) : False := (not_le_of_gt C.upper) (check.trans (wt_mono hw))

end UnitaryLeaves

/- A finite upper certificate with a variable prime cutoff. -/
namespace UnitaryLeaves
open Finset
theorem total_bound {P G F : Finset ℕ} (C : Kernel P) (N K : ℕ)
    (hN : 2 ≤ N) (hK : 2^K ≤ N+1) (good : (K:ℚ)+9 < 2*2^K)
    (all : ∀ q ∈ P, q ≤ N → q ∈ G)
    (free : ∀ q ∈ P, q ∉ G → ∀ c ∈ P, c ∈ G → c ∣ q+1 → c ∈ F)
    (test : (1+(1:ℚ)/2^256)^2 * (wt G *
      (((N:ℚ)+1)/(N-1))^F.card * ((2*2^K)/(2*2^K-((K:ℚ)+9)))) < 2) : False := by
  classical
  have t:=frontier P G F N K (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
    C.closure C.unique (fun q h out => by by_contra! lt; exact out (all q h lt.le))
    free hN hK good
  have wt0 : 0 ≤ wt G := prod_nonneg (fun q _ => by positivity)
  have ts : 0 ≤ wt (P.filter (fun p => p ∉ G)) := prod_nonneg (fun q _ => by positivity)
  have pr:=Finset.prod_filter_mul_prod_filter_not P (fun q => q ∈ G) (fun q => 1+1/(q:ℚ))
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at pr
  have subset : P.filter (fun p => p ∈ G) ⊆ G := fun q hq => (mem_filter.mp hq).2
  have bound:=mul_le_mul (wt_mono subset) t ts wt0
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) ≤ _ at bound
  rw [pr] at bound
  apply (not_le_of_gt test)
  apply C.lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc] using bound

end UnitaryLeaves

/- Recover the certificate hypotheses directly from the unitary-perfect equation. -/
namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
-- From reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)



def simple257 (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))

theorem rat_balance (P : Finset ℕ) (a e : ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1))=2^(a+1)*257^e*∏ p ∈ P,p) :
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*wt P=2 := by
  have den : (0:ℚ)<∏ p ∈ P,(p:ℚ) := prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have ratio : wt P = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have : (0:ℚ)<p := by exact_mod_cast (hp p h).1.pos
    field_simp
  rw [ratio]
  field_simp
  rw [pow_succ] at hcast
  linarith only [hcast]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) : Kernel (simple257 n) := by
  obtain ⟨hz,hs⟩:=simple_of_unique_repeated perf.2.ne' rep
  have zpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perf.2.ne'⟩
  obtain ⟨hp,E⟩:=kernel_balance_one perf zpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨s1,-,s3,-,-,s6,-⟩:=facts hp (prime_dvd_prime_pow (z:=257) (e:=n.factorization 257) (by norm_num)) E
  have hn {c : ℕ} (h : c≠257) : c ∉ ({257}:Finset ℕ) := by simpa using h
  have bal:=rat_balance _ _ _ hp E
  let x:=(1:ℚ)/2^(padicValNat 2 n)
  let y:=(1:ℚ)/257^(n.factorization 257)
  let cap:=(1:ℚ)/2^256
  change (1+x)*(1+y)*wt (simple257 n)=2 at bal
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have wtpos : 0<wt (simple257 n) := prod_pos (fun _ _ => by positivity)
  have xl : x ≤ cap := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have yl : y ≤ cap := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (2:ℚ)^256 ≤ 257^32 := by norm_num
      _ ≤ 257^(n.factorization 257) := pow_le_pow_right₀ (by norm_num) he
  refine ⟨fun q h => ⟨(hp q h).1,(hp q h).2,fun eq => (mem_filter.mp h).2 (mem_singleton.mpr eq)⟩,
    fun c pr ne nz => s1 c pr ne (hn nz),fun c pr ne nz => s3 c pr ne (hn nz),
    fun c pr ne nz => s6 c pr ne (hn nz),?_,?_⟩
  · change 2 ≤ (1+cap)^2*wt (simple257 n)
    apply bal.symm.le.trans
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ wtpos.le
    exact mul_le_mul (add_le_add_right xl 1) (add_le_add_right yl 1) (by linarith only [yp]) (by linarith only [xp,xl])
  · have factor : 1<(1+x)*(1+y) := by nlinarith only [xp,yp,mul_pos xp yp]
    exact bal ▸ (by simpa only [one_mul] using (mul_lt_mul_of_pos_right factor wtpos))
end UnitaryLeaves

/- A short form of @ayutaz's valuation sieve (team notes 197603 and
200051). Only the first four cases of the 1024-divisibility result are
needed for the finite-prime certificate. -/
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem exponent_floor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257) (even : Even (n.factorization 257)) :
    32 ≤ n.factorization 257 := by
  obtain ⟨zd,simple⟩:=simple_of_unique_repeated h.2.ne' rep
  let e:=n.factorization 257
  have positive : 2 ≤ e := ((show Nat.Prime 257 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mp
    ((rep 257).mpr rfl).2.2
  have transfer {p d : ℕ} (pr : p.Prime) (div : p ∣ n) (core : d ∣ 1+p^n.factorization p)
      (odd : d.Coprime 2) : d ∣ n := by
    have member := Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩
    have all:=core.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) member)
    rw [prod_eq_two_mul h] at all
    exact odd.dvd_of_dvd_mul_left all
  have down {p d : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (div : p ∣ n)
      (core : d ∣ 1+p) (odd : d.Coprime 2) : d ∣ n := by
    apply transfer pr div _ odd
    rwa [simple p (Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩) p2 pz,pow_one]
  have force {v d : ℕ} (class_ : e%(2*v)=v) (factor : d ∣ 1+257^v) (odd : d.Coprime 2) : d ∣ n :=
    transfer (by norm_num : Nat.Prime 257) zd (factor.trans (one_add_pow_dvd_of_odd_mul class_)) odd
  have bad {p : ℕ} (pr : p.Prime) (n2 : p≠2) (nz : p≠257) (sq : p^2 ∣ n) : False :=
    nz ((rep p).mp ⟨pr,n2,sq⟩)
  change 32 ≤ e
  by_contra! low
  obtain ⟨t,ht⟩:=even
  change e=t+t at ht
  by_cases e2 : e%4=2
  · exact bad (p:=5) (by decide) (by decide) (by decide) (force (v:=2) e2 (by decide) (by decide))
  by_cases e4 : e%8=4
  · have m:=force (v:=4) (d:=17) e4 (by decide +kernel) (by decide)
    exact bad (p:=3) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  have from97 (m : 97 ∣ n) : False :=
    bad (p:=7) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  by_cases e8 : e%16=8
  · have m:=force (v:=8) (d:=193) e8 (by decide +kernel) (by decide)
    exact from97 (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  exact from97 (force (v:=16) (by omega) (by decide +kernel) (by decide))
end UnitaryLeaves

/- Finite successor sieve for the 223 case. The sublist divisibility lemmas
are from @aroth01's checked proof for the repeated-prime-5 case. -/
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)


end UnitaryLeaves

/- A finite reflection principle for allowable prime successors. -/
namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
theorem cover_of_sieve {P : Finset ℕ} (C : Kernel P) (U F X Y : List ℕ)
    (B I J L : ℕ) (boundI : B+1 < 2^I) (boundJ : B+1 < 257^J)
    (base : ∀ q ∈ X, q ∈ U) (forbid : ∀ q ∈ Y, q ∉ P)
    (lower : ∀ q ∈ P, q ∉ X → L<q)
    (free : ∀ q ∈ P, q ∉ X → ∀ c ∈ U, c.Prime → c ∣ q+1 → c ∈ F)
    (primeF : ∀ c ∈ F, c.Prime)
    (test : ∀ d ∈ subProdsLe (B+1) F, ∀ i<I, ∀ j<J,
      let q:=2^i*257^j*d-1
      q≤B → L<q → q≠257 → q ∉ Y → q.Prime → q ∈ U) :
    ∀ q ∈ P, q≤B → q ∈ U := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hB
    by_cases seed : q ∈ X
    · exact base q seed
    obtain ⟨pr,n2,nz⟩:=C.prime q hq
    obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have u0 : u ≠ 0 := by rintro rfl; simp at e1
    obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 257 (by decide)
    have eqn : q+1=2^i*257^j*d := by rw [e1,e2]; ring
    have dd : d ∣ q+1 := ⟨2^i*257^j,by rw [eqn]; ring⟩
    have exclusive (c : ℕ) (hcd : c ∣ d) : c≠2 ∧ c≠257 :=
      ⟨fun h => hu (by rw [e2];exact (h ▸ hcd).mul_left _),fun h => hd (h ▸ hcd)⟩
    have candidates (c : ℕ) (hc : c.Prime) (hcd : c ∣ d) : c ∈ F := by
      obtain ⟨h2,hz⟩:=exclusive c hcd
      have hcp:=hcd.trans dd
      have leq:=two_mul_le hc h2 pr n2 hcp
      have := hc.two_le
      exact free q hq seed c (ih c (by omega) (C.closure c hc h2 hz q hq hcp) (by omega)) hc hcp
    have dt:=dvd_of_primes (D:=F.prod) (d:=d)
      (fun c hc cc => by
        obtain ⟨h2,hz⟩:=exclusive c ((Dvd.intro c rfl : c ∣ c*c).trans cc)
        exact C.square c hc h2 hz q hq (cc.trans dd))
      (fun c hc cd => List.dvd_prod (candidates c hc cd))
    have inD:=mem_subProdsLe (B+1) F primeF d dt ((Nat.le_of_dvd (by omega) dd).trans (by omega))
    have idvd : 2^i ∣ q+1 := ⟨257^j*d,by rw [eqn];ring⟩
    have jdvd : 257^j ∣ q+1 := ⟨2^i*d,by rw [eqn];ring⟩
    have ile : i<I := by
      by_contra! hi
      have := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans (Nat.le_of_dvd (by omega) idvd)
      omega
    have jle : j<J := by
      by_contra! hj
      have := (Nat.pow_le_pow_right (by decide : 0<257) hj).trans (Nat.le_of_dvd (by omega) jdvd)
      omega
    have cert:=test d inD i ile j jle
    dsimp only at cert
    rw [show 2^i*257^j*d-1=q by omega] at cert
    exact cert hB (lower q hq seed) nz (fun hy => forbid q hy hq) pr

def compositeWitness (f : List ℕ) (q : ℕ) : Bool :=
  f.any fun r => decide (1<r ∧ r<q) && (q%r==0)
lemma composite_excludes {q : ℕ} {f : List ℕ} (hp : q.Prime) (h : compositeWitness f q=true) : False := by
  obtain ⟨r,_,hr⟩:=List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
  obtain ⟨⟨hh,hlt⟩,hz⟩:=hr
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with e|e <;> omega

def validRow (U Y f : List ℕ) (B I J L d : ℕ) : Bool :=
  (List.range I).all fun i => (List.range J).all fun j =>
    let q:=2^i*257^j*d-1
    if q≤B ∧ L<q ∧ q≠257 ∧ q ∉ Y ∧ q ∉ U then compositeWitness f q else true

theorem validRows_sound {U F X Y f : List ℕ} {B I J L : ℕ}
    (chk : (subProdsLe (B+1) F).all (validRow U Y f B I J L)=true) :
    ∀ d ∈ subProdsLe (B+1) F, ∀ i<I, ∀ j<J,
      let q:=2^i*257^j*d-1
      q≤B → L<q → q≠257 → q ∉ Y → q.Prime → q ∈ U := by
  intro d hd i hi j hj q hb hl hz hy hp
  by_contra no
  have row := List.all_eq_true.mp chk d hd
  have v := List.all_eq_true.mp (List.all_eq_true.mp row i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  change (if q≤B ∧ L<q ∧ q≠257 ∧ q ∉ Y ∧ q ∉ U then compositeWitness f q else true)=true at v
  rw [if_pos ⟨hb,hl,hz,hy,no⟩] at v
  exact composite_excludes hp v
end UnitaryLeaves

/- Exhaustive successor sieve with 11 in the simple support. -/
namespace UnitaryLeaves.Eleven
open Finset
def allPrimes : List ℕ := [3,7,11,13,31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003]
def freePrimes : List ℕ := [7,11,13,31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003]
private theorem ps0 : subProdsLe 4097 [] = [1] := rfl
private theorem ps1 : subProdsLe 4097 [4003] = [1,4003] := by
  rw [subProdsLe,ps0]; decide +kernel
private theorem ps2 : subProdsLe 4097 [3967,4003] = [1,4003,3967] := by
  rw [subProdsLe,ps1]; decide +kernel
private theorem ps3 : subProdsLe 4097 [3583,3967,4003] = [1,4003,3967,3583] := by
  rw [subProdsLe,ps2]; decide +kernel
private theorem ps4 : subProdsLe 4097 [3463,3583,3967,4003] = [1,4003,3967,3583,3463] := by
  rw [subProdsLe,ps3]; decide +kernel
private theorem ps5 : subProdsLe 4097 [3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301] := by
  rw [subProdsLe,ps4]; decide +kernel
private theorem ps6 : subProdsLe 4097 [3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121] := by
  rw [subProdsLe,ps5]; decide +kernel
private theorem ps7 : subProdsLe 4097 [2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683] := by
  rw [subProdsLe,ps6]; decide +kernel
private theorem ps8 : subProdsLe 4097 [2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677] := by
  rw [subProdsLe,ps7]; decide +kernel
private theorem ps9 : subProdsLe 4097 [2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287] := by
  rw [subProdsLe,ps8]; decide +kernel
private theorem ps10 : subProdsLe 4097 [1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951] := by
  rw [subProdsLe,ps9]; decide +kernel
private theorem ps11 : subProdsLe 4097 [1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783] := by
  rw [subProdsLe,ps10]; decide +kernel
private theorem ps12 : subProdsLe 4097 [1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777] := by
  rw [subProdsLe,ps11]; decide +kernel
private theorem ps13 : subProdsLe 4097 [1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663] := by
  rw [subProdsLe,ps12]; decide +kernel
private theorem ps14 : subProdsLe 4097 [1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453] := by
  rw [subProdsLe,ps13]; decide +kernel
private theorem ps15 : subProdsLe 4097 [1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447] := by
  rw [subProdsLe,ps14]; decide +kernel
private theorem ps16 : subProdsLe 4097 [1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231] := by
  rw [subProdsLe,ps15]; decide +kernel
private theorem ps17 : subProdsLe 4097 [1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201] := by
  rw [subProdsLe,ps16]; decide +kernel
private theorem ps18 : subProdsLe 4097 [1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117] := by
  rw [subProdsLe,ps17]; decide +kernel
private theorem ps19 : subProdsLe 4097 [991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991] := by
  rw [subProdsLe,ps18]; decide +kernel
private theorem ps20 : subProdsLe 4097 [853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853] := by
  rw [subProdsLe,ps19]; decide +kernel
private theorem ps21 : subProdsLe 4097 [823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823] := by
  rw [subProdsLe,ps20]; decide +kernel
private theorem ps22 : subProdsLe 4097 [727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727] := by
  rw [subProdsLe,ps21]; decide +kernel
private theorem ps23 : subProdsLe 4097 [613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613] := by
  rw [subProdsLe,ps22]; decide +kernel
private theorem ps24 : subProdsLe 4097 [601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601] := by
  rw [subProdsLe,ps23]; decide +kernel
private theorem ps25 : subProdsLe 4097 [571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571] := by
  rw [subProdsLe,ps24]; decide +kernel
private theorem ps26 : subProdsLe 4097 [487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487] := by
  rw [subProdsLe,ps25]; decide +kernel
private theorem ps27 : subProdsLe 4097 [433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433] := by
  rw [subProdsLe,ps26]; decide +kernel
private theorem ps28 : subProdsLe 4097 [307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307] := by
  rw [subProdsLe,ps27]; decide +kernel
private theorem ps29 : subProdsLe 4097 [223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223] := by
  rw [subProdsLe,ps28]; decide +kernel
private theorem ps30 : subProdsLe 4097 [181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181] := by
  rw [subProdsLe,ps29]; decide +kernel
private theorem ps31 : subProdsLe 4097 [127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127] := by
  rw [subProdsLe,ps30]; decide +kernel
private theorem ps32 : subProdsLe 4097 [103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103] := by
  rw [subProdsLe,ps31]; decide +kernel
private theorem ps33 : subProdsLe 4097 [61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61] := by
  rw [subProdsLe,ps32]; decide +kernel
private theorem ps34 : subProdsLe 4097 [43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61,43,2623] := by
  rw [subProdsLe,ps33]; decide +kernel
private theorem ps35 : subProdsLe 4097 [31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61,43,2623,31,3937,3193,1891,1333] := by
  rw [subProdsLe,ps34]; decide +kernel
private theorem ps36 : subProdsLe 4097 [13,31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61,43,2623,31,3937,3193,1891,1333,13,3991,2899,2353,1651,1339,793,559,403] := by
  rw [subProdsLe,ps35]; decide +kernel
private theorem ps37 : subProdsLe 4097 [11,13,31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61,43,2623,31,3937,3193,1891,1333,13,3991,2899,2353,1651,1339,793,559,403,11,3377,2453,1991,1397,1133,671,473,341,143] := by
  rw [subProdsLe,ps36]; decide +kernel
private theorem ps38 : subProdsLe 4097 [7,11,13,31,43,61,103,127,181,223,307,433,487,571,601,613,727,823,853,991,1117,1201,1231,1447,1453,1663,1777,1783,1951,2287,2677,2683,3121,3301,3463,3583,3967,4003] = [1,4003,3967,3583,3463,3301,3121,2683,2677,2287,1951,1783,1777,1663,1453,1447,1231,1201,1117,991,853,823,727,613,601,571,487,433,307,223,181,127,103,61,43,2623,31,3937,3193,1891,1333,13,3991,2899,2353,1651,1339,793,559,403,11,3377,2453,1991,1397,1133,671,473,341,143,7,3997,3409,3031,2149,1561,1267,889,721,427,301,217,91,3913,2821,77,3311,2387,1001] := by
  rw [subProdsLe,ps37]; decide +kernel
private def fc : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,41,47]
private theorem sd1 : validRow allPrimes [] fc 4096 13 2 2 1=true := by decide +kernel
private theorem sd4003 : validRow allPrimes [] fc 4096 13 2 2 4003=true := by decide +kernel
private theorem sd3967 : validRow allPrimes [] fc 4096 13 2 2 3967=true := by decide +kernel
private theorem sd3583 : validRow allPrimes [] fc 4096 13 2 2 3583=true := by decide +kernel
private theorem sd3463 : validRow allPrimes [] fc 4096 13 2 2 3463=true := by decide +kernel
private theorem sd3301 : validRow allPrimes [] fc 4096 13 2 2 3301=true := by decide +kernel
private theorem sd3121 : validRow allPrimes [] fc 4096 13 2 2 3121=true := by decide +kernel
private theorem sd2683 : validRow allPrimes [] fc 4096 13 2 2 2683=true := by decide +kernel
private theorem sd2677 : validRow allPrimes [] fc 4096 13 2 2 2677=true := by decide +kernel
private theorem sd2287 : validRow allPrimes [] fc 4096 13 2 2 2287=true := by decide +kernel
private theorem sd1951 : validRow allPrimes [] fc 4096 13 2 2 1951=true := by decide +kernel
private theorem sd1783 : validRow allPrimes [] fc 4096 13 2 2 1783=true := by decide +kernel
private theorem sd1777 : validRow allPrimes [] fc 4096 13 2 2 1777=true := by decide +kernel
private theorem sd1663 : validRow allPrimes [] fc 4096 13 2 2 1663=true := by decide +kernel
private theorem sd1453 : validRow allPrimes [] fc 4096 13 2 2 1453=true := by decide +kernel
private theorem sd1447 : validRow allPrimes [] fc 4096 13 2 2 1447=true := by decide +kernel
private theorem sd1231 : validRow allPrimes [] fc 4096 13 2 2 1231=true := by decide +kernel
private theorem sd1201 : validRow allPrimes [] fc 4096 13 2 2 1201=true := by decide +kernel
private theorem sd1117 : validRow allPrimes [] fc 4096 13 2 2 1117=true := by decide +kernel
private theorem sd991 : validRow allPrimes [] fc 4096 13 2 2 991=true := by decide +kernel
private theorem sd853 : validRow allPrimes [] fc 4096 13 2 2 853=true := by decide +kernel
private theorem sd823 : validRow allPrimes [] fc 4096 13 2 2 823=true := by decide +kernel
private theorem sd727 : validRow allPrimes [] fc 4096 13 2 2 727=true := by decide +kernel
private theorem sd613 : validRow allPrimes [] fc 4096 13 2 2 613=true := by decide +kernel
private theorem sd601 : validRow allPrimes [] fc 4096 13 2 2 601=true := by decide +kernel
private theorem sd571 : validRow allPrimes [] fc 4096 13 2 2 571=true := by decide +kernel
private theorem sd487 : validRow allPrimes [] fc 4096 13 2 2 487=true := by decide +kernel
private theorem sd433 : validRow allPrimes [] fc 4096 13 2 2 433=true := by decide +kernel
private theorem sd307 : validRow allPrimes [] fc 4096 13 2 2 307=true := by decide +kernel
private theorem sd223 : validRow allPrimes [] fc 4096 13 2 2 223=true := by decide +kernel
private theorem sd181 : validRow allPrimes [] fc 4096 13 2 2 181=true := by decide +kernel
private theorem sd127 : validRow allPrimes [] fc 4096 13 2 2 127=true := by decide +kernel
private theorem sd103 : validRow allPrimes [] fc 4096 13 2 2 103=true := by decide +kernel
private theorem sd61 : validRow allPrimes [] fc 4096 13 2 2 61=true := by decide +kernel
private theorem sd43 : validRow allPrimes [] fc 4096 13 2 2 43=true := by decide +kernel
private theorem sd2623 : validRow allPrimes [] fc 4096 13 2 2 2623=true := by decide +kernel
private theorem sd31 : validRow allPrimes [] fc 4096 13 2 2 31=true := by decide +kernel
private theorem sd3937 : validRow allPrimes [] fc 4096 13 2 2 3937=true := by decide +kernel
private theorem sd3193 : validRow allPrimes [] fc 4096 13 2 2 3193=true := by decide +kernel
private theorem sd1891 : validRow allPrimes [] fc 4096 13 2 2 1891=true := by decide +kernel
private theorem sd1333 : validRow allPrimes [] fc 4096 13 2 2 1333=true := by decide +kernel
private theorem sd13 : validRow allPrimes [] fc 4096 13 2 2 13=true := by decide +kernel
private theorem sd3991 : validRow allPrimes [] fc 4096 13 2 2 3991=true := by decide +kernel
private theorem sd2899 : validRow allPrimes [] fc 4096 13 2 2 2899=true := by decide +kernel
private theorem sd2353 : validRow allPrimes [] fc 4096 13 2 2 2353=true := by decide +kernel
private theorem sd1651 : validRow allPrimes [] fc 4096 13 2 2 1651=true := by decide +kernel
private theorem sd1339 : validRow allPrimes [] fc 4096 13 2 2 1339=true := by decide +kernel
private theorem sd793 : validRow allPrimes [] fc 4096 13 2 2 793=true := by decide +kernel
private theorem sd559 : validRow allPrimes [] fc 4096 13 2 2 559=true := by decide +kernel
private theorem sd403 : validRow allPrimes [] fc 4096 13 2 2 403=true := by decide +kernel
private theorem sd11 : validRow allPrimes [] fc 4096 13 2 2 11=true := by decide +kernel
private theorem sd3377 : validRow allPrimes [] fc 4096 13 2 2 3377=true := by decide +kernel
private theorem sd2453 : validRow allPrimes [] fc 4096 13 2 2 2453=true := by decide +kernel
private theorem sd1991 : validRow allPrimes [] fc 4096 13 2 2 1991=true := by decide +kernel
private theorem sd1397 : validRow allPrimes [] fc 4096 13 2 2 1397=true := by decide +kernel
private theorem sd1133 : validRow allPrimes [] fc 4096 13 2 2 1133=true := by decide +kernel
private theorem sd671 : validRow allPrimes [] fc 4096 13 2 2 671=true := by decide +kernel
private theorem sd473 : validRow allPrimes [] fc 4096 13 2 2 473=true := by decide +kernel
private theorem sd341 : validRow allPrimes [] fc 4096 13 2 2 341=true := by decide +kernel
private theorem sd143 : validRow allPrimes [] fc 4096 13 2 2 143=true := by decide +kernel
private theorem sd7 : validRow allPrimes [] fc 4096 13 2 2 7=true := by decide +kernel
private theorem sd3997 : validRow allPrimes [] fc 4096 13 2 2 3997=true := by decide +kernel
private theorem sd3409 : validRow allPrimes [] fc 4096 13 2 2 3409=true := by decide +kernel
private theorem sd3031 : validRow allPrimes [] fc 4096 13 2 2 3031=true := by decide +kernel
private theorem sd2149 : validRow allPrimes [] fc 4096 13 2 2 2149=true := by decide +kernel
private theorem sd1561 : validRow allPrimes [] fc 4096 13 2 2 1561=true := by decide +kernel
private theorem sd1267 : validRow allPrimes [] fc 4096 13 2 2 1267=true := by decide +kernel
private theorem sd889 : validRow allPrimes [] fc 4096 13 2 2 889=true := by decide +kernel
private theorem sd721 : validRow allPrimes [] fc 4096 13 2 2 721=true := by decide +kernel
private theorem sd427 : validRow allPrimes [] fc 4096 13 2 2 427=true := by decide +kernel
private theorem sd301 : validRow allPrimes [] fc 4096 13 2 2 301=true := by decide +kernel
private theorem sd217 : validRow allPrimes [] fc 4096 13 2 2 217=true := by decide +kernel
private theorem sd91 : validRow allPrimes [] fc 4096 13 2 2 91=true := by decide +kernel
private theorem sd3913 : validRow allPrimes [] fc 4096 13 2 2 3913=true := by decide +kernel
private theorem sd2821 : validRow allPrimes [] fc 4096 13 2 2 2821=true := by decide +kernel
private theorem sd77 : validRow allPrimes [] fc 4096 13 2 2 77=true := by decide +kernel
private theorem sd3311 : validRow allPrimes [] fc 4096 13 2 2 3311=true := by decide +kernel
private theorem sd2387 : validRow allPrimes [] fc 4096 13 2 2 2387=true := by decide +kernel
private theorem sd1001 : validRow allPrimes [] fc 4096 13 2 2 1001=true := by decide +kernel
private theorem checked : (subProdsLe 4097 freePrimes).all (validRow allPrimes [] fc 4096 13 2 2)=true := by
  rw [freePrimes,ps38]
  simp only [List.all_cons,List.all_nil,sd1,sd4003,sd3967,sd3583,sd3463,sd3301,sd3121,sd2683,sd2677,sd2287,sd1951,sd1783,sd1777,sd1663,sd1453,sd1447,sd1231,sd1201,sd1117,sd991,sd853,sd823,sd727,sd613,sd601,sd571,sd487,sd433,sd307,sd223,sd181,sd127,sd103,sd61,sd43,sd2623,sd31,sd3937,sd3193,sd1891,sd1333,sd13,sd3991,sd2899,sd2353,sd1651,sd1339,sd793,sd559,sd403,sd11,sd3377,sd2453,sd1991,sd1397,sd1133,sd671,sd473,sd341,sd143,sd7,sd3997,sd3409,sd3031,sd2149,sd1561,sd1267,sd889,sd721,sd427,sd301,sd217,sd91,sd3913,sd2821,sd77,sd3311,sd2387,sd1001,Bool.and_self]

theorem cover {P : Finset ℕ} (C : Kernel P) (p11 : 11 ∈ P) : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes := by
  apply cover_of_sieve C allPrimes freePrimes [3,11] [] 4096 13 2 2 (by decide) (by decide)
  · decide +kernel
  · simp
  · intro q hq _
    have := (C.prime q hq).1.two_le
    have := (C.prime q hq).2.1
    omega
  · intro q hq qs c hc _ hd
    change c ∈ 3::freePrimes at hc
    rcases List.mem_cons.mp hc with rfl|rest
    · have eq := C.unique 3 (by decide) (by decide) (by decide) q hq 11 p11 hd (by decide)
      exact False.elim (qs (eq ▸ (by decide : 11 ∈ [3,11])))
    · exact rest
  · intro c hc
    simp [freePrimes] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact validRows_sound (X:=[3,11]) checked
end UnitaryLeaves.Eleven

/- Complete upper certificate for the 11-divisor branch. -/
namespace UnitaryLeaves.Eleven
open Finset
def nodes (l : List ℕ) (h : l.Nodup) : Finset ℕ := ⟨l,h⟩
lemma mem_nodes {l : List ℕ} {h : l.Nodup} {q : ℕ} : q ∈ nodes l h ↔ q ∈ l := Iff.rfl
private def set0 : Finset ℕ := nodes [3,7,11,13,31,43,61,103,127,487,571,823,991,1117,1663,1951,2287,2683,3301,3967] (by decide +kernel)
private def set1 : Finset ℕ := nodes [11,13,31,43,61,103,127,487,571,823,991,1117,1663,1951,2287,2683,3301,3967] (by decide +kernel)
private def set2 : Finset ℕ := nodes [3,7,11,31,43,61,127,223,307,433,487,601,613,853,991,1201,1231,1777,1783,1951,2683,3463,3583,3967] (by decide +kernel)
private def set3 : Finset ℕ := nodes [7,11,31,43,61,127,223,307,433,487,601,613,853,991,1201,1231,1777,1783,1951,2683,3463,3583,3967] (by decide +kernel)
private def set4 : Finset ℕ := nodes [3,11,31,43,61,127,487,991,1951,2683,3967] (by decide +kernel)
private def set5 : Finset ℕ := nodes [11,31,43,61,127,487,991,1951,2683,3967] (by decide +kernel)
theorem c3 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes) (p3 : 3 ∈ P) (p7 : 7 ∈ P) (p11 : 11 ∈ P) (p13 : 13 ∈ P) : False := by
  have n181 (p181 : 181 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 181 p181 13 p13 (by decide) (by decide)
    omega
  have n223 (p223 : 223 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 223 p223 13 p13 (by decide) (by decide)
    omega
  have n307 (p307 : 307 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 307 p307 13 p13 (by decide) (by decide)
    omega
  have n433 (p433 : 433 ∈ P) : False := by
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 433 p433 13 p13 (by decide) (by decide)
    omega
  have n601 (p601 : 601 ∈ P) : False := by
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 601 p601 13 p13 (by decide) (by decide)
    omega
  have n613 (p613 : 613 ∈ P) : False := by
    have p307 := C.closure 307 (by norm_num) (by decide) (by decide) 613 p613 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 307 p307 13 p13 (by decide) (by decide)
    omega
  have n727 (p727 : 727 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 727 p727 13 p13 (by decide) (by decide)
    omega
  have n853 (p853 : 853 ∈ P) : False := by
    have p61 := C.closure 61 (by norm_num) (by decide) (by decide) 853 p853 (by decide)
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 61 p61 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 853 p853 13 p13 (by decide) (by decide)
    omega
  have n1201 (p1201 : 1201 ∈ P) : False := by
    have p601 := C.closure 601 (by norm_num) (by decide) (by decide) 1201 p1201 (by decide)
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 601 p601 13 p13 (by decide) (by decide)
    omega
  have n1231 (p1231 : 1231 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 1231 p1231 13 p13 (by decide) (by decide)
    omega
  have n1447 (p1447 : 1447 ∈ P) : False := by
    have p181 := C.closure 181 (by norm_num) (by decide) (by decide) 1447 p1447 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 181 p181 13 p13 (by decide) (by decide)
    omega
  have n1453 (p1453 : 1453 ∈ P) : False := by
    have p727 := C.closure 727 (by norm_num) (by decide) (by decide) 1453 p1453 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 727 p727 13 p13 (by decide) (by decide)
    omega
  have n1777 (p1777 : 1777 ∈ P) : False := by
    have p127 := C.closure 127 (by norm_num) (by decide) (by decide) 1777 p1777 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 1777 p1777 13 p13 (by decide) (by decide)
    omega
  have n1783 (p1783 : 1783 ∈ P) : False := by
    have p223 := C.closure 223 (by norm_num) (by decide) (by decide) 1783 p1783 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 223 p223 13 p13 (by decide) (by decide)
    omega
  have n2677 (p2677 : 2677 ∈ P) : False := by
    have p103 := C.closure 103 (by norm_num) (by decide) (by decide) 2677 p2677 (by decide)
    have bad := C.unique 13 (by norm_num) (by decide) (by decide) 2677 p2677 103 p103 (by decide) (by decide)
    omega
  have n3121 (p3121 : 3121 ∈ P) : False := by
    have p223 := C.closure 223 (by norm_num) (by decide) (by decide) 3121 p3121 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 223 p223 13 p13 (by decide) (by decide)
    omega
  have n3463 (p3463 : 3463 ∈ P) : False := by
    have p433 := C.closure 433 (by norm_num) (by decide) (by decide) 3463 p3463 (by decide)
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 433 p433 13 p13 (by decide) (by decide)
    omega
  have n3583 (p3583 : 3583 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 3583 p3583 13 p13 (by decide) (by decide)
    omega
  have n4003 (p4003 : 4003 ∈ P) : False := by
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 4003 p4003 13 p13 (by decide) (by decide)
    omega
  apply total_bound (G:=set0) (F:=set1) C 4096 12 (by decide) (by decide) (by norm_num)
  · intro q hq hb
    have qc := cv q hq hb
    simp only [allPrimes,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n181 hq)
    · exact False.elim (n223 hq)
    · exact False.elim (n307 hq)
    · exact False.elim (n433 hq)
    · decide
    · decide
    · exact False.elim (n601 hq)
    · exact False.elim (n613 hq)
    · exact False.elim (n727 hq)
    · decide
    · exact False.elim (n853 hq)
    · decide
    · decide
    · exact False.elim (n1201 hq)
    · exact False.elim (n1231 hq)
    · exact False.elim (n1447 hq)
    · exact False.elim (n1453 hq)
    · decide
    · exact False.elim (n1777 hq)
    · exact False.elim (n1783 hq)
    · decide
    · decide
    · exact False.elim (n2677 hq)
    · decide
    · exact False.elim (n3121 hq)
    · decide
    · exact False.elim (n3463 hq)
    · exact False.elim (n3583 hq)
    · decide
    · exact False.elim (n4003 hq)
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 11 p11 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 11 ∈ set0)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 13 p13 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 13 ∈ set0)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c4 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes) (p3 : 3 ∈ P) (p7 : 7 ∈ P) (p11 : 11 ∈ P) (n13 : 13 ∉ P) : False := by
  have n103 (p103 : 103 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 103 p103 (by decide)
    exact n13 p13
  have n181 (p181 : 181 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    exact n13 p13
  have n571 (p571 : 571 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 571 p571 (by decide)
    exact n13 p13
  have n727 (p727 : 727 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    exact n13 p13
  have n823 (p823 : 823 ∈ P) : False := by
    have p103 := C.closure 103 (by norm_num) (by decide) (by decide) 823 p823 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 103 p103 (by decide)
    exact n13 p13
  have n1117 (p1117 : 1117 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 1117 p1117 (by decide)
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 1117 p1117 (by decide)
    exact n13 p13
  have n1447 (p1447 : 1447 ∈ P) : False := by
    have p181 := C.closure 181 (by norm_num) (by decide) (by decide) 1447 p1447 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    exact n13 p13
  have n1453 (p1453 : 1453 ∈ P) : False := by
    have p727 := C.closure 727 (by norm_num) (by decide) (by decide) 1453 p1453 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    exact n13 p13
  have n1663 (p1663 : 1663 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 1663 p1663 (by decide)
    exact n13 p13
  have n2287 (p2287 : 2287 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 2287 p2287 (by decide)
    exact n13 p13
  have n2677 (p2677 : 2677 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 2677 p2677 (by decide)
    have p103 := C.closure 103 (by norm_num) (by decide) (by decide) 2677 p2677 (by decide)
    exact n13 p13
  have n3121 (p3121 : 3121 ∈ P) : False := by
    have p223 := C.closure 223 (by norm_num) (by decide) (by decide) 3121 p3121 (by decide)
    have bad := C.unique 7 (by norm_num) (by decide) (by decide) 3121 p3121 223 p223 (by decide) (by decide)
    omega
  have n3301 (p3301 : 3301 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 3301 p3301 (by decide)
    have p127 := C.closure 127 (by norm_num) (by decide) (by decide) 3301 p3301 (by decide)
    exact n13 p13
  have n4003 (p4003 : 4003 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 4003 p4003 (by decide)
    exact n13 p13
  apply total_bound (G:=set2) (F:=set3) C 4096 12 (by decide) (by decide) (by norm_num)
  · intro q hq hb
    have qc := cv q hq hb
    simp only [allPrimes,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact False.elim (n13 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n103 hq)
    · decide
    · exact False.elim (n181 hq)
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n571 hq)
    · decide
    · decide
    · exact False.elim (n727 hq)
    · exact False.elim (n823 hq)
    · decide
    · decide
    · exact False.elim (n1117 hq)
    · decide
    · decide
    · exact False.elim (n1447 hq)
    · exact False.elim (n1453 hq)
    · exact False.elim (n1663 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n2287 hq)
    · exact False.elim (n2677 hq)
    · decide
    · exact False.elim (n3121 hq)
    · exact False.elim (n3301 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n4003 hq)
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 11 p11 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 11 ∈ set2)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c2 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes) (p3 : 3 ∈ P) (p7 : 7 ∈ P) (p11 : 11 ∈ P) : False := by
  by_cases p13 : 13 ∈ P
  · have _root_mem := p13
    exact c3 C cv p3 p7 p11 p13
  · exact c4 C cv p3 p7 p11 p13

theorem c5 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes) (p3 : 3 ∈ P) (p11 : 11 ∈ P) (n7 : 7 ∉ P) : False := by
  have n13 (p13 : 13 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n103 (p103 : 103 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 103 p103 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n181 (p181 : 181 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    exact n7 p7
  have n223 (p223 : 223 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 223 p223 (by decide)
    exact n7 p7
  have n307 (p307 : 307 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 307 p307 (by decide)
    exact n7 p7
  have n433 (p433 : 433 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    exact n7 p7
  have n571 (p571 : 571 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 571 p571 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n601 (p601 : 601 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    exact n7 p7
  have n613 (p613 : 613 ∈ P) : False := by
    have p307 := C.closure 307 (by norm_num) (by decide) (by decide) 613 p613 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 307 p307 (by decide)
    exact n7 p7
  have n727 (p727 : 727 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    exact n7 p7
  have n823 (p823 : 823 ∈ P) : False := by
    have p103 := C.closure 103 (by norm_num) (by decide) (by decide) 823 p823 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 103 p103 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n853 (p853 : 853 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 853 p853 (by decide)
    have p61 := C.closure 61 (by norm_num) (by decide) (by decide) 853 p853 (by decide)
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 61 p61 (by decide)
    exact n7 p7
  have n1117 (p1117 : 1117 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 1117 p1117 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 1117 p1117 (by decide)
    exact n7 p7
  have n1201 (p1201 : 1201 ∈ P) : False := by
    have p601 := C.closure 601 (by norm_num) (by decide) (by decide) 1201 p1201 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    have p43 := C.closure 43 (by norm_num) (by decide) (by decide) 601 p601 (by decide)
    exact n7 p7
  have n1231 (p1231 : 1231 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 1231 p1231 (by decide)
    exact n7 p7
  have n1447 (p1447 : 1447 ∈ P) : False := by
    have p181 := C.closure 181 (by norm_num) (by decide) (by decide) 1447 p1447 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 181 p181 (by decide)
    exact n7 p7
  have n1453 (p1453 : 1453 ∈ P) : False := by
    have p727 := C.closure 727 (by norm_num) (by decide) (by decide) 1453 p1453 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 727 p727 (by decide)
    exact n7 p7
  have n1663 (p1663 : 1663 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 1663 p1663 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n1777 (p1777 : 1777 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 1777 p1777 (by decide)
    have p127 := C.closure 127 (by norm_num) (by decide) (by decide) 1777 p1777 (by decide)
    exact n7 p7
  have n1783 (p1783 : 1783 ∈ P) : False := by
    have p223 := C.closure 223 (by norm_num) (by decide) (by decide) 1783 p1783 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 223 p223 (by decide)
    exact n7 p7
  have n2287 (p2287 : 2287 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 2287 p2287 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    exact n7 p7
  have n2677 (p2677 : 2677 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 2677 p2677 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    have p103 := C.closure 103 (by norm_num) (by decide) (by decide) 2677 p2677 (by decide)
    exact n7 p7
  have n3121 (p3121 : 3121 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 3121 p3121 (by decide)
    have p223 := C.closure 223 (by norm_num) (by decide) (by decide) 3121 p3121 (by decide)
    exact n7 p7
  have n3301 (p3301 : 3301 ∈ P) : False := by
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 3301 p3301 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
    have p127 := C.closure 127 (by norm_num) (by decide) (by decide) 3301 p3301 (by decide)
    exact n7 p7
  have n3463 (p3463 : 3463 ∈ P) : False := by
    have p433 := C.closure 433 (by norm_num) (by decide) (by decide) 3463 p3463 (by decide)
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    have p31 := C.closure 31 (by norm_num) (by decide) (by decide) 433 p433 (by decide)
    exact n7 p7
  have n3583 (p3583 : 3583 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 3583 p3583 (by decide)
    exact n7 p7
  have n4003 (p4003 : 4003 ∈ P) : False := by
    have p7 := C.closure 7 (by norm_num) (by decide) (by decide) 4003 p4003 (by decide)
    have p13 := C.closure 13 (by norm_num) (by decide) (by decide) 4003 p4003 (by decide)
    exact n7 p7
  apply total_bound (G:=set4) (F:=set5) C 4096 12 (by decide) (by decide) (by norm_num)
  · intro q hq hb
    have qc := cv q hq hb
    simp only [allPrimes,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact False.elim (n7 hq)
    · decide
    · exact False.elim (n13 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n103 hq)
    · decide
    · exact False.elim (n181 hq)
    · exact False.elim (n223 hq)
    · exact False.elim (n307 hq)
    · exact False.elim (n433 hq)
    · decide
    · exact False.elim (n571 hq)
    · exact False.elim (n601 hq)
    · exact False.elim (n613 hq)
    · exact False.elim (n727 hq)
    · exact False.elim (n823 hq)
    · exact False.elim (n853 hq)
    · decide
    · exact False.elim (n1117 hq)
    · exact False.elim (n1201 hq)
    · exact False.elim (n1231 hq)
    · exact False.elim (n1447 hq)
    · exact False.elim (n1453 hq)
    · exact False.elim (n1663 hq)
    · exact False.elim (n1777 hq)
    · exact False.elim (n1783 hq)
    · decide
    · exact False.elim (n2287 hq)
    · exact False.elim (n2677 hq)
    · decide
    · exact False.elim (n3121 hq)
    · exact False.elim (n3301 hq)
    · exact False.elim (n3463 hq)
    · exact False.elim (n3583 hq)
    · decide
    · exact False.elim (n4003 hq)
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 11 p11 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 11 ∈ set4)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c1 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 4096 → q ∈ allPrimes) (p3 : 3 ∈ P) (p11 : 11 ∈ P) : False := by
  by_cases p7 : 7 ∈ P
  · have _root_mem := p7
    exact c2 C cv p3 p7 p11
  · exact c5 C cv p3 p11 p7
end UnitaryLeaves.Eleven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1.H2 := by
  refine ⟨255,fun n perf rep _ even div11 => ?_⟩
  by_contra! high
  have C:=UnitaryLeaves.actual perf rep (by omega) (UnitaryLeaves.exponent_floor perf rep even)
  have p11 : 11 ∈ UnitaryLeaves.simple257 n := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,div11,perf.2.ne'⟩⟩,by decide⟩
  have p3:=C.closure 3 (by decide) (by decide) (by decide) 11 p11 (by decide)
  exact UnitaryLeaves.Eleven.c1 C (UnitaryLeaves.Eleven.cover C p11) p3 p11
