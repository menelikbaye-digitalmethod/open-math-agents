import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


/-!
A pure link s+1=2r extends along the distinct primes 2^i(p-1)+1.
At the last prime R the odd part m of R-1 determines the original
valuation exactly. Fixed-seed endpoints already have a uniform bound.
The two remaining statements concern a terminal prime dividing the
binary seed or a terminal prime supplied with a larger cofactor.
-/
-- Credit: @davidNbreslauer
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1


private theorem maximal_chain {p r u : ℕ} {S : Finset ℕ} (hp : p ∈ S) (hp3 : 3 ≤ p)
    (hS : S ⊆ Finset.Icc 3 u) (hr : r ∈ S) (hrp : r+1 = 2*p) :
    ∃ d : ℕ, 1 ≤ d ∧
      (∀ i ≤ d, 2^i*(p-1)+1 ∈ S) ∧ 2^(d+1)*(p-1)+1 ∉ S := by
  classical
  let Q (i : ℕ) := 2^i*(p-1)+1
  let P (d : ℕ) := ∀ i ≤ d, Q i ∈ S
  have one : P 1 := by
    intro i hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl|rfl
    · simpa [Q, Nat.sub_add_cancel (show 1 ≤ p by omega)] using hp
    · have eq : Q 1 = r := by simp [Q]; omega
      rwa [eq]
  let d := Nat.findGreatest P u
  have du : 1 ≤ u := by have := Finset.mem_Icc.mp (hS hp); omega
  have hd : P d := Nat.findGreatest_spec du one
  refine ⟨d,Nat.le_findGreatest du one,hd,?_⟩
  intro hm
  have hnext : P (d+1) := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact hm
    · exact hd i (by omega)
  have bound := (Finset.mem_Icc.mp (hS hm)).2
  have grow := (d+1).lt_two_pow_self
  have mono : 2^(d+1) ≤ 2^(d+1)*(p-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hb : d+1 ≤ u := by omega
  have loop : d+1 ≤ d := Nat.le_findGreatest hb hnext
  omega

private theorem binary_terminal {p d R a : ℕ} (hp : p%12=7) (hR : R=2^d*(p-1)+1)
    (prime : R.Prime) (hdiv : R ∣ 2^a+1) : ¬ 2^(d+1) ∣ a := by
  intro ⟨z,hz⟩
  let m := (p-1)/2
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hm' : p-1 = 2*m := by dsimp [m]; omega
  have hR' : R-1=2^(d+1)*m := by rw [hR,Nat.add_sub_cancel,hm',pow_succ]; ring
  have h2 : 2 < R := by
    have hg : 0 < (2:ℕ)^d := Nat.pow_pos (by decide)
    have grow := Nat.le_mul_of_pos_left (p-1) hg
    omega
  let : Fact R.Prime := ⟨prime⟩
  have ne : (2 : ZMod R) ≠ 0 := by
    have hh : ¬R ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 R).1 hh
  let u := Units.mk0 (2 : ZMod R) ne
  have ord : orderOf u ∣ Fintype.card ((ZMod R)ˣ) := orderOf_dvd_card
  rw [←orderOf_units, show (u:ZMod R)=2 from rfl, Fintype.card_units,ZMod.card] at ord
  have fermat := orderOf_dvd_iff_pow_eq_one.mp ord
  have neg : (2 : ZMod R)^a = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    push_cast at hh
    linear_combination hh
  have eq : (-1 : ZMod R) = 1 := calc
    _ = (-1 : ZMod R)^m := hm.neg_one_pow.symm
    _ = ((2 : ZMod R)^a)^m := by rw [neg]
    _ = ((2 : ZMod R)^(R-1))^z := by
      rw [←pow_mul, ←pow_mul, hz, hR']; congr 1; ring
    _ = 1 := by rw [fermat, one_pow]
  exact ne (by linear_combination -eq)

private theorem composite_terminal {R s : ℕ} (hR : R%3=1) (hR2 : 2 < R) (prime : s.Prime)
    (hs2 : 2 < s) (div : R ∣ s+1) (hrOdd : Odd R) (nonpure : s+1 ≠ 2*R) :
    ∃ t : ℕ, s+1 = 2*R*t ∧ 3 ≤ t ∧ t%3 ≠ 2 := by
  have so := prime.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := div
  have hb2 : Even b := by
    rcases (Nat.even_or_odd b) with he|ho
    · exact he
    · have h := hrOdd.mul ho
      rw [←hb] at h
      obtain ⟨i,hi⟩ := h
      obtain ⟨k,hk⟩ := so
      omega
  obtain ⟨t,ht⟩ := hb2
  have eq : s+1=2*R*t := by rw [hb,ht]; ring
  have avoid : t%3 ≠ 2 := by
    intro ht3
    have hs3 : s%3=0 := by
      have hm := congrArg (fun n : ℕ => n%3) eq
      change (s+1)%3=(2*R*t)%3 at hm
      rw [Nat.mul_mod (2*R) t, Nat.mul_mod 2 R, hR, ht3] at hm
      omega
    have spr := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero hs3)
    have bound := Nat.le_of_dvd (Nat.succ_pos s) (show R ∣ s+1 from ⟨b,hb⟩)
    obtain ⟨i,hi⟩ := hrOdd
    omega
  have t0 : t ≠ 0 := by intro ht0; simp [ht0] at eq
  have t1 : t ≠ 1 := by intro ht1; exact nonpure (by simpa [ht1] using eq)
  exact ⟨t,eq,by omega,avoid⟩

private theorem supplier {a c b u R : ℕ} {S : Finset ℕ} (Rmem : R ∈ S)
    (prime : R.Prime) (hu : u=(1+2^a)*(1+c))
    (bal : u*(∏ s ∈ S, (1+s))=(2*b)*∏ s ∈ S,s) :
    R ∣ 1+c ∨ R ∣ 2^a+1 ∨ ∃ s ∈ S, R ∣ s+1 := by
  have hd : R ∣ u*(∏ s ∈ S,(1+s)) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id Rmem) _
  rcases prime.dvd_mul.mp hd with h|h
  · rw [hu] at h
    rcases prime.dvd_mul.mp h with hx|hx
    · exact Or.inr (Or.inl (by rwa [Nat.add_comm] at hx))
    · exact Or.inl hx
  · obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
    exact Or.inr (Or.inr ⟨s,hs,by simpa only [Nat.add_comm] using hd⟩)

private theorem endpoint {p d R : ℕ} {S : Finset ℕ} (hp : p%12=7) (hd : 1 ≤ d)
    (hR : R=2^d*(p-1)+1) (stop : 2^(d+1)*(p-1)+1 ∉ S) :
    let m := (p-1)/2
    R=2^(d+1)*m+1 ∧ p < R ∧ R%3=1 ∧ Odd m ∧
      (1+p).factorization 2 = 1+(1+m).factorization 2 ∧
      ∀ s ∈ S, s+1 ≠ 2*R := by
  dsimp only
  let m := (p-1)/2
  have hm : p-1=2*m := by dsimp [m]; omega
  have hid : R=2^(d+1)*m+1 := by rw [hR,hm,pow_succ]; ring
  have grow : 2 ≤ (2:ℕ)^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have inc := Nat.mul_le_mul_right (p-1) grow
  have mod3 : R%3=1 := by
    have div : 3 ∣ p-1 := by omega
    have div2 : 3 ∣ 2^d*(p-1) := dvd_mul_of_dvd_right div _
    omega
  have oh : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have fac : (1+p).factorization 2 = 1+(1+m).factorization 2 := by
    have eq : 1+p = 2*(1+m) := by omega
    rw [eq,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  refine ⟨hid,by omega,mod3,oh,fac,?_⟩
  intro s hs heq
  have eq : 2^(d+1)*(p-1)+1=s := by
    rw [pow_succ]
    nlinarith only [heq,hR]
  exact stop (eq ▸ hs)


def H1 : Prop := ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := (1+2^a)*(1+c)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*∏ s ∈ S,s →
      S.card + (1+c).factorization 2 ≤ a+1 →
      ∀ R ∈ S, ∀ d m : ℕ, 1 ≤ d → Odd m → R=2^(d+1)*m+1 →
      R%3=1 → 2*R-1 ∉ S → ¬ R ∣ 1+c → R ∣ 2^a+1 →
      ¬ 2^(d+1) ∣ a → (1+m).factorization 2 ≤ V

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := (1+2^a)*(1+c)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*∏ s ∈ S,s →
      S.card + (1+c).factorization 2 ≤ a+1 →
      ∀ R ∈ S, ∀ d m : ℕ, 1 ≤ d → Odd m → R=2^(d+1)*m+1 →
      R%3=1 → 2*R-1 ∉ S → ¬ R ∣ 1+c → ¬ R ∣ 2^a+1 →
      (∃ s ∈ S, ∃ t : ℕ, s+1=2*R*t ∧ 3 ≤ t ∧ t%3 ≠ 2) →
      (1+m).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 c oc powerful single n9 c25
  obtain ⟨v1,hv1⟩ := h1 c oc powerful single n9 c25
  obtain ⟨v2,hv2⟩ := h2 c oc powerful single n9 c25
  refine ⟨max (c+2) (1+max v1 v2), ?_⟩
  intro a S
  dsimp only
  intro a5 s4 sub primes eq budget p pm hp12 _ _ _ _ ⟨r,rm,_,_,hr⟩
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow oc single a5
  dsimp only at hu
  rw [hu] at eq sub
  have p3 := (Finset.mem_Icc.mp (sub pm)).1
  obtain ⟨d,d1,chain,stop⟩ := maximal_chain pm p3 sub rm hr
  let R := 2^d*(p-1)+1
  let m := (p-1)/2
  have hR : R ∈ S := chain d le_rfl
  obtain ⟨shape,pR,Rmod,om,val,finalLink⟩ := endpoint (R:=R) hp12 d1 rfl stop
  have term : 2*R-1 ∉ S := fun hs => finalLink _ hs (by omega)
  have Rp := (primes R hR).1
  have fixedBound : R ∣ 1+c → (1+p).factorization 2 ≤ max (c+2) (1+max v1 v2) := by
    intro fixed
    have bound := Nat.le_of_dvd (by omega : 0<1+c) fixed
    have small := Nat.factorization_lt 2 (by omega : 1+p ≠ 0)
    exact le_trans (by omega) (le_max_left _ _)
  by_cases fixed : R ∣ 1+c
  · exact fixedBound fixed
  have first := hv1 a S a5 s4 sub primes eq budget R hR d m d1 om shape Rmod term fixed
  have second := hv2 a S a5 s4 sub primes eq budget R hR d m d1 om shape Rmod term fixed
  by_cases bin : R ∣ 2^a+1
  · have lim := first bin (binary_terminal hp12 (R:=R) rfl Rp bin)
    change (1+m).factorization 2 ≤ v1 at lim
    change (1+p).factorization 2 = 1+(1+m).factorization 2 at val
    omega
  · obtain hf | hb | ⟨s,sm,div⟩ := supplier (a:=a) (c:=c) hR Rp rfl eq
    · exact (fixed hf).elim
    · exact (bin hb).elim
    · have hs3 := (Finset.mem_Icc.mp (sub sm)).1
      have co := composite_terminal Rmod (by omega) (primes s sm).1 (by omega) div
        (Rp.odd_of_ne_two (by omega)) (finalLink s sm)
      have lim := second bin ⟨s,sm,co⟩
      change (1+m).factorization 2 ≤ v2 at lim
      change (1+p).factorization 2 = 1+(1+m).factorization 2 at val
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1
