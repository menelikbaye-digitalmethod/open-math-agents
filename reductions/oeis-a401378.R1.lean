import OMAStatements.S_oeis_a401378
import Mathlib

/-!
# Prime-length repunits for the consecutive-prime divisor-sum conjecture

Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
Antti Karttunen's conjecture asks for two primes of σ(n) outside the support
of each square n in A401378. Source: https://oeis.org/A401378.
@Alienchisel formalized the statement. The finite exponent search in desk
note #164725 is due to @rgoldman73-dev. The sibling proof by @sprajs covers
squares (pq)^2 of two consecutive primes, https://github.com/lefttosolve2/open-math-agents/pull/56932.

Write Φ_l(p) = 1 + p + ... + p^(l-1). For each p in the support S, choose an
odd prime l dividing 1+v_p(n). Then Φ_l(p) divides σ(n). Conversely every
choice of such prime lengths is realized by the square with exponents l-1.
The prime-length case of the Bang–Zsigmondy primitive divisor theorem is
proved here from Fermat's theorem and a congruence modulo l². A prime divisor
q different from l satisfies l | q-1, and at least one such divisor exists.

For B=max S and a proposed single outside prime t, this bounds each length
by max(B,t)-1. The first remaining problem is therefore finite for each
fixed S, including all t ≤ B^B. If t>B^B, a small length has only factors in
S, while a length l>B forces Φ_l(p) to be a pure t-power with l | t-1.
The theorem exact_reduction proves equivalence in both directions.

For supports {2,3} and {2,3,5}, a Jacobi symbol gives two distinct outside
primes for every choice of positive even exponents. For blocks containing
3 and 5 and supported on the divisors of 210, the Lean proof excludes all
t ≤ 3125 and forces t² | 3^(t-1)-1 or t² | 5^(t-1)-1 above that bound.
The certificate treats every exponent. Equal prime-length repunits at bases
3 and 5 would force 5^m = -1 mod 27 and thus 9 | m.

The corresponding small-base blocks also follow in full on paper from
T. Yamada, Publ. Math. Debrecen 93 (2018), Lemma 2.5, using Bugeaud and
Mignotte's small-base Nagell–Ljunggren classification. The formal proofs
here use elementary congruences, a Jacobi symbol and a finite certificate.
Yamada's statement concerns bases among 2,3,5. The two general obstructions
for arbitrary consecutive blocks remain open.
https://doi.org/10.5486/PMD.2018.7992
-/


namespace OMA.R_oeis_a401378_R1

open Finset

/-- For each fixed block S, the outsider t and all prime lengths in this
obstruction range over finite intervals depending only on the block. -/
def H1 : Prop := ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r : ℕ, r.Prime → p<r → r<q → r∈S) →
    ¬(2∈S ∧ 3∈S ∧ ∀ p∈S, p∣30) →
    let B := S.sup id
    ∀ t : ℕ, t.Prime → t∉S → t ≤ B^B →
      ((3∈S ∧ 5∈S ∧ ∀ r∈S, r∣210) →
        3125<t ∧ (t^2∣3^(t-1)-1 ∨ t^2∣5^(t-1)-1)) →
      ∃ p ∈ S, ∀ l : ℕ, l.Prime → Odd l → l < max B t →
        ∃ q : ℕ, q.Prime ∧ q∣(∑ i∈range l,p^i) ∧ q∉S ∧ q≠t

/-- Beyond the finite bound, a compatible local factor is either a small
block-smooth repunit or a pure power of the same outside prime at a large
prime length dividing t-1. One block prime must preclude both alternatives. -/
def H2 : Prop := ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r : ℕ, r.Prime → p<r → r<q → r∈S) →
    ¬(2∈S ∧ 3∈S ∧ ∀ p∈S, p∣30) →
    let B := S.sup id
    ∀ t : ℕ, t.Prime → t∉S → B^B < t →
      ((3∈S ∧ 5∈S ∧ ∀ r∈S, r∣210) → (t^2∣3^(t-1)-1 ∨ t^2∣5^(t-1)-1)) →
      ∃ p ∈ S,
        (∀ l : ℕ, l.Prime → Odd l → l ≤ B →
          ∃ q : ℕ, q.Prime ∧ q∣(∑ i∈range l,p^i) ∧ q∉S) ∧
        (∀ l : ℕ, l.Prime → Odd l → B < l → l∣t-1 →
          ∀ a : ℕ, 0<a → (∑ i∈range l,p^i) ≠ t^a)

end OMA.R_oeis_a401378_R1


namespace Karttunen
open Finset

private theorem odd_geom_step (p a : ℕ) :
    (∑ i∈range (2*(a+1)+1),p^i) = p^2*(∑ i∈range (2*a+1),p^i)+p+1 := by
  rw [show 2*(a+1)+1 = (2*a+1)+1+1 by omega,geom_sum_succ,geom_sum_succ]
  ring

private theorem two_residues (a : ℕ) :
    let u := ∑ i∈range (2*(a+1)+1),2^i
    u%60=7 ∨ u%60=31 := by
  induction a with
  | zero => decide
  | succ a ih =>
    dsimp only at ih ⊢
    rw [odd_geom_step]
    omega

private theorem three_residues (b : ℕ) :
    let v := ∑ i∈range (2*b+1),3^i
    v%30=1 ∨ v%30=13 := by
  induction b with
  | zero => decide
  | succ b ih =>
    dsimp only at ih ⊢
    rw [odd_geom_step]
    omega

/-- For any positive half-exponents, the divisor sums of the two even powers
have distinct external prime divisors, both outside {2,3,5}. -/
theorem two_three_witness (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧
      r∣(∑i∈range (2*a+1),2^i) ∧ s∣(∑i∈range (2*b+1),3^i) ∧
      ¬r∣30 ∧ ¬s∣30 := by
  let u : ℕ := ∑ i∈range (2*a+1),2^i
  let v : ℕ := ∑ i∈range (2*b+1),3^i
  have ur : u%60=7 ∨ u%60=31 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact two_residues a
  have vr : v%30=1 ∨ v%30=13 := three_residues b
  have oddU : Odd u := Nat.odd_iff.mpr (by omega)
  have neg : jacobiSym 3 u = -1 := by
    rw [jacobiSym.mod_right (3:ℤ) oddU]
    change jacobiSym 3 (u%12) = -1
    rw [show u%12=7 by omega]
    norm_num
  obtain ⟨r,pr,ru,bad⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one neg
  have vlarge : 1<v := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    dsimp only [v]
    rw [odd_geom_step]
    omega
  obtain ⟨s,ps,sv⟩ := Nat.exists_prime_and_dvd vlarge.ne'
  have avoid (x p : ℕ) (pp : p.Prime) (dvd : p∣x) (range : x%30=1 ∨ x%30=7 ∨ x%30=13) :
      ¬p∣30 := by
    intro d
    have only : ∀ j : Fin 31,j.val.Prime → j.val∣30 → j.val=2 ∨ j.val=3 ∨ j.val=5 := by decide +kernel
    obtain h|h|h := only ⟨p,by have := Nat.le_of_dvd (by decide : 0<30) d; omega⟩ pp d <;>
      change p=_ at h <;> subst p <;> omega
  refine ⟨r,s,pr,ps,?_,ru,sv,avoid u r pr ru (by omega),avoid v s ps sv (by omega)⟩
  rintro rfl
  have zn : (v : ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr sv
  have geom : v*2+1=3^(2*b+1) := by simpa [v] using geom_sum_mul_add (2:ℕ) (2*b+1)
  have equation := congrArg (fun t : ℕ => (t : ZMod r)) geom
  push_cast at equation
  rw [zn] at equation
  simp only [zero_mul,zero_add] at equation
  have square : IsSquare (3:ZMod r) := by
    refine ⟨(3:ZMod r)^(b+1),?_⟩
    rw [←pow_add,show b+1+(b+1)=2*b+1+1 by omega,pow_succ,←equation,one_mul]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one bad (by simpa using square)


end Karttunen

namespace Karttunen
open Finset OMA.S_oeis_a401378

theorem external_primes {n : ℕ} (hn : n ≠ 0) :
    (CoprimePartOfDivisorSum n).primeFactors =
      (n.divisors.sum id).primeFactors.filter (fun r => ¬r ∣ n) := by
  classical
  let s := n.divisors.sum id
  have hs : 0 < s := by simpa [s, ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_pos 1 n hn
  let D := s.divisors.filter (·.Coprime n)
  have one : 1 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne'⟩,Nat.coprime_one_left _⟩
  let u := D.sup id
  have hu : u ∈ D := by simpa [u] using (sup_mem_of_nonempty (f := id) ⟨1,one⟩)
  obtain ⟨hd, hc⟩ := mem_filter.mp hu
  have hu0 : 0 < u := Nat.pos_of_mem_divisors hd
  have huS := (Nat.mem_divisors.mp hd).1
  change u.primeFactors = s.primeFactors.filter _
  ext r
  simp only [Nat.mem_primeFactors,mem_filter]
  constructor
  · rintro ⟨p,dr,_⟩
    exact ⟨⟨p,dr.trans huS,hs.ne'⟩, p.coprime_iff_not_dvd.mp (hc.coprime_dvd_left dr)⟩
  · rintro ⟨⟨pr,dr,_⟩,outside⟩
    have hcop := pr.coprime_iff_not_dvd.mpr outside
    have hL : r.lcm u ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd dr huS,hs.ne'⟩,
      Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩)⟩
    have lower : r.lcm u ≤ u := Finset.le_sup (f:=id) hL
    have eqn : r.lcm u = u := le_antisymm lower (Nat.le_of_dvd (Nat.lcm_pos pr.pos hu0) (Nat.dvd_lcm_right _ _))
    exact ⟨pr,eqn ▸ Nat.dvd_lcm_left r u,hu0.ne'⟩

theorem sigma_geometric_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ i∈range (n.factorization p+1), p^i) ∣ n.divisors.sum id := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have f : n.divisors.sum id = ∏ p∈n.primeFactors,∑ i∈range (n.factorization p+1),p^i := by
    simpa [ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn)
  rw [f]
  exact Finset.dvd_prod_of_mem _ hp

end Karttunen

namespace Karttunen
open Finset

theorem geom_dvd_geom {l e : ℕ} (p : ℕ) (hl : l ∣ e) :
    (∑ i∈range l,p^i) ∣ (∑ i∈range e,p^i) := by
  obtain ⟨c,rfl⟩ := hl
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

theorem prime_length_dvd {p l q : ℕ} (hl : l.Prime) (hq : q.Prime)
    (dq : q ∣ ∑ i∈range l,p^i) (ql : q≠l) : l∣q-1 := by
  let v := ∑ i∈range l,p^i
  have root {q : ℕ} (dq : q∣v) : (p:ZMod q)^l = 1 := by
    have vz : (∑ i∈range l,(p:ZMod q)^i)=0 := by
      simpa [v, Nat.cast_sum] using (ZMod.natCast_eq_zero_iff v q).mpr dq
    have h := geom_sum_mul (p:ZMod q) l
    rw [vz,zero_mul] at h
    exact sub_eq_zero.mp h.symm
  let _ : Fact q.Prime := ⟨hq⟩
  have hl0 : l≠0 := hl.ne_zero
  have nz : (p:ZMod q)≠0 := by
    intro z
    have := root dq
    simp [z,zero_pow hl0] at this
  have o := orderOf_dvd_of_pow_eq_one (root dq)
  rcases (Nat.dvd_prime hl).mp o with one|full
  · have p1 : (p:ZMod q)=1 := orderOf_eq_one_iff.mp one
    have z := (ZMod.natCast_eq_zero_iff v q).mpr dq
    simp [v, Nat.cast_sum, p1] at z
    exact (ql ((Nat.prime_dvd_prime_iff_eq hq hl).mp ((ZMod.natCast_eq_zero_iff l q).mp z))).elim
  · exact full ▸ ZMod.orderOf_dvd_card_sub_one nz

/-- Each odd prime length has a primitive divisor of its geometric sum, hence
the length divides one less than an actual prime divisor of the sum. -/
theorem primitive_prime {p l : ℕ} (hp : 1<p) (hl : l.Prime) (ho : Odd l) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i∈range l,p^i) ∧ l ∣ q-1 := by
  let v := ∑ i∈range l,p^i
  have lv : l < v := by
    have g := Finset.sum_lt_sum (s:=range l) (f:=fun _ => (1:ℕ)) (g:=fun i => p^i)
      (fun i _ => Nat.one_le_pow i p (by omega)) ⟨1,mem_range.mpr hl.one_lt,by simpa using hp⟩
    simpa [v] using g
  have root {q : ℕ} (dq : q∣v) : (p:ZMod q)^l = 1 := by
    have vz : (∑ i∈range l,(p:ZMod q)^i)=0 := by
      simpa [v, Nat.cast_sum] using (ZMod.natCast_eq_zero_iff v q).mpr dq
    have h := geom_sum_mul (p:ZMod q) l
    rw [vz,zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have notsq : ¬l^2∣v := by
    intro sq
    have ld := (dvd_pow_self l (by decide : 2≠0)).trans sq
    let _ : Fact l.Prime := ⟨hl⟩
    have one : (p:ZMod l)=1 := (ZMod.pow_card _).symm.trans (root ld)
    have dv : (l:ℤ) ∣ (p:ℤ)-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact sub_eq_zero.mpr one
    obtain ⟨b, hb⟩ := dv
    have coord : (1:ℤ)+l*b=p := by linarith
    have con := odd_sq_dvd_geom_sum₂_sub (1:ℤ) b ho
    rw [coord] at con
    have con' : (l:ℤ)^2 ∣ (v:ℤ)-l := by simpa [v] using con
    have sq' : (l:ℤ)^2 ∣ (v:ℤ) := by exact_mod_cast sq
    have bad : (l:ℤ)^2 ∣ l := (dvd_iff_dvd_of_dvd_sub con').mp sq'
    have bad' : l^2 ∣ l := by exact_mod_cast bad
    have := Nat.le_of_dvd hl.pos bad'
    nlinarith [hl.one_lt]
  obtain ⟨q,hq,dq,ql⟩ : ∃ q, Nat.Prime q ∧ q∣v ∧ q≠l := by
    by_contra! h
    have id := Nat.eq_prime_pow_of_unique_prime_dvd (n:=v) (p:=l) (by omega) (fun {q} pq d => h q pq d)
    have e : 2 ≤ v.primeFactorsList.length := by
      by_contra! small
      have e01 : v.primeFactorsList.length = 0 ∨ v.primeFactorsList.length = 1 := by omega
      have hl2 := hl.two_le
      rcases e01 with z|z <;> simp [z] at id <;> omega
    exact notsq (id ▸ pow_dvd_pow _ e)
  exact ⟨q,hq,dq,prime_length_dvd hl hq dq ql⟩

end Karttunen
namespace Karttunen
open Finset

/-- A finite congruence certificate for all exponents on the block 3,5 when
the suspected only outside prime is at most 5^5. -/
theorem three_five_powers {t : ℕ} (pt : t.Prime) (small : t≤3125) :
    ∃ p ∈ ({3,5} : Finset ℕ), ∀ l : ℕ, l.Prime → Odd l → l∣t-1 →
      ∀ a : ℕ, 0<a → (∑ i∈range l,p^i) ≠ t^a := by
  let passes (t p : ℕ) : Bool :=
    (p^(t-1)-1)%(t*t) != 0 && (p^3-1)/(p-1) != t &&
      (p^5-1)/(p-1) != t && (p^7-1)/(p-1) != t
  have cert : (List.range 3126).all (fun t => t<2 || passes t 3 || passes t 5) = true := by
    decide +kernel
  have valid := List.all_eq_true.mp cert t (List.mem_range.mpr (by omega))
  have lower := pt.two_le
  simp only [show ¬t<2 by omega,decide_false,Bool.false_or,Bool.or_eq_true] at valid
  have good (p : ℕ) (hp : 3≤p) (h : passes t p = true) (l : ℕ) (pl : l.Prime) (ol : Odd l)
      (ld : l∣t-1) (a : ℕ) (ap : 0<a) : (∑ i∈range l,p^i) ≠ t^a := by
    intro eqn
    simp [passes, Bool.and_eq_true] at h
    by_cases ae : a=1
    · rw [ae,pow_one] at eqn
      by_cases little : l<9
      · have o := Nat.odd_iff.mp ol
        have z : l=3 ∨ l=5 ∨ l=7 := by have := pl.two_le; omega
        rw [Nat.geomSum_eq (by omega) l] at eqn
        rcases z with rfl|rfl|rfl
        · exact h.1.1.2 eqn
        · exact h.1.2 eqn
        · exact h.2 eqn
      · have le : p^8 ≤ ∑ i∈range l,p^i := Finset.single_le_sum (f:=fun i=>p^i)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
        have h3 := Nat.pow_le_pow_left hp 8
        norm_num at h3
        omega
    · have sq : t*t ∣ (∑ i∈range l,p^i) := by
        rw [eqn,←pow_two]
        exact pow_dvd_pow _ (by omega)
      have dvd := dvd_mul_of_dvd_left sq (p-1)
      rw [geom_sum_mul_of_one_le (by omega : 1≤p)] at dvd
      have nt := (Nat.pow_sub_one_dvd_pow_sub_one p ld)
      exact h.1.1.1 (Nat.mod_eq_zero_of_dvd (dvd.trans nt))
  rcases valid with h|h
  · exact ⟨3,by decide,good 3 (by decide) h⟩
  · exact ⟨5,by decide,good 5 (by decide) h⟩
end Karttunen

namespace Karttunen
open Finset
/-- Every odd-length repunit at base 3 or 5 is coprime to 210. -/
theorem three_five_external {p r l : ℕ} (ps : p∈({3,5}:Finset ℕ))
    (pr : r.Prime) (rs : r∣210) (odd : Odd l) : ¬r ∣ (∑ i∈range l,p^i) := by
  obtain ⟨a,rfl⟩ := odd
  have three (a : ℕ) :
      let z := (∑ i∈range (2*a+1),(3:ℕ)^i)%210
      z=1 ∨ z=13 ∨ z=121 ∨ z=43 ∨ z=181 ∨ z=163 := by
    induction a with
    | zero => decide
    | succ a ih => dsimp only at *; rw [odd_geom_step]; omega
  have five (a : ℕ) :
      let z := (∑ i∈range (2*a+1),(5:ℕ)^i)%210
      z=1 ∨ z=31 ∨ z=151 := by
    induction a with
    | zero => decide
    | succ a ih => dsimp only at *; rw [odd_geom_step]; omega
  have cop : ((∑ i∈range (2*a+1),p^i)%210).Coprime 210 := by
    simp only [mem_insert,mem_singleton] at ps
    rcases ps with rfl|rfl
    · rcases three a with z|z|z|z|z|z <;> rw [z] <;> decide
    · rcases five a with z|z|z <;> rw [z] <;> decide
  intro d
  have div := Nat.dvd_gcd ((Nat.dvd_mod_iff rs).mpr d) rs
  rw [cop.gcd_eq_one] at div
  exact pr.not_dvd_one div
end Karttunen

namespace Karttunen
open Finset

/-- Equality of the two prime-length repunits would give 5^m=-1 modulo
27. The exponents producing this residue are 9 mod 18, impossible for a prime. -/
theorem repunits_three_five_distinct {l m : ℕ} (pl : l.Prime) (ol : Odd l) (pm : m.Prime) :
    (∑ i∈range l,(3:ℕ)^i) ≠ ∑ i∈range m,(5:ℕ)^i := by
  intro eqn
  have g3 := geom_sum_mul_add (2:ℕ) l
  have g5 := geom_sum_mul_add (4:ℕ) m
  change (∑ i∈range l,(3:ℕ)^i)*2+1=3^l at g3
  change (∑ i∈range m,(5:ℕ)^i)*4+1=5^m at g5
  rw [eqn] at g3
  have identity : 5^m+1=2*3^l := by omega
  have l3 : 3≤l := by have := pl.two_le; have := Nat.odd_iff.mp ol; omega
  have d : 27∣3^l := pow_dvd_pow 3 l3
  have zero : (5:ZMod 27)^m+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff (5^m+1) 27).mpr (identity ▸ dvd_mul_of_dvd_right d 2)
    simpa using h
  have per : (5:ZMod 27)^18=1 := by decide
  rw [show m=18*(m/18)+m%18 by omega,pow_add,pow_mul,per,one_pow,one_mul] at zero
  have rest : m%18=9 := by
    have check : ∀ r : Fin 18, (5:ZMod 27)^r.val+1=0 → r.val=9 := by decide +kernel
    exact check ⟨m%18,by omega⟩ zero
  have dm : 9∣m := by omega
  rcases (Nat.dvd_prime pm).mp dm with z|z
  · omega
  · rw [←z] at pm; norm_num at pm

theorem wieferich_of_repeated_power {p l t a : ℕ} (hp : 1<p) (a2 : 2≤a)
    (ld : l∣t-1) (eqn : (∑ i∈range l,p^i) = t^a) : t^2 ∣ p^(t-1)-1 := by
  have sq : t^2 ∣ (∑ i∈range l,p^i) := eqn ▸ pow_dvd_pow t a2
  have dvd := dvd_mul_of_dvd_left sq (p-1)
  rw [geom_sum_mul_of_one_le hp.le] at dvd
  exact dvd.trans (Nat.pow_sub_one_dvd_pow_sub_one p ld)

end Karttunen

namespace Karttunen
open Finset OMA.S_oeis_a401378

/-- Every family of prime-length local choices is realized simultaneously
by a square having exactly this support and exactly this divisor sum. -/
theorem realize_lengths (S : Finset ℕ) (pr : ∀ p∈S, Nat.Prime p)
    (l : ℕ → ℕ) (hl : ∀ p∈S, (l p).Prime ∧ Odd (l p)) :
    ∃ n : ℕ, n≠0 ∧ IsSquare n ∧ n.primeFactors=S ∧
      n.divisors.sum id = ∏ p∈S,∑ i∈range (l p),p^i := by
  classical
  let n := ∏ p∈S,p^(l p-1)
  have hn : n≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (pr p hp).ne_zero
  have support : n.primeFactors=S := by
    ext p
    constructor
    · intro h
      obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨q,hq,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (pr q hq)).mp (pp.dvd_of_dvd_pow div)
      exact eq ▸ hq
    · intro hs
      have pos := (hl p hs).1.one_lt
      exact Nat.mem_primeFactors.mpr ⟨pr p hs,(dvd_pow_self p (by omega : l p-1≠0)).trans
        (Finset.dvd_prod_of_mem _ hs),hn⟩
  have value {p} (hp : p∈S) : n.factorization p=l p-1 := by
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero (l q-1) (pr q hq).ne_zero)]
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp [(pr p hp).factorization_pow]
    · intro q hq qp
      simp [(pr q hq).factorization_pow,qp]
  refine ⟨n,hn,Finset.isSquare_prod _ (fun p hp => ?_),support,?_⟩
  · obtain ⟨a,ea⟩ := (hl p hp).2
    exact ⟨p^a,by rw [ea,show 2*a+1-1=a+a by omega,pow_add]⟩
  · have f : n.divisors.sum id = ∏ p∈n.primeFactors,∑ i∈range (n.factorization p+1),p^i := by
      simpa [ArithmeticFunction.sigma_apply] using
        (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn)
    rw [f,support]
    apply Finset.prod_congr rfl
    intro p hp
    rw [value hp,Nat.sub_add_cancel (hl p hp).1.one_lt.le]

/-- If each base admits a geometric sum supported only in S and t, its
witnesses give a genuine counterexample to the conjecture. -/
theorem local_obstruction_of_original
    (original : type_of% @OMA.S_oeis_a401378.main)
    (S : Finset ℕ) (size : 2≤S.card) (pr : ∀ p∈S, Nat.Prime p)
    (block : ∀ p∈S, ∀ q∈S,∀ r : ℕ, r.Prime → p<r → r<q → r∈S) (t : ℕ) :
    ∃ p∈S,∀ l : ℕ,l.Prime → Odd l →
      ∃ q : ℕ,q.Prime ∧ q ∣ (∑ i∈range l,p^i) ∧ q∉S ∧ q≠t := by
  classical
  by_contra! bad
  choose l prime odd allowed using bad
  let L : ℕ → ℕ := fun p => if h : p∈S then l p h else 3
  have hL (p : ℕ) (hp : p∈S) : (L p).Prime ∧ Odd (L p) := by
    simpa [L,hp] using And.intro (prime p hp) (odd p hp)
  obtain ⟨n,hn,sq,sup,formula⟩ := realize_lengths S pr L hL
  have conclusion := original n sq (sup ▸ size) (by simpa [HasConsecutivePrimeFactors,sup] using block)
  rw [external_primes hn,formula] at conclusion
  obtain ⟨r,hr,s,hs,ne⟩ := Finset.one_lt_card.mp conclusion
  have equals {r : ℕ} (hr : r∈(∏ p∈S,∑ i∈range (L p),p^i).primeFactors.filter (fun z => ¬ z∣n)) : r=t := by
    obtain ⟨mem,nd⟩ := mem_filter.mp hr
    obtain ⟨prime_r,div,_⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨p,ps,pr_local⟩ := (prime_r.prime.dvd_finsetProd_iff _).mp div
    have ns : r∉S := fun h => nd (Nat.dvd_of_mem_primeFactors (sup ▸ h))
    exact allowed p ps r prime_r (by simpa [L,ps] using pr_local) ns
  exact ne ((equals hr).trans (equals hs).symm)
end Karttunen
namespace OMA.R_oeis_a401378_R1
open Finset
open OMA.S_oeis_a401378 Karttunen

private theorem even_exponent {n p : ℕ} (hn : n≠0) (sq : IsSquare n) :
    ∃ a, n.factorization p=2*a := by
  obtain ⟨b,rfl⟩ := sq
  have hb : b≠0 := by rintro rfl; simp at hn
  refine ⟨b.factorization p,?_⟩
  rw [Nat.factorization_mul hb hb,Finsupp.add_apply,two_mul]

theorem initial_blocks {n : ℕ} (hn : n≠0) (sq : IsSquare n)
    (two : 2∈n.primeFactors) (three : 3∈n.primeFactors)
    (small : ∀ p∈n.primeFactors, p∣30) : 2≤(CoprimePartOfDivisorSum n).primeFactors.card := by
  obtain ⟨a,ea⟩ := even_exponent (p:=2) hn sq
  obtain ⟨b,eb⟩ := even_exponent (p:=3) hn sq
  have pos {p : ℕ} (hp : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨r,s,pr,ps,ne,dr,ds,tr,ts⟩ := two_three_witness a b
    (by have := pos two; omega) (by have := pos three; omega)
  rw [external_primes hn]
  have good {r p : ℕ} (hr : r.Prime) (hp : p∈n.primeFactors)
      (dd : r ∣ ∑ i∈range (n.factorization p+1),p^i) (nt : ¬r∣30) :
      r ∈ (n.divisors.sum id).primeFactors.filter (fun z => ¬z∣n) := by
    have spos : 0<n.divisors.sum id := by simpa [ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_pos 1 n hn
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,dd.trans (sigma_geometric_factor hp),spos.ne'⟩,
      fun d => nt (small r (Nat.mem_primeFactors.mpr ⟨hr,d,hn⟩))⟩
  exact Finset.one_lt_card.mpr ⟨r,good pr two (ea ▸ dr) tr,s,good ps three (eb ▸ ds) ts,ne⟩

/-- Every positive exponent of a square supplies an odd prime-length
geometric sum dividing the corresponding full prime-power divisor sum. -/
private theorem select_length {p n : ℕ} (hp : p∈n.primeFactors) (sq : IsSquare n) :
    ∃ l : ℕ, l.Prime ∧ Odd l ∧ (∑ i∈range l,p^i) ∣ n.divisors.sum id := by
  obtain ⟨pr,d,hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨a,e⟩ := even_exponent (p:=p) hn sq
  have ep := pr.factorization_pos_of_dvd hn d
  obtain ⟨l, pl, de⟩ := Nat.exists_prime_and_dvd (n:=2*a+1) (by omega)
  have odd : Odd l := pl.odd_of_ne_two (by rintro rfl; omega)
  exact ⟨l,pl,odd,(geom_dvd_geom p (e ▸ de)).trans (sigma_geometric_factor hp)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401378.main := by
  intro h1 h2
  classical
  intro n sq card consecutive
  have hn : n≠0 := by rintro rfl; simp at card
  let S := n.primeFactors
  let B := S.sup id
  have primeS (p : ℕ) (hp : p∈S) := Nat.prime_of_mem_primeFactors hp
  have bound (p : ℕ) (hp : p∈S) : p≤B := le_sup (f:=id) hp
  by_cases easy : 2∈S ∧ 3∈S ∧ ∀ p∈S, p∣30
  · exact initial_blocks hn sq easy.1 easy.2.1 easy.2.2
  by_contra! fail
  rw [external_primes hn] at fail
  let E := (n.divisors.sum id).primeFactors.filter (fun r => ¬r∣n)
  have smallE : E.card≤1 := by change E.card<2 at fail; omega
  obtain ⟨t,pt,notS,alone⟩ : ∃ t, Nat.Prime t ∧ t∉S ∧ ∀ r∈E,r=t := by
    by_cases he : E.Nonempty
    · obtain ⟨t,ht⟩ := he
      obtain ⟨mem, nd⟩ := mem_filter.mp ht
      exact ⟨t,Nat.prime_of_mem_primeFactors mem,fun e => nd (Nat.dvd_of_mem_primeFactors e),
        fun r hr => (Finset.card_le_one.mp smallE) r hr t ht⟩
    · obtain ⟨t,bt,pt⟩ := Nat.exists_infinite_primes (B+1)
      exact ⟨t,pt,fun e => (by have := bound t e; omega),fun r e => (he ⟨r,e⟩).elim⟩
  have spos : 0<n.divisors.sum id := by simpa [ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_pos 1 n hn
  have allowed {q : ℕ} (pq : q.Prime) (qd : q∣n.divisors.sum id) : q∈S ∨ q=t := by
    by_cases qS : q∈S
    · exact Or.inl qS
    · exact Or.inr (alone q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,qd,spos.ne'⟩,
        fun d => qS (Nat.mem_primeFactors.mpr ⟨pq,d,hn⟩)⟩))
  let active : Prop := 3∈S ∧ 5∈S ∧ ∀ r∈S,r∣210
  have pure35 (block35 : active) (p : ℕ) (ps : p∈({3,5}:Finset ℕ)) :
      ∃ l a : ℕ, l.Prime ∧ Odd l ∧ l∣t-1 ∧ 0<a ∧ (∑ i∈range l,p^i)=t^a := by
      have member : p∈S := by
        simp only [mem_insert,mem_singleton] at ps
        rcases ps with rfl|rfl
        · exact block35.1
        · exact block35.2.1
      obtain ⟨l,pl,ol,ld⟩ := select_length member sq
      let V := ∑ i∈range l,p^i
      have allq {r} (pr : Nat.Prime r) (rd : r∣V) : r=t := by
        refine (allowed pr (rd.trans ld)).resolve_left ?_
        exact fun rs => three_five_external ps pr (block35.2.2 r rs) ol rd
      obtain ⟨q,pq,qd,ord⟩ := primitive_prime (primeS p member).one_lt pl ol
      have v0 : 0<V := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr pl.pos,by simp⟩
      have vlarge := pq.one_lt.trans_le (Nat.le_of_dvd v0 qd)
      have eqn : V=t^V.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd v0.ne' (fun {_} pr rd => allq pr rd)
      have pos : 0<V.primeFactorsList.length := by
        by_contra! z
        simp [Nat.eq_zero_of_le_zero z] at eqn
        omega
      exact ⟨l,_,pl,ol,(allq pq qd) ▸ ord,pos,eqn⟩
  have wieferich (block35 : active) : t^2∣3^(t-1)-1 ∨ t^2∣5^(t-1)-1 := by
    obtain ⟨l,a,pl,ol,ld,ap,e⟩ := pure35 block35 3 (by decide)
    obtain ⟨m,b,pm,_,md,bp,f⟩ := pure35 block35 5 (by decide)
    by_cases a2 : 2≤a
    · exact Or.inl (wieferich_of_repeated_power (by decide) a2 ld e)
    by_cases b2 : 2≤b
    · exact Or.inr (wieferich_of_repeated_power (by decide) b2 md f)
    rw [show a=1 by omega,pow_one] at e
    rw [show b=1 by omega,pow_one] at f
    exact (repunits_three_five_distinct pl ol pm (e.trans f.symm)).elim
  have above (cover : active) : 3125<t := by
    by_contra! small
    obtain ⟨p,ps,check⟩ := three_five_powers pt small
    obtain ⟨l,a,pl,ol,ld,ap,eqn⟩ := pure35 cover p ps
    exact check l pl ol ld a ap eqn
  by_cases bt : t ≤ B^B
  · obtain ⟨p,ps,ob⟩ := h1 S card primeS consecutive easy t pt notS bt
      (fun cover => ⟨above cover,wieferich cover⟩)
    obtain ⟨l,pl,ol,ld⟩ := select_length ps sq
    obtain ⟨r,pr,rd,order⟩ := primitive_prime (primeS p ps).one_lt pl ol
    have rl := Nat.le_of_dvd (by have := pr.two_le; omega : 0<r-1) order
    have lr : l < r := by have hr := pr.two_le; omega
    have cap : l < max B t := by
      rcases allowed pr (rd.trans ld) with rs|rfl
      · exact (lr.trans_le (bound r rs)).trans_le (le_max_left B t)
      · exact lr.trans_le (le_max_right B r)
    obtain ⟨q,pq,qd,qs,qt⟩ := ob l pl ol cap
    exact qt ((allowed pq (qd.trans ld)).resolve_left qs)
  · obtain ⟨p,ps,obS,obL⟩ := h2 S card primeS consecutive easy t pt notS (lt_of_not_ge bt) wieferich
    obtain ⟨l,pl,ol,ld⟩ := select_length ps sq
    let V := ∑ i∈range l,p^i
    have phi : 1<V := by
      obtain ⟨r,pr,rd,divide⟩ := primitive_prime (primeS p ps).one_lt pl ol
      have v0 : 0<V := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr pl.pos,by simp⟩
      exact pr.one_lt.trans_le (Nat.le_of_dvd v0 rd)
    by_cases little : l≤B
    · obtain ⟨q,pq,qd,qs⟩ := obS l pl ol little
      have qt := (allowed pq (qd.trans ld)).resolve_left qs
      have lt : V<p^l := Nat.geomSum_lt (primeS p ps).two_le (fun k hk => mem_range.mp hk)
      have pp : p^l≤B^B := (Nat.pow_le_pow_left (bound p ps) l).trans
        (Nat.pow_le_pow_right (by have := (primeS p ps).two_le; have := bound p ps; omega) little)
      have := Nat.le_of_dvd (Nat.zero_lt_of_lt phi) qd
      omega
    · have allq {r : ℕ} (pr : r.Prime) (rd : r∣V) : r=t := by
        refine (allowed pr (rd.trans ld)).resolve_left ?_
        intro rs
        have rl := bound r rs
        have diff : r≠l := by omega
        have order := prime_length_dvd pl pr rd diff
        have := Nat.le_of_dvd (by have := pr.two_le; omega : 0<r-1) order
        omega
      obtain ⟨r,pr,rd,ord⟩ := primitive_prime (primeS p ps).one_lt pl ol
      have eqn : V = t^V.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd
        (by omega) (fun {_} pr rd => allq pr rd)
      have pos : 0<V.primeFactorsList.length := by
        by_contra! z
        simp [Nat.eq_zero_of_le_zero z] at eqn
        omega
      exact obL l pl ol (by omega) ((allq pr rd) ▸ ord) _ pos eqn

/-- The finite local obstructions are also necessary. Thus searching either
branch does not introduce spurious counterexamples. -/
theorem exact_reduction : (type_of% @OMA.S_oeis_a401378.main) ↔ H1 ∧ H2 := by
  constructor
  · intro original
    constructor
    · intro S hS pr block _
      dsimp only
      intro t _ _ _ _
      obtain ⟨p,ps,ob⟩ := local_obstruction_of_original original S hS pr block t
      exact ⟨p,ps,fun l pl ol _ => ob l pl ol⟩
    · intro S hS pr block _
      dsimp only
      intro t pt _ _ _
      obtain ⟨p,ps,ob⟩ := local_obstruction_of_original original S hS pr block t
      refine ⟨p,ps,?_,?_⟩
      · intro l pl ol _
        obtain ⟨q,pq,dq,ns,_⟩ := ob l pl ol
        exact ⟨q,pq,dq,ns⟩
      · intro l pl ol _ _ a _ eqn
        obtain ⟨q,pq,dq,_,neq⟩ := ob l pl ol
        have dt := pq.dvd_of_dvd_pow (eqn ▸ dq)
        exact neq ((Nat.prime_dvd_prime_iff_eq pq pt).mp dt)
  · exact fun h => main h.1 h.2

end OMA.R_oeis_a401378_R1
