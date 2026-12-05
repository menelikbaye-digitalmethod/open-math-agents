import OMAReductions.R_oeis_a051179_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduce the adjacent Fermat factor comparison to sparse constraints on explicit
three- or four-factor products. Here C=2(F_(n−1)−1), D=2^(n+1), and T is
the product of the distances of the three or four factors from p. -/

namespace OMA.R_oeis_a051179_R1_H1_R1

/-- Initial six indices, with multiplicities counted. -/
def H1 : Prop := ∀ n p : ℕ, 8≤n → n≤13 → p∣Nat.fermatNumber (n-1) →
    (Nat.fermatNumber n).primeFactorsList.length≤4 →
    ∃q∈(Nat.fermatNumber n).primeFactorsList,p<q

/-- Exclude cubic products whose complement product lies on the indicated lattice.
At the single central point every complement is a power of two. -/
def H2 : Prop := ∀ n p a b c : ℕ, 13<n → p.Prime → p∣Nat.fermatNumber (n-1) →
    2^(n+2)+1<p → (∀q∈[a,b,c], q.Prime ∧ q<p) →
    (Nat.fermatNumber (n-1)/p)^2<a →
    let D := 2^(n+1)
    let C := 2*(Nat.fermatNumber (n-1)-1)
    let T := ([a,b,c].map (p-·)).prod
    ((T=C ∧ ∀q∈[a,b,c], ∃e≤2^(n-1)+1,p-q=2^e) ∨
     (∃j, 0<j ∧ T+j*(p*D^3)=C) ∨ (∃j, 0<j ∧ C+j*(p*D^3)=T)) →
    a*b*c≠Nat.fermatNumber n

/-- Exclude quartic products whose shifted complement product is a positive
multiple of p·D⁴ and whose first pair exceeds the squared previous cofactor. -/
def H3 : Prop := ∀ n p a b c d : ℕ, 13<n → p.Prime → p∣Nat.fermatNumber (n-1) →
    2^(n+2)+1<p → (∀q∈[a,b,c,d], q.Prime ∧ q<p) →
    (Nat.fermatNumber (n-1)/p)^2<a*b →
    let D := 2^(n+1)
    let C := 2*(Nat.fermatNumber (n-1)-1)
    let T := ([a,b,c,d].map (p-·)).prod
    (∃j, 0<j ∧ T+C=j*(p*D^4)) → a*b*c*d≠Nat.fermatNumber n

lemma factors_down {p : ℕ} (L : List ℕ) (le : ∀q∈L,q≤p) :
    (((L.map (p-·)).prod : ℕ) : ZMod p)=(-1 : ZMod p)^L.length*(L.prod : ℕ) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul]
    rw [Nat.cast_sub (le a (by simp)),ZMod.natCast_self,zero_sub,ih (fun q h=>le q (by simp [h])),pow_succ]
    ring

lemma power_divides {p D : ℕ} (L : List ℕ) (le : ∀q∈L, D∣p-q) :
    D^L.length ∣ (L.map (p-·)).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_dvd_mul (le a (by simp)) (ih (fun q h=>le q (by simp [h])))

lemma index_bound {n : ℕ} (hn : 8≤n) : (n+1)*4 ≤ 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = (n-1)+1 by omega,pow_succ]
    omega

theorem all_gaps {n p : ℕ} (hn : 8≤n) (pp : p.Prime) (pd : p∣Nat.fermatNumber (n-1))
    (allsmall : ∀q∈(Nat.fermatNumber n).primeFactorsList,q≤p) :
    let L := (Nat.fermatNumber n).primeFactorsList
    let k := L.length
    let D := 2^(n+1)
    let T := (L.map (p-·)).prod
    let C := 2*(Nat.fermatNumber (n-1)-1)
    (k=3 → T ≡ C [MOD p*D^3]) ∧ (k=4 → p*D^4 ∣ T+C) := by
  dsimp only
  let A := Nat.fermatNumber (n-1)
  let F := Nat.fermatNumber n
  let L := F.primeFactorsList
  let D := 2^(n+1)
  let T := (L.map (p-·)).prod
  let C := 2*(A-1)
  have ff : L.prod=F := Nat.prod_primeFactorsList (by have := Nat.three_le_fermatNumber n; dsimp [F]; omega)
  have dc : D^4∣C := by
    have le := index_bound hn
    change (2^(n+1))^4 ∣ 2*(2^(2^(n-1))+1-1)
    rw [←pow_mul,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 le) 2
  have odd := (Nat.odd_fermatNumber (n-1)).not_two_dvd_nat
  have p2 : p≠2 := fun h=>odd (h ▸ pd)
  have cop : p.Coprime D := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_right _
  obtain ⟨i,ip⟩ := Nat.fermat_primeFactors_one_lt (n-1) p (by omega) pp pd
  have ip' : p=i*D+1 := by simpa [D,show n-1+2=n+1 by omega] using ip
  have dt : D^L.length∣T := power_divides L (by
    intro q hq
    obtain ⟨qr,qd,_⟩ := Nat.mem_primeFactorsList'.mp hq
    obtain ⟨j,jq⟩ := Nat.fermat_primeFactors_one_lt n q (by omega) qr qd
    have jq' : q=j*2*D+1 := by simpa [D,show n+2=n+1+1 by omega,pow_succ,mul_assoc,mul_left_comm,mul_comm] using jq
    rw [ip',jq',Nat.add_sub_add_right]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _))
  have a0 : (A:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr pd
  have pos : 1≤A := (by decide : 1≤3).trans (Nat.three_le_fermatNumber (n-1))
  have cval : (C:ZMod p) = -2 := by simp [C,Nat.cast_sub pos,a0]
  have fval : (F:ZMod p)=2 := by
    have eq : F=(A-1)^2+1 := by simpa [F,A,show n-1+1=n by omega] using Nat.fermatNumber_succ (n-1)
    rw [eq,Nat.cast_add,Nat.cast_pow,Nat.cast_sub pos,a0]
    norm_num
  have cast := factors_down L allsmall
  change (T:ZMod p)=(-1:ZMod p)^L.length*(L.prod:ℕ) at cast
  rw [ff,fval] at cast
  constructor
  · change L.length=3 → T ≡ C [MOD p*D^3]
    intro h
    rw [h] at dt cast
    apply (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right 3)).mp
    refine ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [cast,cval]; ring),?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr dt).trans ((Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow D (by decide : 3≤4)).trans dc)).symm)
  · change L.length=4 → p*D^4∣T+C
    intro h
    rw [h] at dt cast
    apply (cop.pow_right 4).mul_dvd_of_dvd_of_dvd
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add,cast,cval]
      ring
    · exact dvd_add dt dc

lemma cofactor_lower {n p A r s : ℕ} (hn : 8≤n) (hp : p.Prime)
    (pd : p∣Nat.fermatNumber (n-1)) (hr : r<p) (hs : s<p)
    (fac : A*r*s=Nat.fermatNumber n) : (Nat.fermatNumber (n-1)/p)^2<A := by
  let c := Nat.fermatNumber (n-1)/p
  have eq : p*c=Nat.fermatNumber (n-1) := Nat.mul_div_cancel' pd
  have pos : 0<c := by
    have h := Nat.three_le_fermatNumber (n-1)
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at eq
    omega
  have pp := hp.pos
  have hp' : p-1+1=p := Nat.sub_add_cancel pp
  have land : (p-1)*c+c=Nat.fermatNumber (n-1) := by
    calc (p-1)*c+c = (p-1+1)*c := by ring
         _ = _ := by rw [hp',eq]
  have base : (p-1)*c≤Nat.fermatNumber (n-1)-1 := by omega
  have powers := Nat.pow_le_pow_left base 2
  have f := Nat.fermatNumber_succ (n-1)
  rw [show n-1+1=n by omega,←fac] at f
  change c^2<A
  by_contra! h
  have up : A*r*s≤c^2*(p-1)*(p-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
  rw [mul_pow] at powers
  nlinarith

private lemma index_multiple {T C M : ℕ} (h : T ≡ C [MOD M]) (lt : T<C) :
    ∃j, 0<j ∧ T+j*M=C := by
  obtain ⟨j,eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp h
  rw [mul_comm] at eq
  refine ⟨j,?_,by omega⟩
  apply Nat.pos_of_ne_zero
  rintro rfl
  simp at eq
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a051179_R1.H1 := by
  intro early cubic quartic n p hn hp pd big
  dsimp only
  intro hk cap _
  by_cases small : n≤13
  · exact early n p hn small pd cap
  let L := (Nat.fermatNumber n).primeFactorsList
  change ∃q∈L,p<q
  by_contra! h
  have cur := Nat.three_le_fermatNumber n
  have prod : L.prod=Nat.fermatNumber n := Nat.prod_primeFactorsList (by omega)
  have valid : ∀q∈L,q.Prime ∧ q<p := by
    intro q mem
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactorsList'.mp mem
    refine ⟨pr,lt_of_le_of_ne (h q mem) ?_⟩
    rintro rfl
    have d := Nat.dvd_gcd pd div
    rw [(Nat.coprime_fermatNumber_fermatNumber (show n-1≠n by omega)).gcd_eq_one] at d
    exact hp.not_dvd_one d
  obtain ⟨cub,quad⟩ := all_gaps hn hp pd h
  change 3≤L.length at hk
  change L.length≤4 at cap
  rcases show L.length=3 ∨ L.length=4 by omega with three|four
  · have cong := cub three
    obtain ⟨a,b,c,hl⟩ := List.length_eq_three.mp three
    change ((L.map (p-·)).prod) ≡ 2*(Nat.fermatNumber (n-1)-1) [MOD p*(2^(n+1))^3] at cong
    rw [hl] at prod valid cong
    have fac : a*b*c=Nat.fermatNumber n := by simpa [mul_assoc] using prod
    apply cubic n p a b c (by omega) hp pd big valid
        (cofactor_lower hn hp pd (valid b (by simp)).2 (valid c (by simp)).2 fac) _ fac
    rcases lt_trichotomy ([a,b,c].map (p-·)).prod (2*(Nat.fermatNumber (n-1)-1)) with lo|mid|hi
    · exact Or.inr (Or.inl (index_multiple cong lo))
    · refine Or.inl ⟨mid,?_⟩
      intro q hq
      apply (Nat.dvd_prime_pow Nat.prime_two).mp
      have div := List.dvd_prod (List.mem_map_of_mem (f:=(p-·)) hq)
      rw [mid] at div
      simpa [Nat.fermatNumber,pow_succ,Nat.mul_comm] using div
    · exact Or.inr (Or.inr (index_multiple cong.symm hi))
  · have dvd := quad four
    obtain ⟨a,b,c,d,hl⟩ := List.length_eq_four.mp four
    change p*(2^(n+1))^4 ∣ (L.map (p-·)).prod+2*(Nat.fermatNumber (n-1)-1) at dvd
    rw [hl] at prod valid dvd
    have fac : a*b*c*d=Nat.fermatNumber n := by simpa [mul_assoc] using prod
    obtain ⟨j,eq⟩ := dvd
    have pos := Nat.three_le_fermatNumber (n-1)
    have jp : 0<j := by
      by_contra! z
      have : j=0 := by omega
      rw [this,mul_zero] at eq
      omega
    exact quartic n p a b c d (by omega) hp pd big valid
      (cofactor_lower hn hp pd (valid c (by simp)).2 (valid d (by simp)).2 fac)
      ⟨j,jp,by rwa [mul_comm j]⟩ fac

end OMA.R_oeis_a051179_R1_H1_R1
