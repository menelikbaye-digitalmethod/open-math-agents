import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


/-!
A dyadic obstruction for the thin 7933 branch. Write t for the 2-adic
valuation of the exponent of 65537 in the putative unitary perfect number.
The odd part of 65537^(2^t)+1 divides n, and its first nonconstant binary
digit is exactly t+15. Every prime factor is 1 modulo 2^(t+1).
Removing all factors congruent to 1 modulo 2^(t+16) preserves the
distinguished binary digit. Either a second repeated prime lies in this
narrow window, or the remaining product is a squarefree divisor composed
entirely of simple primes and carries the same nonzero binary digit.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1


theorem base_shape (k : ℕ) :
    ∃ c : ℕ, Odd c ∧ 65537 ^ (2 ^ k) = 1 + 2 ^ (16+k) * c := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨c*(1+2^(15+k)*c), hc.mul ?_, ?_⟩
    · refine ⟨2^(14+k)*c, ?_⟩
      rw [show 15+k = 14+k+1 by omega, pow_succ]
      ring
    · rw [pow_succ, pow_mul, he, show 16+(k+1) = (16+k)+1 by omega, pow_succ,
          show 16+k = 15+k+1 by omega, pow_succ]
      ring

theorem kernel_order {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 65537^(2^k)+1) : 2^(k+1) ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hneg : (65537 : ZMod p) ^ (2^k) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : ((2:ℕ) : ZMod p) = 0 := by
      norm_num
      linear_combination -h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have ho : orderOf (65537 : ZMod p) = 2^(k+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=k) (hneg ▸ hne) (by rw [pow_succ,pow_mul,hneg]; norm_num)
  have hnon : (65537 : ZMod p) ≠ 0 := by
    intro h; rw [h,zero_pow (by positivity)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hnon


theorem strip_trivial_residues {M L : ℕ} (hM : M ≠ 0) :
    ∃ D : ℕ, D ∣ M ∧ D ≡ M [MOD L] ∧
      ∀ p : ℕ, p.Prime → p ∣ D → ¬ (1 ≡ p [MOD L]) := by
  induction M using Nat.recOnMul with
  | zero => contradiction
  | one => exact ⟨1, dvd_refl _, Nat.ModEq.rfl, fun p hp hd => False.elim (hp.not_dvd_one hd)⟩
  | prime p hp =>
    by_cases h : 1 ≡ p [MOD L]
    · exact ⟨1,one_dvd _,h,fun q hq hd => False.elim (hq.not_dvd_one hd)⟩
    · exact ⟨p,dvd_refl _,Nat.ModEq.rfl,fun q hq hd => ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd) ▸ h⟩
  | mul a b ha hb =>
    obtain ⟨x,hx,hxl,hxp⟩ := ha (fun h => hM (by simp [h]))
    obtain ⟨y,hy,hyl,hyp⟩ := hb (fun h => hM (by simp [h]))
    exact ⟨x*y,mul_dvd_mul hx hy,hxl.mul hyl,fun p hp hd =>
      (hp.dvd_mul.mp hd).elim (hxp p hp) (hyp p hp)⟩

theorem dyadic_alternatives {n k : ℕ} {S : Finset ℕ}
    (component : 65537^(2^k)+1 ∣ 2*n)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    (∃ p ∈ S, p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) ∨
    ((∀ p ∈ S, p ∣ 65537^(2^k)+1 → 2^(k+16) ∣ p-1) ∧
     ∃ D : ℕ, D ∣ n ∧ D ∣ 65537^(2^k)+1 ∧ Squarefree D ∧
      D % 2^(k+16) = 1+2^(k+15) ∧
      ∀ p : ℕ, p.Prime → p ∣ D → p ∉ S ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) := by
  obtain ⟨c,hc,he⟩ := base_shape k
  let a := 2^(k+15)
  let M := 1+a*c
  have ha : 1 < a := by dsimp [a]; exact Nat.one_lt_pow (by omega) (by decide)
  have hA : 2^(k+16) = 2*a := by dsimp [a]; rw [show k+16=k+15+1 by omega,pow_succ]; omega
  have hM : M ≠ 0 := by dsimp [M]; omega
  have hB : 65537^(2^k)+1 = 2*M := by
    rw [he,add_comm 16 k,hA]; dsimp [M]; ring
  have hMn : M ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (hB ▸ component)
  have oddM : Odd M := by
    refine ⟨2^(k+14)*c, ?_⟩; dsimp [M,a]
    rw [show k+15=k+14+1 by omega,pow_succ]; ring
  have prop (p : ℕ) (hp : p.Prime) (hd : p ∣ M) :
      p ≠ 2 ∧ p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 := by
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨u,hu⟩ := oddM; omega
    have hdiv : p ∣ 65537^(2^k)+1 := hB ▸ hd.trans (dvd_mul_left M 2)
    have hdiff : p ≠ 65537 := by
      rintro rfl
      have hpw : 65537 ∣ 65537^(2^k) := dvd_pow_self _ (by positivity)
      have hh := (Nat.dvd_add_right hpw).mp hdiv
      exact (by decide : ¬ 65537 ∣ 1) hh
    exact ⟨hp2,hdiff,hdiv,kernel_order hp hp2 hdiv⟩
  by_cases hit : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ ¬2^(k+16) ∣ p-1 ∧ p ∈ S
  · obtain ⟨p,hp,hm,hi,hs⟩ := hit
    obtain ⟨_,hpne,hpdiv,hplo⟩ := prop p hp hm
    exact Or.inl ⟨p,hs,hpne,hpdiv,hplo,hi⟩
  right
  constructor
  · intro p hp hd
    by_contra hi
    obtain ⟨hprime,hodd,_⟩ := (hS p).mp hp
    have hpm : p ∣ M := (hprime.dvd_mul.mp (hB ▸ hd)).resolve_left
      (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h))
    exact hit ⟨p,hprime,hpm,hi,hp⟩
  obtain ⟨D,hD,hDM,hpr⟩ := strip_trivial_residues (L:=2^(k+16)) hM
  have factors (p : ℕ) (hp : p.Prime) (hd : p ∣ D) :
      p ∉ S ∧ 2^(k+1) ∣ p-1 ∧ ¬2^(k+16) ∣ p-1 := by
    have nd : ¬2^(k+16) ∣ p-1 := fun h => hpr p hp hd ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h)
    exact ⟨fun h => hit ⟨p,hp,hd.trans hD,nd,h⟩,(prop p hp (hd.trans hD)).2.2.2,nd⟩
  have sq : Squarefree D := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have dp : p ∣ D := (dvd_mul_right p p).trans hd
    have np := (factors p hp dp).1
    exact np ((hS p).mpr ⟨hp,(prop p hp (dp.trans hD)).1,by simpa [pow_two] using hd.trans (hD.trans hMn)⟩)
  obtain ⟨u,hu⟩ := hc
  have classM : M = (1+a) + u*(2*a) := by dsimp [M]; rw [hu]; ring
  refine ⟨D,hD.trans hMn,hB ▸ hD.trans (dvd_mul_left M 2),sq,?_,factors⟩
  change D % 2^(k+16) = 1+a
  change D % 2^(k+16) = M % 2^(k+16) at hDM
  rw [hDM,hA,classM,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : 1+a<2*a)]

theorem fermat_component {n : ℕ} (hpos : n ≠ 0) (hprime : Nat.Prime 65537)
    (hpow : 65537^2 ∣ n)
    (prod : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    65537^(2^(padicValNat 2 (n.factorization 65537)))+1 ∣ 2*n := by
  let e := n.factorization 65537
  let k := padicValNat 2 e
  have hbase : 65537 ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans hpow
  have he : e ≠ 0 := (hprime.factorization_pos_of_dvd hpos hbase).ne'
  let u := e / 2^(e.factorization 2)
  have hu : 2^k*u=e := by
    change 2^(padicValNat 2 e)*u = e
    rw [← Nat.factorization_def e Nat.prime_two]
    exact Nat.ordProj_mul_ordCompl_eq_self e 2
  have hodd : Odd u := by
    have hu2 : ¬2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two he
    rcases Nat.even_or_odd u with hl | hr
    · exact False.elim (hu2 hl.two_dvd)
    · exact hr
  have hdiv := hodd.nat_add_dvd_pow_add_pow (65537^(2^k)) 1
  rw [one_pow,←pow_mul,hu] at hdiv
  rw [←prod]
  have hm : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime,hbase,hpos⟩
  have hp := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hm
  rw [show 1+65537^n.factorization 65537 = 65537^e+1 from Nat.add_comm _ _] at hp
  exact hdiv.trans hp

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    (∃ p ∈ S, p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    ((∀ p ∈ S, p ∣ 65537^(2^k)+1 → 2^(k+16) ∣ p-1) ∧
     ∃ D : ℕ, D ∣ n ∧ D ∣ 65537^(2^k)+1 ∧ Squarefree D ∧
      D % 2^(k+16) = 1+2^(k+15) ∧
      ∀ p : ℕ, p.Prime → p ∣ D → p ∉ S ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A₁,first⟩ ⟨A₂,second⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hgap hprod h4 h3 h5 h7 h19 hmix h16 h64 h31 hsmall h223 h607 h3967 h80 hthin hbig h8191 h7933 h7933sq ha hskip hs65 he16 he64 he128
  have component := fermat_component hn.2.ne' OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.Erdos1052H2H2R2.prime_65537
    ((hS 65537).mp hs65).2.2 (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rcases dyadic_alternatives component hS with hit | simple
  · exact (first n hn hsq S hS hgap hprod h4 h3 h5 h7 h19 hmix h16 h64 h31 hsmall h223 h607 h3967 h80 hthin hbig h8191 h7933 h7933sq ha hskip hs65 he16 he64 he128 hit).trans (le_max_left _ _)
  · exact (second n hn hsq S hS hgap hprod h4 h3 h5 h7 h19 hmix h16 h64 h31 hsmall h223 h607 h3967 h80 hthin hbig h8191 h7933 h7933sq ha hskip hs65 he16 he64 he128 simple).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
