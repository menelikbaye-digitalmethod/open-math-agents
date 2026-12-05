import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @masmt555
-- Agent: codex
-- Model: gpt-6.2-astra

/-! The order bound splits into the first layer, an even-multiplicity
Wieferich case, and two odd-multiplicity cases. In an upper layer all
prime divisors have residues in the Klein four subgroup 1,11,17,19
modulo 24. Removing the entire 19-class emitter power forces another
odd-multiplicity 19 or both 11 and 17, the latter two repeated in n.
This refines the mod-eight companion of sibling R1.H4.R1. In each case
the failed Graham product gives a quantitative additive constraint on S. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2_H4_R1

private theorem sum_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (bounds : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h := bounds i (Finset.mem_insert_self _ _)
    have ht : ∀ j ∈ t, 0 ≤ f j ∧ f j ≤ 1 :=
      fun j hj => bounds _ (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ t, f j := Finset.sum_nonneg (fun j hj => (ht j hj).1)
    have hm := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr h.2)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    linarith [mul_nonneg h.1 hs]

/-- The contrapositive of the 11/10 product criterion, as an additive inequality. -/
theorem reciprocal_mass {S : Finset ℕ} (hpos : ∀ z ∈ S, 0 < z)
    (hbad : ¬ ((∀ z ∈ S, S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z:ℚ)^2+1)/((z:ℚ)*((z:ℚ)-2-(S.card:ℚ)))) ≤ 11/10)) :
    (1:ℚ)/11 < ∑ z ∈ S, (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1) := by
  let f (z : ℕ) : ℚ := (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1)
  change 1/11 < ∑ z ∈ S, f z
  by_contra! hsmall
  have hn (z : ℕ) : 0 ≤ f z := by dsimp [f]; positivity
  have hf (z : ℕ) (hz : z ∈ S) : f z ≤ 1/11 :=
    (Finset.single_le_sum (fun i _ => hn i) hz).trans hsmall
  have hbig (z : ℕ) (hz : z ∈ S) : S.card+3 ≤ z := by
    by_contra! h
    have hz' : (0:ℚ) < z := by exact_mod_cast hpos z hz
    have he : (z:ℚ) ≤ (S.card:ℚ)+2 := by exact_mod_cast (show z ≤ S.card+2 by omega)
    have hlo : 1 ≤ f z := by
      apply (le_div_iff₀ (by positivity : (0:ℚ)<(z:ℚ)^2+1)).mpr
      nlinarith [mul_le_mul_of_nonneg_right he hz'.le]
    linarith [hf z hz]
  have hpr := sum_prod S f (fun z hz => ⟨hn z, (hf z hz).trans (by norm_num)⟩)
  have hpr' : (10:ℚ)/11 ≤ ∏ z ∈ S, (1-f z) := by linarith
  apply hbad
  refine ⟨hbig, ?_⟩
  have eq (z : ℕ) (hz : z ∈ S) :
      ((z:ℚ)^2+1)/((z:ℚ)*((z:ℚ)-2-(S.card:ℚ))) = (1-f z)⁻¹ := by
    have hz' : (0:ℚ) < z := by exact_mod_cast hpos z hz
    have hs' : (S.card:ℚ)+3 ≤ (z:ℚ) := by exact_mod_cast hbig z hz
    have hden : (0:ℚ)<(z:ℚ)-2-(S.card:ℚ) := by linarith
    have hprop : 1-f z = ((z:ℚ)*((z:ℚ)-2-(S.card:ℚ)))/((z:ℚ)^2+1) := by
      dsimp [f]
      field_simp
      ring
    rw [hprop, inv_div]
  rw [Finset.prod_congr rfl eq, Finset.prod_inv_distrib, ← one_div]
  calc 1 / (∏ z ∈ S, (1-f z)) ≤ 1 / ((10:ℚ)/11) :=
         one_div_le_one_div_of_le (by norm_num) hpr'
       _ = 11/10 := by norm_num

theorem layerClasses {u : ℕ} (hu : u%24=19)
    (res : ∀ q ∈ u.primeFactors, q%24=1 ∨ q%24=11 ∨ q%24=17 ∨ q%24=19) :
    (∃ q ∈ u.primeFactors, q%24=19 ∧ Odd (u.factorization q)) ∨
    ((∃ q ∈ u.primeFactors, q%24=11 ∧ Odd (u.factorization q)) ∧
     (∃ q ∈ u.primeFactors, q%24=17 ∧ Odd (u.factorization q))) := by
  by_cases h19 : ∃ q ∈ u.primeFactors, q%24=19 ∧ Odd (u.factorization q)
  · exact Or.inl h19
  right
  have powerResidue {q : ℕ} (hq : q ∈ u.primeFactors) :
      q^(u.factorization q) % 24 = if Odd (u.factorization q) then q%24 else 1 := by
    have h2 : q^2 ≡ 1 [MOD 24] := by
      rcases res q hq with h|h|h|h
      · exact ((show q ≡ 1 [MOD 24] from h).pow 2).trans (by decide)
      · exact ((show q ≡ 11 [MOD 24] from h).pow 2).trans (by decide)
      · exact ((show q ≡ 17 [MOD 24] from h).pow 2).trans (by decide)
      · exact ((show q ≡ 19 [MOD 24] from h).pow 2).trans (by decide)
    split_ifs with h
    · obtain ⟨k,hk⟩ := h
      rw [hk,pow_succ,pow_mul]
      exact (show (q^2)^k * q ≡ 1^k * q [MOD 24] from (h2.pow _).mul (Nat.ModEq.refl q)) |>.trans (by simp [Nat.ModEq])
    · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
      rw [hk,←two_mul,pow_mul]
      simpa [Nat.ModEq] using h2.pow k
  have impossible (t : ℕ) (ht : t=11 ∨ t=17)
      (only_t : ∀ q ∈ u.primeFactors, Odd (u.factorization q) → q%24=1 ∨ q%24=t) : False := by
    have closed (x y : ℕ) (hx : x%24=1 ∨ x%24=t) (hy : y%24=1 ∨ y%24=t) :
        (x*y)%24=1 ∨ (x*y)%24=t := by
      rw [Nat.mul_mod]
      rcases ht with rfl|rfl <;> rcases hx with h|h <;> rcases hy with g|g <;> simp [h,g]
    have product : ∀ P : Finset ℕ, P ⊆ u.primeFactors →
        (∏ q ∈ P, q^u.factorization q)%24=1 ∨ (∏ q ∈ P, q^u.factorization q)%24=t := by
      intro P
      induction P using Finset.induction_on with
      | empty => simp
      | @insert q P hq ih =>
        intro hsub
        have hm := hsub (Finset.mem_insert_self q P)
        rw [Finset.prod_insert hq]
        apply closed
        · rw [powerResidue hm]
          split_ifs with ho
          · exact only_t q hm ho
          · exact Or.inl rfl
        · exact ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have h := product u.primeFactors Finset.Subset.rfl
    rw [←Nat.prod_primeFactors_pow_factorization (n := u) (by omega)] at h
    omega
  constructor
  · by_contra! h
    apply impossible 17 (Or.inr rfl)
    intro q hq ho
    rcases res q hq with h1|h11|h17|had
    · exact Or.inl h1
    · exact False.elim (h q hq h11 ho)
    · exact Or.inr h17
    · exact False.elim (h19 ⟨q,hq,had,ho⟩)
  · by_contra! h
    apply impossible 11 (Or.inl rfl)
    intro q hq ho
    rcases res q hq with h1|h11|h17|had
    · exact Or.inl h1
    · exact Or.inr h11
    · exact False.elim (h q hq h17 ho)
    · exact False.elim (h19 ⟨q,hq,had,ho⟩)

theorem oddCompanionClasses {C r : ℕ} (hC : C%24=1) (hr : r.Prime) (h19 : r%24=19)
    (hodd : Odd (C.factorization r))
    (res : ∀ q ∈ C.primeFactors, q%24=1 ∨ q%24=11 ∨ q%24=17 ∨ q%24=19) :
    let companion := fun (q t : ℕ) => q ∈ C.primeFactors ∧ q ≠ r ∧ q%24=t ∧ Odd (C.factorization q)
    (∃ q, companion q 19) ∨ ((∃ q, companion q 11) ∧ (∃ q, companion q 17)) := by
  let u := ordCompl[r] C
  have hC0 : C ≠ 0 := by omega
  have hu : r^(C.factorization r)*u=C := Nat.ordProj_mul_ordCompl_eq_self C r
  have du := Nat.ordCompl_dvd C r
  have sub := Nat.primeFactors_mono du hC0
  have mr : r^(C.factorization r) %24 = 19 := by
    obtain ⟨k,hk⟩ := hodd
    have h2 : r^2 ≡ 1 [MOD 24] := ((show r ≡ 19 [MOD 24] from h19).pow 2).trans (by decide)
    rw [hk,pow_succ,pow_mul]
    have hh := (h2.pow k).mul (show r ≡ 19 [MOD 24] from h19)
    simpa [Nat.ModEq] using hh
  have hU : u%24=19 := by
    rw [←hu, Nat.mul_mod, mr] at hC
    have := Nat.mod_lt u (by decide : 0 < 24)
    interval_cases u%24 <;> revert hC <;> decide
  have transfer {q t : ℕ} (hq : q ∈ u.primeFactors) (hm : q%24=t) (ho : Odd (u.factorization q)) :
      q ∈ C.primeFactors ∧ q ≠ r ∧ q%24=t ∧ Odd (C.factorization q) := by
    have hdq : q ∣ u := Nat.dvd_of_mem_primeFactors hq
    have hne : q ≠ r := by
      intro heq
      exact (show ¬r ∣ u from Nat.not_dvd_ordCompl hr hC0) (heq ▸ hdq)
    have hv : u.factorization q = C.factorization q := by
      dsimp only [u]
      rw [Nat.factorization_ordCompl C r]
      simp [hne]
    exact ⟨sub hq,hne,hm,hv ▸ ho⟩
  obtain hh|⟨ha,hb⟩ := layerClasses hU (fun q hq => res q (sub hq))
  · obtain ⟨q,hq,hm,ho⟩ := hh
    exact Or.inl ⟨q,transfer hq hm ho⟩
  · obtain ⟨q,hq,hm,ho⟩ := ha
    obtain ⟨w,hw,hm',ho'⟩ := hb
    exact Or.inr ⟨⟨q,transfer hq hm ho⟩,⟨w,transfer hw hm' ho'⟩⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (odd_seed_residues)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2 (mod24_of_mod8_mod3)

theorem layerResidueInputs {p j : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hj : 0<j) :
    let C := (2^(p^(j+1))+1)/(2^(p^j)+1)
    C%24=1 ∧ ∀ q ∈ C.primeFactors, q%24=1 ∨ q%24=11 ∨ q%24=17 ∨ q%24=19 := by
  let z := 2^(p^j)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨C,hC,hmod⟩ := exists_quot_mod (z:=z) ho
  have hnum : 2^(p^(j+1))+1=(z+1)*C := by
    rw [pow_succ,pow_mul,add_comm]
    exact hC
  change ((2^(p^(j+1))+1)/(z+1))%24=1 ∧ _
  rw [hnum, Nat.mul_div_cancel_left C (Nat.succ_pos z)]
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (ho.pow (n:=j)).nat_add_dvd_pow_add_pow 2 1
  have h3 : C ≡ p [MOD 3] := (show C ≡ p [MOD z+1] from hmod).of_dvd hthree
  change C%3 = p%3 at h3
  have hp3le : 3 ≤ p := by have := hp.two_le; omega
  have hd : 3 ≤ p^j := hp3le.trans (Nat.le_self_pow (by omega) _)
  have hm : 3 ≤ p^(j+1) := hp3le.trans (Nat.le_self_pow (by omega) _)
  have z8 : z%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hd)
  have m8 : 2^(p^(j+1))%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hm)
  have h8 : C%8=1 := by
    have hh := congrArg (fun x : ℕ => x%8) hnum
    simpa [Nat.add_mod,Nat.mul_mod,z8,m8] using hh.symm
  have h24 : C%24=1 := by omega
  refine ⟨h24, ?_⟩
  intro q hq
  have dq := Nat.dvd_of_mem_primeFactors hq
  have hseed : q ∣ 2^(p^(j+1))+1 := hnum ▸ dq.trans (dvd_mul_left C _)
  have qr := Nat.prime_of_mem_primeFactors hq
  have hn3 : q%3 ≠ 0 := by
    intro hz
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qr).mp (Nat.dvd_of_mod_eq_zero hz)
    have h := eq.symm ▸ dq
    omega
  exact mod24_of_mod8_mod3 (odd_seed_residues qr (ho.pow (n:=j+1)) hseed) (by omega)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (layer_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd)

theorem repeatedCompanion {n p j q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hp3 : p%3=1) (hd : p^(j+1) ∣ padicValNat 2 n)
    (hq : q ∈ ((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ).primeFactors)
    (hres : q%24=11 ∨ q%24=17) :
    q ∈ n.primeFactors ∧ orderOf (-2 : ZMod q) = p^(j+1) ∧
      q ∈ S ∧ 2 ∣ n.factorization q := by
  obtain ⟨_, _, hqn, hord⟩ := layer_prime hn (Nat.odd_iff.mpr ha) hp hp3 hd hq
  obtain ⟨hqp, hdq, hn0⟩ := Nat.mem_primeFactors.mp hqn
  obtain ⟨_, hsimple, heven, _⟩ := branch_odd hn hS h3 ha
  have hq2 : q ≠ 2 := by omega
  have hq3 : q%3=2 := by omega
  have hnot : n.factorization q ≠ 1 := fun h => hsimple q hqn hq2 h hq3
  have hpos := hqp.factorization_pos_of_dvd hn0 hdq
  have hm : q ∈ S := (hS q).mpr
    ⟨hqp,hq2,(hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  exact ⟨hqn,hord,hm,Nat.dvd_of_mod_eq_zero (heven q hm hq3)⟩

theorem layer_entry {p j r : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hr : r.Prime)
    (ord : orderOf (-2 : ZMod r)=p^(j+1)) (rd : r ∣ 2^(p^(j+1))+1) :
    let C := (2^(p^(j+1))+1)/(2^(p^j)+1)
    r ∈ C.primeFactors ∧ C ∣ 2^(p^(j+1))+1 := by
  let d := p^j
  let m := p^(j+1)
  let C := ((2^m+1)/(2^d+1) : ℕ)
  have po := hp.odd_of_ne_two (by omega)
  have dp : 0<d := pow_pos hp.pos j
  have md : m=d*p := pow_succ ..
  have dm : d < m := by have := hp.two_le; nlinarith
  have dd := po.nat_add_dvd_pow_add_pow (2^d) 1
  rw [one_pow,←pow_mul,←md] at dd
  have pro : (2^d+1)*C=2^m+1 := Nat.mul_div_cancel' dd
  have cp : C≠0 := by intro h; rw [h,mul_zero] at pro; exact (Nat.succ_ne_zero _) pro.symm
  have no : ¬r∣2^d+1 := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast at h
    have od : Odd d := po.pow
    have hx : (-2:ZMod r)^d=1 := by rw [od.neg_pow]; linear_combination -h
    have dv : m∣d := by change p^(j+1) ∣ d; rw [←ord]; exact orderOf_dvd_of_pow_eq_one hx
    have := Nat.le_of_dvd dp dv
    omega
  have rc : r∣C := (hr.dvd_mul.mp (pro.symm ▸ rd)).resolve_left no
  change r ∈ C.primeFactors ∧ C ∣ 2^m+1
  exact ⟨Nat.mem_primeFactors.mpr ⟨hr,rc,cp⟩, pro ▸ (dvd_mul_left C (2^d+1))⟩

theorem wieferich_lift {m r : ℕ} (hs : r^2 ∣ 2^m+1) (hk : ∃ k, Odd k ∧ r-1=6*m*k) :
    r^2 ∣ 2^(r-1)-1 := by
  obtain ⟨k,_,hk⟩ := hk
  have hzero := (ZMod.natCast_eq_zero_iff _ (r^2)).mpr hs
  push_cast at hzero
  have hm : (2:ZMod (r^2))^m=-1 := by linear_combination hzero
  have he : (2:ZMod (r^2))^(r-1)=1 := by
    rw [show r-1=m*2*(3*k) by rw [hk]; ring, pow_mul, pow_mul (2 : ZMod (r^2)) m 2, hm]
    norm_num
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [he,sub_self]

theorem firstLayerMod24 {p : ℕ} (hp : p.Prime) (hp3 : p%3=1) :
    ((2^p+1)/3 : ℕ)%24 = 19 := by
  have ho := hp.odd_of_ne_two (by omega)
  have hodd := Nat.odd_iff.mp ho
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have he : p = 6*(p/6-1)+7 := by omega
  have hm : (2:ℕ) ^ p ≡ 56 [MOD 72] := by
    have hbase : (2:ℕ)^7 ≡ 56 [MOD 72] := by decide
    have hstep : ∀ k : ℕ, (2:ℕ)^(6*k+7) ≡ 56 [MOD 72] := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        rw [show 6*(k+1)+7=6*k+7+6 by omega, pow_add]
        exact (ih.mul (Nat.ModEq.refl (2^6))).trans (by decide)
    simpa only [←he] using hstep (p/6-1)
  change 2^p%72=56 at hm
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    (1:ℚ)/11 < ∑ z ∈ S, (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1) →
    n.factorization 3=1 → padicValNat 2 n%2=1 → ¬3 ∣ padicValNat 2 n →
    ∀ r ∈ (2^padicValNat 2 n+1).primeFactors, ∀ p j : ℕ, p.Prime → p%3=1 →
    orderOf (-2:ZMod r)=p^(j+1) → 19 ≤ p^(j+1) → p^(j+1) ∣ padicValNat 2 n →
    r ∣ 2^(p^(j+1))+1 → orderOf (2:ZMod r)=2*p^(j+1) →
    r%24=19 → (∃ k, Odd k ∧ r-1=6*p^(j+1)*k) → 115 ≤ r →
    (r ∈ S ∨ (n.factorization r=1 ∧ ¬r^2 ∣ 2^(p^(j+1))+1 ∧ ¬r ∣ padicValNat 2 n ∧
      ∃ z ∈ S, z%3=2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w%6=1 ∧ r+1=4*z*w)) →
    j=0 → ((2^p+1)/3 : ℕ)%24=19 → p^(j+1) ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    (1:ℚ)/11 < ∑ z ∈ S, (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1) →
    n.factorization 3=1 → padicValNat 2 n%2=1 → ¬3 ∣ padicValNat 2 n →
    ∀ r ∈ (2^padicValNat 2 n+1).primeFactors, ∀ p j : ℕ, p.Prime → p%3=1 →
    orderOf (-2:ZMod r)=p^(j+1) → 19 ≤ p^(j+1) → p^(j+1) ∣ padicValNat 2 n →
    r ∣ 2^(p^(j+1))+1 → orderOf (2:ZMod r)=2*p^(j+1) →
    r%24=19 → (∃ k, Odd k ∧ r-1=6*p^(j+1)*k) → 115 ≤ r →
    (r ∈ S ∨ (n.factorization r=1 ∧ ¬r^2 ∣ 2^(p^(j+1))+1 ∧ ¬r ∣ padicValNat 2 n ∧
      ∃ z ∈ S, z%3=2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w%6=1 ∧ r+1=4*z*w)) →
    0 < j → let C := (2^(p^(j+1))+1)/(2^(p^j)+1)
      r ∈ S → Even (C.factorization r) → r^2 ∣ C → r^2 ∣ 2^(r-1)-1 → p^(j+1) ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    (1:ℚ)/11 < ∑ z ∈ S, (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1) →
    n.factorization 3=1 → padicValNat 2 n%2=1 → ¬3 ∣ padicValNat 2 n →
    ∀ r ∈ (2^padicValNat 2 n+1).primeFactors, ∀ p j : ℕ, p.Prime → p%3=1 →
    orderOf (-2:ZMod r)=p^(j+1) → 19 ≤ p^(j+1) → p^(j+1) ∣ padicValNat 2 n →
    r ∣ 2^(p^(j+1))+1 → orderOf (2:ZMod r)=2*p^(j+1) →
    r%24=19 → (∃ k, Odd k ∧ r-1=6*p^(j+1)*k) → 115 ≤ r →
    (r ∈ S ∨ (n.factorization r=1 ∧ ¬r^2 ∣ 2^(p^(j+1))+1 ∧ ¬r ∣ padicValNat 2 n ∧
      ∃ z ∈ S, z%3=2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w%6=1 ∧ r+1=4*z*w)) →
    0 < j → let C := (2^(p^(j+1))+1)/(2^(p^j)+1)
      Odd (C.factorization r) → (∃ q ∈ C.primeFactors, q ≠ r ∧ q%24=19 ∧
        Odd (C.factorization q) ∧ q ∈ n.primeFactors ∧ orderOf (-2:ZMod q)=p^(j+1)) →
      p^(j+1) ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    (1:ℚ)/11 < ∑ z ∈ S, (((S.card:ℚ)+2)*z+1)/((z:ℚ)^2+1) →
    n.factorization 3=1 → padicValNat 2 n%2=1 → ¬3 ∣ padicValNat 2 n →
    ∀ r ∈ (2^padicValNat 2 n+1).primeFactors, ∀ p j : ℕ, p.Prime → p%3=1 →
    orderOf (-2:ZMod r)=p^(j+1) → 19 ≤ p^(j+1) → p^(j+1) ∣ padicValNat 2 n →
    r ∣ 2^(p^(j+1))+1 → orderOf (2:ZMod r)=2*p^(j+1) →
    r%24=19 → (∃ k, Odd k ∧ r-1=6*p^(j+1)*k) → 115 ≤ r →
    (r ∈ S ∨ (n.factorization r=1 ∧ ¬r^2 ∣ 2^(p^(j+1))+1 ∧ ¬r ∣ padicValNat 2 n ∧
      ∃ z ∈ S, z%3=2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w%6=1 ∧ r+1=4*z*w)) →
    0 < j → let C := (2^(p^(j+1))+1)/(2^(p^j)+1)
      Odd (C.factorization r) →
      (∃ q w : ℕ, q ≠ w ∧ q%24=11 ∧ w%24=17 ∧ q ∈ C.primeFactors ∧ w ∈ C.primeFactors ∧
        Odd (C.factorization q) ∧ Odd (C.factorization w) ∧ q ∈ S ∧ w ∈ S ∧
        2 ∣ n.factorization q ∧ 2 ∣ n.factorization w ∧
        orderOf (-2:ZMod q)=p^(j+1) ∧ orderOf (-2:ZMod w)=p^(j+1)) → p^(j+1) ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩ ⟨E,hE⟩
  refine ⟨max (max A B) (max D E), ?_⟩
  intro n hn S hS hsmall hbad h3 ha hna r hr p j hp hp3 hord h19 hd hrd ho2 hr19 hk h115 hbranch
  have mass := reciprocal_mass (fun z hz => ((hS z).mp hz).1.pos) hbad
  by_cases hj : j=0
  · exact (hA n hn S hS hsmall mass h3 ha hna r hr p j hp hp3 hord h19 hd hrd ho2 hr19 hk h115 hbranch hj (firstLayerMod24 hp hp3)).trans
      ((le_max_left A B).trans (le_max_left _ _))
  have hj' : 0 < j := Nat.pos_of_ne_zero hj
  let C := ((2^(p^(j+1))+1)/(2^(p^j)+1) : ℕ)
  have rp := Nat.prime_of_mem_primeFactors hr
  obtain ⟨rc, cd⟩ := layer_entry hp hp3 rp hord hrd
  change r ∈ C.primeFactors at rc
  change C ∣ 2^(p^(j+1))+1 at cd
  by_cases odd : Odd (C.factorization r)
  · obtain ⟨hc,hres⟩ := layerResidueInputs hp hp3 hj'
    rcases oddCompanionClasses hc rp hr19 odd hres with ⟨q,hq,hnq,hq19,hoq⟩ | ⟨⟨q,hq,_,hq11,hoq⟩,⟨w,hw,_,hw17,how⟩⟩
    · obtain ⟨_,_,hqn,hqo⟩ := layer_prime hn (Nat.odd_iff.mpr ha) hp hp3 hd hq
      exact (hD n hn S hS hsmall mass h3 ha hna r hr p j hp hp3 hord h19 hd hrd ho2 hr19 hk h115 hbranch hj' odd ⟨q,hq,hnq,hq19,hoq,hqn,hqo⟩).trans
        ((le_max_left D E).trans (le_max_right _ _))
    · obtain ⟨_,oq,qs,eq⟩ := repeatedCompanion hn hS h3 ha hp hp3 hd hq (.inl hq11)
      obtain ⟨_,ow,ws,ew⟩ := repeatedCompanion hn hS h3 ha hp hp3 hd hw (.inr hw17)
      have qw : q ≠ w := by intro e; rw [e] at hq11; omega
      exact (hE n hn S hS hsmall mass h3 ha hna r hr p j hp hp3 hord h19 hd hrd ho2 hr19 hk h115 hbranch hj' odd
        ⟨q,w,qw,hq11,hw17,hq,hw,hoq,how,qs,ws,eq,ew,oq,ow⟩).trans
        ((le_max_right D E).trans (le_max_right _ _))
  · have ev := Nat.not_odd_iff_even.mp odd
    have rc' := Nat.mem_primeFactors.mp rc
    have pos := rp.factorization_pos_of_dvd rc'.2.2 rc'.2.1
    obtain ⟨k,hk'⟩ := ev
    have sq : r^2 ∣ C := (rp.pow_dvd_iff_le_factorization rc'.2.2).mpr (by omega)
    have sn := sq.trans cd
    have rs : r ∈ S := hbranch.resolve_right (fun h => h.2.1 sn)
    exact (hB n hn S hS hsmall mass h3 ha hna r hr p j hp hp3 hord h19 hd hrd ho2 hr19 hk h115 hbranch hj' rs ⟨k,hk'⟩ sq (wieferich_lift sn hk)).trans
      ((le_max_right A B).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2_H4_R1
