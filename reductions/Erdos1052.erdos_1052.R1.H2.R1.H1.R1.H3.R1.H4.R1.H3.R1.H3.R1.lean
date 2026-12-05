import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Credit: @cbastean
/-!
Join two prime-power components when the same odd prime congruent to 2 modulo 3
occurs to odd multiplicity in both of their unitary sums. In the component containing 2
there is an odd prime with an even 2-adic valuation in its unitary sum. This is stronger
than the first shared prime supplied by the parity of the seed alone. On any prime separating
this connected component from its complement, an odd valuation on one side would force an
odd valuation on the other side as well, creating an edge across the cut. The product on
the component thus has a prescribed residue modulo 3. The contribution of 2 then forces
the existence of an endpoint with even 2-adic valuation.

Every such odd endpoint has odd exponent, is at least 19, is 7 modulo 12 and is not 7
modulo 16. The first open bound concerns the case with a simple endpoint in this component,
and the second requires an endpoint of odd exponent at least three when no simple one exists.
The connectivity statement applies before imposing a valuation cutoff on the exponent of 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    (∃ r ∈ S, Relation.ReflTransGen E 2 r ∧
      3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧
      Even ((F r).factorization 2)) → padicValNat 2 n ≤ A

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

theorem mod_three_sign {X : ℕ} (hX : X ≠ 0) (h3 : ¬3 ∣ X)
    (he : ∀ p ∈ X.primeFactors, p ≠ 2 → p%3 = 2 → Even (X.factorization p)) :
    (X : ZMod 3) = (-1)^(X.factorization 2) := by
  classical
  have hf := congrArg (fun t : ℕ => (t : ZMod 3)) (prod_primeFactors_pow_self hX)
  push_cast at hf
  rw [← hf]
  calc
    _ = ∏ p ∈ X.primeFactors, (if p = 2 then (-1 : ZMod 3)^(X.factorization 2) else 1) := by
      apply prod_congr rfl
      intro p hp
      by_cases h : p = 2
      · subst p
        simp only [if_true]
        congr 1
      rw [if_neg h]
      have hm : p%3 ≠ 0 := fun hh => h3 ((Nat.dvd_of_mod_eq_zero hh).trans (Nat.dvd_of_mem_primeFactors hp))
      rcases (by omega : p%3=1 ∨ p%3=2) with h1 | h2
      · have hx : (p : ZMod 3) = 1 := by exact (ZMod.natCast_eq_natCast_iff' p 1 3).mpr h1
        simp [hx]
      · have hx : (p : ZMod 3) = -1 := by
          calc (p : ZMod 3) = (2 : ℕ) := (ZMod.natCast_eq_natCast_iff' p 2 3).mpr h2
               _ = -1 := by decide
        rw [hx, (he p hp h h2).neg_one_pow]
    _ = _ := by
      by_cases hm : 2 ∈ X.primeFactors
      · simp [hm]
      · have hz : X.factorization 2 = 0 := by
          by_contra hn
          exact hm (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hn,hX⟩)
        simp [hz]

theorem odd_term_of_odd_sum {T : Finset ℕ} {v : ℕ → ℕ} (hu : Odd (∑ r ∈ T, v r)) :
    ∃ r ∈ T, Odd (v r) := by
  by_contra h
  push Not at h
  have hs : Even (∑ r ∈ T, v r) := Finset.even_sum v fun r hr => Nat.not_odd_iff_even.mp (h r hr)
  exact Nat.not_even_iff_odd.mpr hu hs

theorem connected_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (he : ∀ p ∈ n.primeFactors, p%3 = 2 → n.factorization p % 2 = 0) :
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧
      Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ Relation.ReflTransGen E 2 r ∧
      Even ((F r).factorization 2) := by
  classical
  intro F E
  let P := n.primeFactors
  let C := P.filter fun r => Relation.ReflTransGen E 2 r
  let X := ∏ r ∈ C, F r
  have hF (r : ℕ) : F r ≠ 0 := by dsimp [F]; omega
  have hP : 2 ∈ P := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hC : 2 ∈ C := mem_filter.mpr ⟨hP,.refl⟩
  have hCP : C ⊆ P := filter_subset _ _
  have hX : X ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hF r
  have hXn : X ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset C P F hCP
  have hX3 : ¬3 ∣ X := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp (hd.trans hXn) with hd | hd
    · omega
    · exact h3 hd
  have even_col (p : ℕ) (hp : p ∈ X.primeFactors) (hp2 : p ≠ 2) (hp3 : p%3=2) :
      Even (X.factorization p) := by
    by_contra hn
    have hodd := Nat.not_even_iff_odd.mp hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hnd2 : ¬p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)
    have hpn := (hpp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans hXn)).resolve_left hnd2
    have hpm : p ∈ P := Nat.mem_primeFactors.mpr ⟨hpp,hpn,h.2.ne'⟩
    have htotal : ∑ r ∈ P, (F r).factorization p = n.factorization p := by
      rw [← Nat.factorization_prod_apply (fun r _ => hF r)]
      change (∏ r ∈ n.primeFactors, (1+r^n.factorization r)).factorization p = _
      rw [prod_eq_two_mul h, Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd2, zero_add]
    have hv : X.factorization p = ∑ r ∈ C, (F r).factorization p :=
      Nat.factorization_prod_apply (fun r _ => hF r)
    rw [hv] at hodd
    obtain ⟨r,hr,hor⟩ := odd_term_of_odd_sum hodd
    have hadd := Finset.sum_sdiff hCP (f := fun r => (F r).factorization p)
    have hrest : Odd (∑ s ∈ P \ C, (F s).factorization p) := by
      rw [Nat.odd_iff] at hodd ⊢
      have := he p hpm hp3
      omega
    obtain ⟨s,hs,hos⟩ := odd_term_of_odd_sum hrest
    obtain ⟨hsP,hsC⟩ := mem_sdiff.mp hs
    have hrs : E r s := ⟨hCP hr,hsP,p,hpp,hp2,hp3,hor,hos⟩
    exact hsC (mem_filter.mpr ⟨hsP, (mem_filter.mp hr).2.tail hrs⟩)
  have hxsign := mod_three_sign hX hX3 even_col
  have hF3 (r : ℕ) (hr : r ∈ P) : (F r : ZMod 3) = -1 := by
    have hnd : r%3 ≠ 0 := fun hz => h3 ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hr))
    have hrpow : (r:ZMod 3)^n.factorization r = 1 := by
      rcases (by omega : r%3=1 ∨ r%3=2) with hh | hh
      · have hx : (r:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff' r 1 3).mpr hh
        simp [hx]
      · have hx : (r:ZMod 3)=-1 :=
          ((ZMod.natCast_eq_natCast_iff' r 2 3).mpr hh).trans (by decide)
        exact hx ▸ (Nat.even_iff.mpr (he r hr hh)).neg_one_pow
    dsimp [F]
    push_cast
    rw [hrpow]
    decide
  have hxconst : (X : ZMod 3) = (-1)^C.card := by
    dsimp [X]
    push_cast
    simpa using (prod_congr rfl (fun r hr => hF3 r (hCP hr)) :
      (∏ r ∈ C, (F r : ZMod 3)) = ∏ _r ∈ C, -1)
  by_contra hnone
  push Not at hnone
  have h2odd : ¬2 ∣ F 2 := by
    have he2 : n.factorization 2 ≠ 0 := (Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)).ne'
    have hd := dvd_pow_self 2 he2
    intro hc
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_left hd).mp hc)
  have hf2 : X.factorization 2 = ∑ r ∈ C.erase 2, (F r).factorization 2 := by
    dsimp [X]
    rw [Nat.factorization_prod_apply (fun r _ => hF r), ← Finset.add_sum_erase C _ hC,
      Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add]
  have hxc : (-1:ZMod 3)^(X.factorization 2) = (-1)^(C.erase 2).card := by
    rw [hf2, ← Finset.prod_pow_eq_pow_sum]
    simpa using (prod_congr rfl (fun r hr => by
      obtain ⟨hne,hcr⟩ := mem_erase.mp hr
      obtain ⟨hp,reach⟩ := mem_filter.mp hcr
      exact (Nat.not_even_iff_odd.mp (hnone r hp hne reach)).neg_one_pow :
      _) : (∏ r ∈ C.erase 2, (-1:ZMod 3)^((F r).factorization 2)) = ∏ _r ∈ C.erase 2, -1)
  have eqn := (hxconst.symm.trans hxsign).trans hxc
  have hcsize := Finset.card_erase_add_one hC
  rw [← hcsize, pow_succ] at eqn
  have hne : (-1:ZMod 3)^((C.erase 2).card) ≠ 0 := pow_ne_zero _ (by decide)
  have heq : (-1 : ZMod 3) = 1 := mul_left_cancel₀ hne (eqn.trans (mul_one _).symm)
  exact (by decide : (-1:ZMod 3) ≠ 1) heq

/-- An endpoint is an odd-exponent prime at least 19, in a narrower set of classes than 1 mod 3. -/
theorem endpoint_shape {n r : ℕ} (h3 : ¬3 ∣ n) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (he : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p % 2 = 0)
    (hv : Even ((1+r^n.factorization r).factorization 2)) :
    Odd (n.factorization r) ∧ r%12 = 7 ∧ r%16 ≠ 7 ∧ 19 ≤ r := by
  let e := n.factorization r
  let f := 1+r^e
  have hfn : f ≠ 0 := by dsimp [f]; omega
  have hp := Nat.prime_of_mem_primeFactors hr
  have hor := Nat.odd_iff.mp (hp.odd_of_ne_two hr2)
  have bad4 (hm : r^e%4 = 1) : False := by
    have hmf : f%4=2 := by dsimp [f]; omega
    have hd2 : 2 ∣ f := by omega
    have hd4 : ¬2^2 ∣ f := by norm_num; omega
    have hpos := Nat.prime_two.factorization_pos_of_dvd hfn hd2
    have hlt : ¬2 ≤ f.factorization 2 := fun h => hd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hfn).mpr h)
    change Even (f.factorization 2) at hv
    rw [Nat.even_iff] at hv
    omega
  have h4 : r%4=3 := by
    by_contra hx
    have hm : r%4=1 := by omega
    apply bad4
    rw [Nat.pow_mod, hm, one_pow]
    decide
  have ho : Odd e := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    apply bad4
    rw [hk, show k+k=2*k by ring, pow_mul, Nat.pow_mod, Nat.pow_mod r 2 4, h4]
    norm_num
  have h1 : r%3=1 := by
    have hn0 : r%3≠0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hr))
    have hn2 : r%3≠2 := fun h => Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr (he r hr h))
    omega
  have hx7 : r%16 ≠ 7 := by
    intro hx
    obtain ⟨k,hk⟩ := ho
    have hm : r^e%16=7 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod r 2 16, hx]
      norm_num
    have h8 : 8 ∣ f := by dsimp [f]; omega
    have h16 : ¬16 ∣ f := by dsimp [f]; omega
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hfn).mp h8
    have hlt : ¬4 ≤ f.factorization 2 := fun h => h16 ((Nat.prime_two.pow_dvd_iff_le_factorization hfn).mpr h)
    change Even (f.factorization 2) at hv
    rw [Nat.even_iff] at hv
    omega
  exact ⟨ho, by omega, hx7, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hbad hno3 hmin hsimple heven hseed hparity hsupply h32 h64 h128
  let F := fun r : ℕ => 1+r^n.factorization r
  let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
  by_cases h : (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2))
  · exact (hA n hn S hS hcard hbad hno3 hmin hsimple heven hseed hparity hsupply h32 h64 h128 h).trans (le_max_left _ _)
  apply LE.le.trans _ (le_max_right A B)
  apply hB n hn S hS hcard hbad hno3 hmin hsimple heven hseed hparity hsupply h32 h64 h128 h
  obtain ⟨r,hr,hr2,hpath,hvs⟩ := connected_source hn hno3 heven
  obtain ⟨ho,hm,hn7,h19⟩ := endpoint_shape hno3 hr hr2 heven hvs
  have hne : n.factorization r ≠ 1 := fun hh => h ⟨r,hr,hpath,hh,h19,hm,hn7,hvs⟩
  have hhigh : 3 ≤ n.factorization r := by rw [Nat.odd_iff] at ho; omega
  have hrs : r ∈ S := (hS r).mpr ⟨Nat.prime_of_mem_primeFactors hr,hr2,
    ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  exact ⟨r,hrs,hpath,hhigh,ho,h19,hm,hn7,hvs⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
