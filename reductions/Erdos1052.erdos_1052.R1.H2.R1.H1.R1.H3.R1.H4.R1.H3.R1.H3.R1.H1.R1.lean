import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1

/-! Delete the simple even-valuation endpoints from the parity graph in event
PR 47897 and retain the component of 2. An odd column on this component forces
a simple boundary endpoint. When all columns are even, a reachable simple
endpoint forces a repeated interior endpoint and two distinct simple boundary
endpoints. They are separated by at least twelve times their common label, and
the fourth power of that label divides n. We use the unitary product formula
stated by M. V. Subbarao and L. J. Warren. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

open Finset Relation
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
  (mod_three_sign endpoint_shape odd_term_of_odd_sum)

/-- A path from a member of C to a point outside C must cross its boundary. -/
private theorem first_exit {E : ℕ → ℕ → Prop} {C : Finset ℕ} {a b : ℕ}
    (ha : a ∈ C) (hb : b ∉ C) (path : ReflTransGen E a b) :
    ∃ x ∈ C, ∃ y ∉ C, E x y := by
  by_contra absent
  have stay {z : ℕ} (hz : ReflTransGen E a z) : z ∈ C := by
    induction hz with
    | refl => exact ha
    | tail _ edge ih =>
      by_contra out
      exact absent ⟨_,ih,_,out,edge⟩
  exact hb (stay path)

/-- A nonempty even column has positive weight at least two and at least two
distinct rows of odd weight. -/
private theorem even_column {T : Finset ℕ} {w : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ T) (ho : Odd (w x)) (he : Even (∑ y ∈ T, w y)) :
    2 ≤ ∑ y ∈ T, w y ∧ 2 ≤ (T.filter (fun y => Odd (w y))).card := by
  have hle := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hx
  have hpos := card_pos.mpr (show (T.filter (fun y => Odd (w y))).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,ho⟩⟩)
  have hc := (even_sum_iff_even_card_odd w).mp he
  rw [Nat.even_iff] at he hc
  rw [Nat.odd_iff] at ho
  omega

private theorem row_sign {r e : ℕ} (hn : r%3≠0) (he : r%3=2 → Even e) :
    ((1+r^e : ℕ) : ZMod 3) = -1 := by
  push_cast
  rcases (show r%3=1 ∨ r%3=2 by omega) with h|h
  · have hr : (r : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' r 1 3).mpr h
    rw [hr, one_pow]
    decide
  · have hr : (r : ZMod 3) = -1 :=
      ((ZMod.natCast_eq_natCast_iff' r 2 3).mpr h).trans (by decide)
    rw [hr, (he h).neg_one_pow]
    decide

private theorem sign_even {i j : ℕ} (h : (-1 : ZMod 3)^i = (-1)^j) : Even i ↔ Even j := by
  constructor
  · intro hi
    by_contra hj
    rw [hi.neg_one_pow, (Nat.not_even_iff_odd.mp hj).neg_one_pow] at h
    exact (by decide : (1:ZMod 3) ≠ -1) h
  · intro hj
    by_contra hi
    rw [hj.neg_one_pow, (Nat.not_even_iff_odd.mp hi).neg_one_pow] at h
    exact (by decide : (-1:ZMod 3) ≠ 1) h

/-- The mod-three parity argument applies to an arbitrary cut containing 2
when its odd residue-two columns have even totals on that cut. -/
theorem closed_cut {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (he : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (htwo : 2 ∈ C)
    (hcols : ∀ p : ℕ, p.Prime → p≠2 → p%3=2 →
      Even (∑ r ∈ C, (1+r^n.factorization r).factorization p)) :
    ∃ r ∈ C, r ≠ 2 ∧ Even ((1+r^n.factorization r).factorization 2) := by
  let F := fun r : ℕ => 1+r^n.factorization r
  let X := ∏ r ∈ C, F r
  have hF (r : ℕ) : F r ≠ 0 := by dsimp [F]; positivity
  have hX : X ≠ 0 := prod_ne_zero_iff.mpr (fun r _ => hF r)
  have hdiv : X ∣ 2*n := (prod_dvd_prod_of_subset _ _ F hC).trans
    (dvd_of_eq (prod_eq_two_mul hn))
  have hX3 : ¬3 ∣ X := fun h => (Nat.prime_three.dvd_mul.mp (h.trans hdiv)).elim (by decide) h3
  have sign := mod_three_sign hX hX3 (fun p hp hp2 hp3 => by
    change Even ((∏ r ∈ C, F r).factorization p)
    rw [Nat.factorization_prod_apply (fun r _ => hF r)]
    exact hcols p (Nat.prime_of_mem_primeFactors hp) hp2 hp3)
  have whole : (X : ZMod 3) = (-1)^C.card := by
    change ((∏ r ∈ C, F r : ℕ) : ZMod 3) = _
    push_cast
    calc
      _ = ∏ _r ∈ C, (-1 : ZMod 3) := by
        apply prod_congr rfl
        intro r hr
        exact row_sign (fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors (hC hr))))
          (fun h => Nat.even_iff.mpr (he r (hC hr) h))
      _ = _ := prod_const _
  have parity := sign_even (sign.symm.trans whole)
  have hodd2 : ¬ 2 ∣ F 2 := by
    have he2 := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (hC htwo))
    exact fun h => (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_left (dvd_pow_self 2 he2.ne')).mpr h)
  by_contra absent
  let w := fun r : ℕ => (F r).factorization 2
  have hset : C.filter (fun r => Odd (w r)) = C.erase 2 := by
    ext r
    constructor
    · intro h
      obtain ⟨hr,ho⟩ := mem_filter.mp h
      refine mem_erase.mpr ⟨?_,hr⟩
      rintro rfl
      change Odd ((F 2).factorization 2) at ho
      rw [Nat.factorization_eq_zero_of_not_dvd hodd2] at ho
      exact (by decide : ¬Odd 0) ho
    · intro h
      obtain ⟨hne,hr⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨hr,Nat.not_even_iff_odd.mp (fun hev => absent ⟨r,hr,hne,hev⟩)⟩
  have hv : X.factorization 2 = ∑ r ∈ C, w r := Nat.factorization_prod_apply (fun r _ => hF r)
  rw [hv, even_sum_iff_even_card_odd w, hset] at parity
  have hh := card_erase_add_one htwo
  simp only [Nat.even_iff] at parity
  omega

/-- Two simple rows meeting the same odd label are congruent both modulo
twelve and modulo the label. -/
theorem boundary_gap {p r s : ℕ} (hp : p.Prime) (hp2 : p≠2) (hp3 : p%3=2)
    (hr : r%12=7) (hs : s%12=7) (hlt : r < s) (hd : p∣r+1) (he : p∣s+1) :
    r + 12 * p ≤ s := by
  have hc : p.Coprime 12 := hp.coprime_iff_not_dvd.mpr (by
    intro hb
    have hle := Nat.le_of_dvd (by decide : 0<12) hb
    interval_cases p <;> norm_num at *)
  have h12 : 12 ∣ s-r := (Nat.modEq_iff_dvd' hlt.le).mp (show r ≡ s [MOD 12] from hr.trans hs.symm)
  have hprime : p ∣ s-r := by
    have h := Nat.dvd_sub he hd
    simpa only [Nat.add_sub_add_right] using h
  have hsize := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (hc.symm.mul_dvd_of_dvd_of_dvd h12 hprime)
  omega

/-- An exact alternative for the original reachable simple endpoint. -/
theorem boundary_iff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n) (ha : 128 ≤ padicValNat 2 n)
    (he : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q%2=0) :
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    let L := fun r : ℕ => n.factorization r = 1 ∧ Even ((F r).factorization 2)
    let R := fun x y : ℕ => E x y ∧ ¬ L y
    let C := n.primeFactors.filter (fun x => Relation.ReflTransGen R 2 x)
    (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) ↔
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd (∑ x ∈ C, (F x).factorization p)) ∨ ((∃ t ∈ S, t ∈ C ∧ 3 ≤ n.factorization t ∧ Odd (n.factorization t) ∧ Even ((F t).factorization 2)) ∧
    (∃ p ∈ S, p%3=2 ∧ p^4 ∣ n ∧ 2 ≤ (C.filter (fun x => Odd ((F x).factorization p))).card ∧
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, L r ∧ L s ∧
        Odd ((F r).factorization p) ∧ Odd ((F s).factorization p) ∧ r + 12*p ≤ s)) := by
  classical
  intro F E L R C
  let T := n.primeFactors
  let w := fun r p : ℕ => (F r).factorization p
  have htwo : 2 ∈ T := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega),hn.2.ne'⟩
  have h2L : ¬ L 2 := by
    intro h
    have ht := h.1
    change n.factorization 2 = 1 at ht
    rw [Nat.factorization_def _ Nat.prime_two] at ht
    omega
  have hroot : 2 ∈ C := mem_filter.mpr ⟨htwo,ReflTransGen.refl⟩
  have subset : C ⊆ T := filter_subset _ _
  have notL {x : ℕ} (hx : x ∈ C) : ¬ L x := by
    rcases (ReflTransGen.cases_tail (mem_filter.mp hx).2) with h|⟨y,_,h⟩
    · exact h ▸ h2L
    · exact h.2
  have full {x : ℕ} (hx : x ∈ C) : ReflTransGen E 2 x := by
    have path : ReflTransGen R 2 x := (mem_filter.mp hx).2
    clear hx
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail edge.1
  have arrive {p x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2)
      (hx : x ∈ C) (hox : Odd (w x p)) (hy : y ∈ T \ C) (hoy : Odd (w y p)) :
      L y ∧ ReflTransGen E 2 y := by
    obtain ⟨hyT,hyC⟩ := mem_sdiff.mp hy
    have edge : E x y := ⟨subset hx,hyT,p,hp,hp2,hp3,hox,hoy⟩
    have terminal : L y := by
      by_contra h
      exact hyC (mem_filter.mpr ⟨hyT, (mem_filter.mp hx).2.tail (show R x y from ⟨edge,h⟩)⟩)
    exact ⟨terminal,(full hx).tail edge⟩
  have shape {x : ℕ} (hx : x ∈ T) (hL : L x) :
      19 ≤ x ∧ x%12=7 ∧ x%16≠7 := by
    have hne : x ≠ 2 := fun h => h2L (h ▸ hL)
    obtain ⟨_,hm,h16,hmin⟩ := endpoint_shape h3 hx hne he hL.2
    exact ⟨hmin,hm,h16⟩
  have hf (r : ℕ) : F r ≠ 0 := by dsimp [F]; positivity
  have column (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
      (∑ x ∈ T, w x p) = n.factorization p := by
    change (∑ x ∈ n.primeFactors, (1+x^n.factorization x).factorization p) = _
    rw [← Nat.factorization_prod_apply (fun r _ => hf r), prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ 2 from
        fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), zero_add]
  have total (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2) :
      Even (∑ x ∈ T, w x p) := by
    rw [column p hp hp2]
    by_cases hm : p ∈ T
    · exact Nat.even_iff.mpr (he p hm hp3)
    · have hd : ¬p ∣ n := fun h => hm (Nat.mem_primeFactors.mpr ⟨hp,h,hn.2.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero
  have outside_parity (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2) :
      Even (∑ x ∈ T \ C, w x p) ↔ Even (∑ x ∈ C, w x p) := by
    have hh := total p hp hp2 hp3
    rw [← sum_sdiff subset, Nat.even_add] at hh
    exact hh
  have odd_witness (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2)
      (hodd : Odd (∑ x ∈ C, w x p)) :
      ∃ r ∈ T, ReflTransGen E 2 r ∧ L r := by
    obtain ⟨x,hx,hox⟩ := odd_term_of_odd_sum hodd
    have hout := Nat.not_even_iff_odd.mp (fun h => Nat.not_even_iff_odd.mpr hodd
      ((outside_parity p hp hp2 hp3).mp h))
    obtain ⟨y,hy,hoy⟩ := odd_term_of_odd_sum hout
    have hy' := arrive hp hp2 hp3 hx hox hy hoy
    exact ⟨y,(mem_sdiff.mp hy).1,hy'.2,hy'.1⟩
  constructor
  · rintro ⟨r,hr,path,hsimple,hmin,hr12,hr16,hdy⟩
    by_cases escape : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd (∑ x ∈ C, w x p)
    · exact Or.inl escape
    right
    have closed (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2) :
        Even (∑ x ∈ C, w x p) := Nat.not_odd_iff_even.mp
      (fun h => escape ⟨p,hp,hp2,hp3,h⟩)
    constructor
    · obtain ⟨t,ht,ht2,hval⟩ := closed_cut hn h3 he subset hroot closed
      have htT := subset ht
      have htprime := Nat.prime_of_mem_primeFactors htT
      have htpos := htprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htT)
      have hneq : n.factorization t ≠ 1 := fun h => notL ht ⟨h,hval⟩
      obtain ⟨hodd,_,_,_⟩ := endpoint_shape h3 htT ht2 he hval
      have hlarge : 3 ≤ n.factorization t := by
        obtain ⟨j,hj⟩ := hodd
        omega
      have hsq := (htprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization t by omega)
      exact ⟨t,(hs t).mpr ⟨htprime,ht2,hsq⟩,ht,hlarge,hodd,hval⟩
    · have hrC : r ∉ C := fun h => notL h ⟨hsimple,hdy⟩
      obtain ⟨x,hx,y,hyC,hxy⟩ := first_exit hroot hrC path
      obtain ⟨_,hyT,p,hp,hp2,hp3,hox,hoy⟩ := hxy
      have hy : y ∈ T \ C := mem_sdiff.mpr ⟨hyT,hyC⟩
      have inside := even_column hx hox (closed p hp hp2 hp3)
      have outside := even_column hy hoy ((outside_parity p hp hp2 hp3).mpr (closed p hp hp2 hp3))
      have hsplit := sum_sdiff (f:=fun x => w x p) subset
      have heq := column p hp hp2
      have hfour : 4 ≤ n.factorization p := by
        calc
          4 = 2+2 := rfl
          _ ≤ (∑ x ∈ T \ C, w x p) + ∑ x ∈ C, w x p := Nat.add_le_add outside.1 inside.1
          _ = _ := hsplit.trans heq
      have h4 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hfour
      have hpS := (hs p).mpr ⟨hp,hp2,(pow_dvd_pow p (by decide : 2 ≤ 4)).trans h4⟩
      refine ⟨p,hpS,hp3,h4,inside.2,?_⟩
      obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp outside.2
      have pack (b c : ℕ) (hb : b ∈ (T \ C).filter (fun i => Odd (w i p)))
          (hc : c ∈ (T \ C).filter (fun i => Odd (w i p))) (hlt : b < c) :
          ∃ r ∈ T, ∃ s ∈ T, L r ∧ L s ∧ Odd (w r p) ∧ Odd (w s p) ∧ r + 12*p ≤ s := by
        obtain ⟨hbO,hob⟩ := mem_filter.mp hb
        obtain ⟨hcO,hoc⟩ := mem_filter.mp hc
        have hbT := (mem_sdiff.mp hbO).1
        have hcT := (mem_sdiff.mp hcO).1
        have hbL := (arrive hp hp2 hp3 hx hox hbO hob).1
        have hcL := (arrive hp hp2 hp3 hx hox hcO hoc).1
        have divides {j : ℕ} (hL : L j) (ho : Odd (w j p)) : p ∣ j+1 := by
          have hd := (hp.dvd_iff_one_le_factorization (hf j)).mpr (show 1 ≤ (F j).factorization p from ho.pos)
          simpa only [F,hL.1,pow_one,add_comm] using hd
        exact ⟨b,hbT,c,hcT,hbL,hcL,hob,hoc,boundary_gap hp hp2 hp3 (shape hbT hbL).2.1
          (shape hcT hcL).2.1 hlt (divides hbL hob) (divides hcL hoc)⟩
      rcases lt_or_gt_of_ne hbc with h|h
      · exact pack b c hb hc h
      · exact pack c b hc hb h
  · intro cases
    have finish {r : ℕ} (hr : r ∈ T) (reach : ReflTransGen E 2 r) (hL : L r) :
        ∃ r ∈ T, ReflTransGen E 2 r ∧ n.factorization r = 1 ∧
          19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2) := by
      obtain ⟨hmin,h12,h16⟩ := shape hr hL
      exact ⟨r,hr,reach,hL.1,hmin,h12,h16,hL.2⟩
    rcases cases with ⟨p,hp,hp2,hp3,ho⟩ | ⟨_,p,hpS,hp3,_,hcard,r,hr,s,hs',hL,_,ho,_,_⟩
    · obtain ⟨r,hr,hreach,hL⟩ := odd_witness p hp hp2 hp3 ho
      exact finish hr hreach hL
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C.filter (fun i => Odd (w i p))).card from
        lt_of_lt_of_le (by decide : 0 < 2) hcard)
      obtain ⟨hxC,hox⟩ := mem_filter.mp hx
      obtain ⟨hp,hp2,_⟩ := (hs p).mp hpS
      have edge : E x r := ⟨subset hxC,hr,p,hp,hp2,hp3,hox,ho⟩
      exact finish hr ((full hxC).tail edge) hL

/-- Bound the binary exponent in the presence of an odd column on the restricted component. -/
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
    let L := fun r : ℕ => n.factorization r = 1 ∧ Even ((F r).factorization 2)
    let R := fun x y : ℕ => E x y ∧ ¬ L y
    let C := n.primeFactors.filter (fun x => Relation.ReflTransGen R 2 x)
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd (∑ x ∈ C, (F x).factorization p)) → padicValNat 2 n ≤ A

/-- Bound the mixed configuration of a repeated interior endpoint and two separated simple boundary endpoints. -/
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
    let L := fun r : ℕ => n.factorization r = 1 ∧ Even ((F r).factorization 2)
    let R := fun x y : ℕ => E x y ∧ ¬ L y
    let C := n.primeFactors.filter (fun x => Relation.ReflTransGen R 2 x)
    (∃ t ∈ S, t ∈ C ∧ 3 ≤ n.factorization t ∧ Odd (n.factorization t) ∧ Even ((F t).factorization 2)) →
    (∃ p ∈ S, p%3=2 ∧ p^4 ∣ n ∧ 2 ≤ (C.filter (fun x => Odd ((F x).factorization p))).card ∧
      ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, L r ∧ L s ∧
        Odd ((F r).factorization p) ∧ Odd ((F s).factorization p) ∧ r + 12*p ≤ s) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge
  dsimp only
  intro endpoint
  rcases (boundary_iff hn hs h3 hsize even).mp endpoint with escape | ⟨inside,paired⟩
  · exact (ha n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge escape).trans
      (le_max_left _ _)
  · exact (hb n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge inside paired).trans
      (le_max_right _ _)

/-- The original bound supplies both new bounds with exactly the same constant. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,hA⟩ := h
  constructor
  · refine ⟨A, ?_⟩
    intro n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge
    dsimp only
    intro escape
    exact hA n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge
      ((boundary_iff hn hs h3 hsize even).mpr (Or.inl escape))
  · refine ⟨A, ?_⟩
    intro n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge
    dsimp only
    intro inside paired
    exact hA n hn S hs hc hfail h3 hsize simple even seed count supply h32 h641 hlarge
      ((boundary_iff hn hs h3 hsize even).mpr (Or.inr ⟨inside,paired⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
