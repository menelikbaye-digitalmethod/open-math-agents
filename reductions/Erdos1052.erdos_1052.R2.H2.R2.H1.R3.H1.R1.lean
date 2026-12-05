import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
import Mathlib

/-! STATUS: PARTIAL

For a fixed odd core c and an odd exponent a satisfying the simple-prime
balance, the number of squarefree divisors of a is at most 1+w(c), where
w counts odd prime factors equal to 3, equal to 2 modulo 3, or equal to
3 modulo 8, with multiplicity. This allows the bounds on a pair of seed
primes to depend on the exact number of prime divisors of a. The common-order
case places both primes among the primitive divisors at the same order,
while distinct orders put them at different orders.

VestigeClub's PR 41797 supplies the cyclotomic residue argument for the
special core 3¹¹. Retaining multiplicities allows repeated prime factors
in different cyclotomic values. The marked multiplicative test originates
in Pixelstorm44's PR 40982.
-/

-- Credit: @Mapika
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1

open Finset Polynomial
open scoped BigOperators Polynomial

private theorem source_mod_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  have hne : p ≠ 2 := by
    rintro rfl
    rw [hk,pow_succ] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p)^a+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*hz

private lemma expand_eval {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {R : Type*} [CommRing R] (x : R) :
    (cyclotomic (d * p) R).eval x * (cyclotomic d R).eval x =
      (cyclotomic d R).eval (x ^ p) := by
  have h := congrArg (Polynomial.eval x)
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd R)
  simpa only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul] using h.symm

private lemma neg_two_pow_eight {p : ℕ} (hp : 3 ≤ p) : (-2 : ZMod 8) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private lemma piece_cast {d k : ℕ} (hd : 2 < d) :
    (((cyclotomic d ℤ).eval (-2)).natAbs : ZMod k) = (cyclotomic d (ZMod k)).eval (-2) := by
  have hp := (cyclotomic_pos hd (-2 : ℤ)).le
  have hc : ((((cyclotomic d ℤ).eval (-2)).natAbs : ℕ) : ℤ) = (cyclotomic d ℤ).eval (-2) := by
    rw [Int.natCast_natAbs, abs_of_nonneg hp]
  have h := eval_intCast_map (Int.castRingHom (ZMod k)) (cyclotomic d ℤ) (-2)
  have hcast := congrArg (Int.castRingHom (ZMod k)) hc
  calc
    _ = (Int.castRingHom (ZMod k)) ((cyclotomic d ℤ).eval (-2)) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using hcast
    _ = _ := by
      simpa only [map_cyclotomic, Int.cast_neg, Int.cast_ofNat, Int.coe_castRingHom] using h.symm

private lemma prime_dvd_product_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih =>
    have hq' := hS q (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (by simp [hr])
    rw [Finset.prod_insert hq, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq',
      ih hS', Finset.mem_insert]

private lemma abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ p ∈ S, (f p).natAbs) = (∏ p ∈ S, f p).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, ih]

private lemma product_pieces {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) = 2 ^ a + 1 := by
  have hpoly := prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ
  have hv := congrArg (Polynomial.eval (-2 : ℤ)) hpoly
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hv
  calc
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) =
        (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval (-2)).natAbs := abs_prod _ _
    _ = ((-2 : ℤ) ^ a - 1).natAbs := congrArg Int.natAbs hv
    _ = 2 ^ a + 1 := by
      rw [ha.neg_pow]
      have hneg : -(2 : ℤ)^a - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private lemma product_index_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    have hprime := hS p hp
    exact (prime_dvd_product_iff hprime T hT).mp
      (he ▸ (prime_dvd_product_iff hprime S hS).mpr hp)
  · intro hp
    have hprime := hT p hp
    exact (prime_dvd_product_iff hprime S hS).mp
      (he.symm ▸ (prime_dvd_product_iff hprime T hT).mpr hp)


private lemma list_prod_one_mod (L : List ℕ) (hL : ∀ p ∈ L, p % 8 = 1) :
    L.prod % 8 = 1 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have hp := hL p (by simp)
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.mul_mod, hp, ht]

private theorem numerator_factor {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2^a + 1 ∣ ∏ q ∈ (2^a*c).primeFactors, (1 + q^(2^a*c).factorization q) := by
  have hc0 := hc.pos.ne'
  have hpow : (2:ℕ)^a ≠ 0 := by positivity
  have h2c : ¬ 2 ∣ c := by
    obtain ⟨j,hj⟩ := hc
    omega
  have hv : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2c,
      add_zero]
  have hm : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c, mul_ne_zero hpow hc0⟩
  simpa [hv, Nat.add_comm] using Finset.dvd_prod_of_mem
    (fun q : ℕ => 1+q^(2^a*c).factorization q) hm

/-- Every squarefree divisor of an odd exponent gives a cyclotomic factor that
is three modulo eight. This includes the empty product, whose factor is 3. -/
private theorem piece_mod_eight (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    ((cyclotomic (∏ p ∈ T, p) ℤ).eval (-2)).natAbs % 8 = 3 := by
  classical
  by_cases h0 : T = ∅
  · subst T
    norm_num [cyclotomic_one]
  have aux (U : Finset ℕ) (ne : U.Nonempty) (hU : ∀ q ∈ U, q.Prime ∧ 3 ≤ q) :
      2 < ∏ q ∈ U, q ∧ (cyclotomic (∏ q ∈ U, q) (ZMod 8)).eval (-2) = 3 := by
    induction U using Finset.induction_on with
    | empty => simp at ne
    | @insert p S hps ih =>
      obtain ⟨hp,h3⟩ := hU p (by simp)
      have hs : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hU q (by simp [hq])
      rw [Finset.prod_insert hps]
      by_cases empty : S = ∅
      · subst S
        simp only [Finset.prod_empty, mul_one]
        refine ⟨h3,?_⟩
        have hh := expand_eval hp hp.not_dvd_one (-2 : ZMod 8)
        rw [one_mul,neg_two_pow_eight h3,cyclotomic_one,eval_sub,eval_X,eval_one,eval_sub,eval_X,eval_one] at hh
        have h' : (cyclotomic p (ZMod 8)).eval (-2) * (-3) = -1 := by
          simpa only [show (-2 : ZMod 8) - 1 = -3 by decide, zero_sub] using hh
        calc (cyclotomic p (ZMod 8)).eval (-2) =
                 (cyclotomic p (ZMod 8)).eval (-2) * ((-3)*(-3)) := by
                   rw [show (-3 : ZMod 8)*(-3) = 1 by decide,mul_one]
             _ = 3 := by rw [← mul_assoc,h']; decide
      · obtain ⟨hd, hv⟩ := ih (Finset.nonempty_iff_ne_empty.mpr empty) hs
        let d := ∏ q ∈ S, q
        have hpd : ¬p ∣ d := fun h => hps ((prime_dvd_product_iff hp S (fun q hq => (hs q hq).1)).mp h)
        have hh := expand_eval hp hpd (-2 : ZMod 8)
        change (cyclotomic d (ZMod 8)).eval (-2) = 3 at hv
        rw [neg_two_pow_eight h3,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (show 1 < d by omega),hv] at hh
        rw [Nat.mul_comm p]
        exact ⟨hd.trans_le (Nat.le_mul_of_pos_right _ hp.pos),by
          change (cyclotomic (d*p) (ZMod 8)).eval (-2) = 3
          calc _ = (cyclotomic (d*p) (ZMod 8)).eval (-2) * (3*3) := by rw [show (3 : ZMod 8)*3=1 by decide,mul_one]
               _ = 3 := by rw [← mul_assoc,hh,one_mul]⟩
  obtain ⟨hd,hv⟩ := aux T (Finset.nonempty_iff_ne_empty.mpr h0) hT
  have h := (piece_cast (k:=8) hd).trans hv
  simpa only [ZMod.val_natCast,show (3 : ZMod 8).val = 3 by decide] using congrArg ZMod.val h

/-- Each prime base in the exponent doubles the minimum number of marked
prime factors in the seed. Multiplicities include collisions between layers. -/
theorem squarefree_divisor_budget {a c u : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (seed : 2^a+1 ∣ u)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p) :
    2 ^ a.primeFactors.card ≤ 1 +
      (c.primeFactorsList.filter (fun p => decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3)))).length := by
  classical
  let mark (p : ℕ) : Bool := decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3))
  let w (n : ℕ) := (n.primeFactorsList.filter mark).length
  have wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa [w,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter mark).length_eq
  have wprod {ι : Type} (F : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ F, f x ≠ 0) :
      w (∏ x ∈ F, f x) = ∑ x ∈ F, w (f x) := by
    induction F using Finset.induction_on with
    | empty => simp [w]
    | @insert x F hx ih =>
      have hF : ∀ y ∈ F, f y ≠ 0 := fun y hy => h y (by simp [hy])
      rw [Finset.prod_insert hx,Finset.sum_insert hx,wmul (h x (by simp)) (Finset.prod_ne_zero_iff.mpr hF),ih hF]
  have wdiv {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) : w x ≤ w y := by
    obtain ⟨z,rfl⟩ := h
    rw [wmul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
    omega
  have wprime {p : ℕ} (hp : p.Prime) : w p = if mark p then 1 else 0 := by
    simp [w,Nat.primeFactorsList_prime hp]
    split <;> simp_all
  have wtwo : w 2 = 0 := by rw [wprime Nat.prime_two]; decide
  have wthree : w 3 = 1 := by rw [wprime Nat.prime_three]; decide
  have wpow (t : ℕ) : w (2^t) = 0 := by
    induction t with
    | zero => simp [w]
    | succ t ih => rw [pow_succ,wmul (by positivity) (by decide),ih,wtwo,zero_add]
  have any_mark {m : ℕ} (hm : m ≠ 0) (h : ∀ p ∈ m.primeFactorsList, p % 8 = 1 ∨ mark p)
      (res : m % 8 ≠ 1) : 0 < w m := by
    by_contra! empty
    have e : m.primeFactorsList.filter mark = [] := List.length_eq_zero_iff.mp (by simpa [w] using empty)
    have all : ∀ p ∈ m.primeFactorsList, p%8=1 := by
      intro p hp
      apply (h p hp).resolve_right
      intro hm
      have mem := List.mem_filter.mpr (show p ∈ m.primeFactorsList ∧ mark p from ⟨hp,hm⟩)
      simp [e] at mem
    apply res
    simpa only [Nat.prod_primeFactorsList hm] using list_prod_one_mod _ all
  have odd_mark {m : ℕ} (ho : Odd m) (hmod : m%3=2) : 0 < w m := by
    by_contra! empty
    have e : m.primeFactorsList.filter mark = [] := List.length_eq_zero_iff.mp (by simpa [w] using empty)
    have all : ∀ p ∈ m.primeFactorsList, p%3=1 := by
      intro p hp
      by_contra bad
      have pne : p ≠ 2 := by
        rintro rfl
        have h := Nat.dvd_of_mem_primeFactorsList hp
        obtain ⟨j,hj⟩ := ho
        omega
      have hin : p ∈ m.primeFactorsList.filter mark := List.mem_filter.mpr ⟨hp,by simp [mark,pne,bad]⟩
      simp [e] at hin
    have res (L : List ℕ) (hL : ∀ p ∈ L, p%3=1) : L.prod%3=1 := by
      induction L with
      | nil => decide
      | cons p L ih =>
        rw [List.prod_cons,Nat.mul_mod,hL p (by simp),ih (fun q hq => hL q (by simp [hq]))]
    have h := res _ all
    rw [Nat.prod_primeFactorsList ho.pos.ne'] at h
    omega
  have step (p : ℕ) (hp : p.Prime) (hl : 3 ≤ p) :
      w p ≤ (if p=3 then 1 else 0) + w (1+p) := by
    by_cases he : p=3
    · subst p
      simp [wthree]
    rw [if_neg he,zero_add,wprime hp]
    split_ifs with hm
    · have hcut : p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8=3) := of_decide_eq_true hm
      by_cases hr : p%3=1
      · have h8 := hcut.2.resolve_left (by simpa using hr)
        let z := (1+p)/4
        have eq : 1+p = 4*z := by dsimp [z]; omega
        have odd : Odd z := by apply Nat.odd_iff.mpr; dsimp [z]; omega
        have pos := odd_mark odd (by omega)
        exact pos.trans_le (wdiv (show z ∣ 1+p from ⟨4,by omega⟩) (by omega))
      · have nz : p%3 ≠ 0 := fun hz => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
        have h := wdiv (show 3 ∣ 1+p by omega) (by omega)
        rwa [wthree] at h
    · omega
  have nums (p : ℕ) (hp : p ∈ S) : p ≠ 0 := (hS p hp).1.ne_zero
  have sh (p : ℕ) (_ : p ∈ S) : 1+p ≠ 0 := by omega
  have hu : u ≠ 0 := by
    intro h
    simp [h,Finset.prod_ne_zero_iff.mpr nums, hc.pos.ne'] at balance
  have hc0 := hc.pos.ne'
  have eq := congrArg w balance
  rw [wmul hu (Finset.prod_ne_zero_iff.mpr sh),wprod _ _ sh,
    wmul (by positivity : 2*(2^a*c) ≠ 0) (Finset.prod_ne_zero_iff.mpr nums),wprod _ _ nums,
    wmul (by decide) (by positivity),wtwo,wmul (by positivity) hc.pos.ne',wpow,zero_add,zero_add] at eq
  have order := Finset.sum_le_sum (fun p hp => step p (hS p hp).1 (hS p hp).2)
  rw [Finset.sum_add_distrib] at order
  have once : (∑ p ∈ S, if p=3 then 1 else 0 : ℕ) ≤ 1 := by simp; split <;> omega
  have high := wdiv seed hu
  have cap : w (2^a+1) ≤ 1+w c := by omega
  apply le_trans _ cap
  let g (T : Finset ℕ) := ∏ p ∈ T, p
  let D := a.primeFactors.powerset
  let part (d : ℕ) := ((cyclotomic d ℤ).eval (-2)).natAbs
  have hprime : ∀ p ∈ a.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have np : p ≠ 2 := by rintro rfl; obtain ⟨j,hj⟩ := ha; omega
    exact ⟨pr,by have := pr.two_le; omega⟩
  have hinj : Set.InjOn g (D : Set (Finset ℕ)) := by
    intro T hT U hU he
    exact product_index_injective (fun p h => (hprime p (Finset.mem_powerset.mp hT h)).1)
      (fun p h => (hprime p (Finset.mem_powerset.mp hU h)).1) he
  have index (T : Finset ℕ) (hT : T ∈ D) : g T ∈ a.divisors := by
    exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset T a.primeFactors id
      (Finset.mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩
  have allpieces (d : ℕ) (hd : d ∈ a.divisors) : part d ∣ 2^a+1 := by
    rw [← product_pieces ha]
    exact Finset.dvd_prod_of_mem part hd
  have nzpiece (d : ℕ) (hd : d ∈ a.divisors) : part d ≠ 0 := by
    intro h
    have hm := allpieces d hd
    simp [h] at hm
  have charge (T : Finset ℕ) (hT : T ∈ D) : 1 ≤ w (part (g T)) := by
    have m8 := piece_mod_eight T (fun p hp => hprime p (Finset.mem_powerset.mp hT hp))
    apply any_mark (nzpiece _ (index T hT)) _ (by change part (g T)%8 = 3 at m8; omega)
    intro p h
    have hp := Nat.prime_of_mem_primeFactorsList h
    have hd := (Nat.dvd_of_mem_primeFactorsList h).trans (allpieces _ (index T hT))
    rcases source_mod_eight (Nat.odd_iff.mp ha) hp hd with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (by simp [mark,h3, show p ≠ 2 by omega])
  have sub : D.image g ⊆ a.divisors := by
    rintro d hd
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hd
    exact index T hT
  calc 2 ^ a.primeFactors.card = ∑ T ∈ D, 1 := by simp [D]
       _ ≤ ∑ T ∈ D, w (part (g T)) := Finset.sum_le_sum charge
       _ = ∑ d ∈ D.image g, w (part d) := (Finset.sum_image (f := fun d => w (part d)) hinj).symm
       _ ≤ ∑ d ∈ a.divisors, w (part d) := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
       _ = w (2^a+1) := by rw [← wprod _ _ nzpiece]; exact congrArg w (product_pieces ha)
/-- Common multiplicative order, with the bound allowed to depend on the number of exponent bases. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ m : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 → a.primeFactors.card = m →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      orderOf (2 : ZMod p) = orderOf (2 : ZMod r) → min p r ≤ B

/-- Distinct multiplicative orders, with the same nonuniform dependence on the number of bases. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ m : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 → a.primeFactors.card = m →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      orderOf (2 : ZMod p) ≠ orderOf (2 : ZMod r) → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H1 := by
  classical
  intro same different c hc hpower
  choose B hB using same c hc hpower
  choose C hC using different c hc hpower
  let K := 1 + (c.primeFactorsList.filter
    (fun p => decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3)))).length
  refine ⟨∑ m ∈ range (K+1), max (B m) (C m), ?_⟩
  intro a S b u ha hcard hrange hs heq odd p r hp hr hd hps hrs hne
  let m := a.primeFactors.card
  have hpos : 0 < a := by omega
  have cap : 2^m ≤ K := squarefree_divisor_budget (Nat.odd_iff.mpr odd) hc
    (fun q hq => ⟨(hs q hq).1, (Finset.mem_Icc.mp (hrange hq)).1⟩)
    (numerator_factor hpos hc) heq
  have lepow (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      have hn : 0 < 2^j := by positivity
      omega
  have mem : m ∈ range (K+1) := mem_range.mpr (by have := lepow m; omega)
  apply le_trans _ (Finset.single_le_sum (f := fun j => max (B j) (C j)) (fun _ _ => Nat.zero_le _) mem)
  by_cases eq : orderOf (2 : ZMod p) = orderOf (2 : ZMod r)
  · exact (hB m a S ha hcard hrange hs heq odd rfl p r hp hr hd hps hrs hne eq).trans (le_max_left _ _)
  · exact (hC m a S ha hcard hrange hs heq odd rfl p r hp hr hd hps hrs hne eq).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1
