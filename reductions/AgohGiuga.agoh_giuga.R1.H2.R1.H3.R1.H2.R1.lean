import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Reciprocity split for the combined Korselt and Giuga conditions

The quadratic reciprocity argument and its finite product lemmas are adapted from
Tyler B. Hughes, `Giuga/CeilingAndRules.lean` in
https://github.com/mathdiscoveries/giuga-conjecture-counterexample/tree/8a31cc6c0ceb3b84a762ee1efd68b8551f4ce2a9.
The adapted material is copyright (c) 2026 Tyler B. Hughes, under Apache 2.0.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1

open scoped BigOperators

private theorem prod_offDiag_eq_prod_lt {α : Type*} [CommMonoid α] (P : Finset ℕ) (f : ℕ → ℕ → α) :
    (∏ p ∈ P, ∏ q ∈ P.erase p, f p q) =
      ∏ x ∈ (P ×ˢ P).filter (fun x => x.1 < x.2), (f x.1 x.2 * f x.2 x.1) := by
  have h1 : (∏ p ∈ P, ∏ q ∈ P.erase p, f p q) =
      ∏ x ∈ (P ×ˢ P).filter (fun x => x.1 ≠ x.2), f x.1 x.2 := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter]
    have hfilt : P.erase p = P.filter (fun a => p ≠ a) := by
      ext a
      simp [Finset.mem_erase, ne_comm, and_comm]
    exact Finset.prod_congr hfilt (fun _ _ => rfl)
  rw [h1]
  set A := (P ×ˢ P).filter (fun x => x.1 < x.2)
  set B := (P ×ˢ P).filter (fun x => x.2 < x.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1' : x.1 < x.2 := (Finset.mem_filter.mp hxA).2
    have h2' : x.2 < x.1 := (Finset.mem_filter.mp hxB).2
    omega
  have hunion : A ∪ B = (P ×ˢ P).filter (fun x => x.1 ≠ x.2) := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [A, B, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
  · intro x₁ _ x₂ _ h
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · intro y hy
    refine ⟨(y.2, y.1), ?_, rfl⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_product] at hy ⊢
    exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  · intro _ _; rfl

/-- Helper: cardinality of `{(p, q) ∈ S ×ˢ S | p < q}` equals `S.card * (S.card - 1) / 2`. -/
private theorem card_filter_lt_prod (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun x => x.1 < x.2)).card = S.card * (S.card - 1) / 2 := by
  set A := (S ×ˢ S).filter (fun x => x.1 < x.2)
  set B := (S ×ˢ S).filter (fun x => x.2 < x.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 : x.1 < x.2 := (Finset.mem_filter.mp hxA).2
    have h2 : x.2 < x.1 := (Finset.mem_filter.mp hxB).2
    omega
  have hunion : A ∪ B = S.offDiag := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hgt⟩) <;> exact ⟨ha, hb, by omega⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x₁ _ x₂ _ h
      ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · intro y hy
      refine ⟨(y.2, y.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  have hsum : A.card + B.card = S.card * S.card - S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card]
  have h2A : 2 * A.card = S.card * (S.card - 1) := by
    rw [Nat.mul_sub_one]
    omega
  omega



private theorem quotient_eq_prod_erase {n p : ℕ} (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) :
    n / p = ∏ q ∈ n.primeFactors.erase p, q := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [← Finset.mul_prod_erase _ _ hp] at hprod
  exact Nat.eq_of_mul_eq_mul_left hprime.pos
    ((Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).trans hprod.symm)

private theorem count_three_mod_four {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hgiuga : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
      (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1 := by
  have hpos : 0 < n := hn.pos

  set P := n.primeFactors
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hP_odd : ∀ p ∈ P, Odd p := fun p hp => Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)
  have hP_ne2 : ∀ p ∈ P, p ≠ 2 := fun p hp => by
    rcases hP_odd p hp with ⟨k, hk⟩; omega
  let leg : ℕ → ℕ → ℤ := fun p q =>
    if h : Nat.Prime p then @legendreSym p ⟨h⟩ (q : ℤ) else 0
  have hleg_def : ∀ p q, (hp : Nat.Prime p) → leg p q = @legendreSym p ⟨hp⟩ (q : ℤ) := by
    intro p q hp
    simp only [leg, hp, ↓reduceDIte]
  have hleg_one : ∀ p ∈ P, ∏ q ∈ P.erase p, leg p q = 1 := by
    intro p hp
    have hpr : Nat.Prime p := hP_prime p hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpr⟩
    have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hpr.pos
    have hmod1 : (((n / p : ℕ) : ℤ) : ZMod p) = 1 := by
      have hz : ((n / p - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (hgiuga p hp)
      rw [Nat.cast_sub hq_pos, Nat.cast_one, sub_eq_zero] at hz
      rw [Int.cast_natCast, hz]
    have hleg : legendreSym p ((n / p : ℕ) : ℤ) = 1 := by
      rw [legendreSym.eq_one_iff]
      · refine ⟨1, ?_⟩
        rw [one_mul, hmod1]
      · rw [hmod1]
        exact one_ne_zero
    rw [quotient_eq_prod_erase hsq hp, Nat.cast_prod] at hleg
    have hprod_hom :
        legendreSym p (∏ q ∈ P.erase p, (q : ℤ)) =
          ∏ q ∈ P.erase p, legendreSym p (q : ℤ) :=
      map_prod (legendreSym.hom p) (f := fun q : ℕ => (q : ℤ)) (s := P.erase p)
    rw [hprod_hom] at hleg
    calc
      ∏ q ∈ P.erase p, leg p q
          = ∏ q ∈ P.erase p, legendreSym p (q : ℤ) :=
            Finset.prod_congr rfl fun q _ => hleg_def p q hpr
      _ = 1 := hleg
  have hdouble : (∏ p ∈ P, ∏ q ∈ P.erase p, leg p q) = 1 := by
    rw [Finset.prod_congr rfl hleg_one, Finset.prod_const_one]
  rw [prod_offDiag_eq_prod_lt] at hdouble
  have hqr : ∀ x ∈ (P ×ˢ P).filter (fun x => x.1 < x.2),
      leg x.1 x.2 * leg x.2 x.1 =
        if x.1 % 4 = 3 ∧ x.2 % 4 = 3 then (-1 : ℤ) else 1 := by
    intro ⟨p, q⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hp, hq⟩, hlt⟩
    have hpr : Nat.Prime p := hP_prime p hp
    have hqr' : Nat.Prime q := hP_prime q hq
    have : Fact p.Prime := ⟨hpr⟩
    have : Fact q.Prime := ⟨hqr'⟩
    have hp2 : p ≠ 2 := hP_ne2 p hp
    have hq2 : q ≠ 2 := hP_ne2 q hq
    rw [hleg_def p q hpr, hleg_def q p hqr']
    rw [mul_comm, legendreSym.quadratic_reciprocity hp2 hq2 (ne_of_lt hlt)]
    have hp_odd : Odd p := hP_odd p hp
    have hq_odd : Odd q := hP_odd q hq
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨t, rfl⟩; omega
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq_odd with ⟨t, rfl⟩; omega
    split_ifs with h33
    · have hodd_prod : Odd (p / 2 * (q / 2)) := by
        have h1 : Odd (p / 2) := Nat.odd_iff.mpr (by omega)
        have h2 : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
        exact h1.mul h2
      exact hodd_prod.neg_one_pow
    · have heven_prod : Even (p / 2 * (q / 2)) := by
        rcases hp4 with hp1 | hp3
        · have h1 : Even (p / 2) := Nat.even_iff.mpr (by omega)
          exact h1.mul_right _
        · have hq1 : q % 4 = 1 := by
            rcases hq4 with h | h
            · exact h
            · exfalso; exact h33 ⟨hp3, h⟩
          have h2 : Even (q / 2) := Nat.even_iff.mpr (by omega)
          exact h2.mul_left _
      exact heven_prod.neg_one_pow
  rw [Finset.prod_congr rfl hqr] at hdouble
  set P₃ := P.filter (fun p => p % 4 = 3)
  have hfilt_eq :
      ((P ×ˢ P).filter (fun x => x.1 < x.2)).filter (fun x => x.1 % 4 = 3 ∧ x.2 % 4 = 3) =
        (P₃ ×ˢ P₃).filter (fun x => x.1 < x.2) := by
    ext ⟨a, b⟩
    simp only [P₃, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt_eq,
    card_filter_lt_prod] at hdouble
  set k := P₃.card
  have heven : Even (k * (k - 1) / 2) := by
    by_contra hnot
    have hodd_k : Odd (k * (k - 1) / 2) := Nat.not_even_iff_odd.mp hnot
    rw [hodd_k.neg_one_pow] at hdouble
    omega

  have hproduct : k * (k - 1) % 4 = 0 := by
    have hkeven : k * (k - 1) % 2 = 0 := by
      rw [Nat.mul_mod]
      by_cases hk : k % 2 = 0
      · simp [hk]
      · have hpred : (k - 1) % 2 = 0 := by omega
        simp [hpred]
    obtain ⟨t, ht⟩ := heven
    omega
  by_contra! hexcluded
  rw [Nat.mul_mod] at hproduct
  have hcases : k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with htwo | hthree
  · have hpred : (k - 1) % 4 = 1 := by omega
    simp [htwo, hpred] at hproduct
  · have hpred : (k - 1) % 4 = 2 := by omega
    simp [hthree, hpred] at hproduct

private theorem numerator_eq_mul_add_one {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    (hcard : 3 ≤ n.primeFactors.card) (hgiuga : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    ∃ k : ℕ, 0 < k ∧ ∑ p ∈ n.primeFactors, n / p = n * k + 1 := by
  have hqpos : ∀ p ∈ n.primeFactors, 1 ≤ n / p := fun p hp =>
    Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos
  have hsum : n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, n / p := by
    simpa using Finset.sum_le_sum hqpos
  let total := ∑ p ∈ n.primeFactors, n / p
  have hdiv : ∀ p ∈ n.primeFactors, p ∣ total - 1 := by
    intro p hp
    have hsplit : total - 1 = n / p - 1 + ∑ q ∈ n.primeFactors.erase p, n / q := by
      have h := Finset.add_sum_erase n.primeFactors (fun q => n / q) hp
      have hp_pos := hqpos p hp
      dsimp [total]
      omega
    rw [hsplit]
    refine dvd_add (hgiuga p hp) (Finset.dvd_sum fun q hq => ?_)
    rw [quotient_eq_prod_erase hsq (Finset.mem_of_mem_erase hq)]
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩)
  change n.primeFactors.card ≤ total at hsum
  have hdiv_n : n ∣ total - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff (by omega)]
    exact fun p hp => Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, hdiv p hp, by omega⟩
  obtain ⟨k, hk⟩ := hdiv_n
  have hkpos : 0 < k := by
    by_contra! hk_zero
    simp [Nat.eq_zero_of_le_zero hk_zero] at hk
    omega
  exact ⟨k, hkpos, by omega⟩

private theorem cast_eq_one_or_neg_one {p : ℕ} (hp : Odd p) :
    (p : ZMod 4) = if p % 4 = 3 then -1 else 1 := by
  have hodd := Nat.odd_iff.mp hp
  by_cases h : p % 4 = 3
  · rw [if_pos h, ← ZMod.natCast_mod p 4, h]
    decide
  · have hp1 : p % 4 = 1 := by omega
    rw [if_neg h, ← ZMod.natCast_mod p 4, hp1, Nat.cast_one]

private theorem mod_four_of_prime_factors {n : ℕ} (hn : Odd n) (hsq : Squarefree n) :
    (n : ZMod 4) = (-1 : ZMod 4) ^ (n.primeFactors.filter (fun p => p % 4 = 3)).card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [Nat.cast_prod, Finset.prod_congr rfl (fun p hp =>
    cast_eq_one_or_neg_one (Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp))),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem all_three_of_three {n : ℕ} (hn : Odd n) (hmod : n % 4 = 3)
    (hcombined : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) :
    ∀ p ∈ n.primeFactors, p % 4 = 3 := by
  intro p hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpodd := Nat.odd_iff.mp (Odd.of_dvd_nat hn hdvd)
  by_contra hp3
  have hp1 : p % 4 = 1 := by omega
  have hcofactor : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn.pos hdvd) hprime.pos
  have hfour : 4 ∣ n / p - 1 :=
    dvd_trans (dvd_trans (by omega : 4 ∣ p - 1) (dvd_mul_left _ _)) (hcombined p hp)
  have hcofactor_mod : n / p % 4 = 1 := by omega
  have hmul := congrArg (fun x : ℕ => x % 4) (Nat.mul_div_cancel' hdvd)
  rw [Nat.mul_mod, hp1, hcofactor_mod, hmod] at hmul
  omega

private theorem index_four_dvd {n k : ℕ} (hmod : n % 4 = 3)
    (hall : ∀ p ∈ n.primeFactors, p % 4 = 3) (hcard : n.primeFactors.card % 4 = 1)
    (hk : ∑ p ∈ n.primeFactors, n / p = n * k + 1) : 4 ∣ k := by
  have hnz : (n : ZMod 4) = -1 := by rw [← ZMod.natCast_mod n 4, hmod]; decide
  have hcofactor : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ZMod 4) = 1 := by
    intro p hp
    have hpz : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, hall p hp]; decide
    have h := congrArg (Nat.cast : ℕ → ZMod 4) (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp))
    push_cast at h
    rw [hnz, hpz, neg_one_mul, neg_inj] at h
    exact h
  have h := congrArg (Nat.cast : ℕ → ZMod 4) hk
  push_cast at h
  rw [Finset.sum_congr rfl hcofactor, Finset.sum_const, nsmul_one, hnz] at h
  have hc : (n.primeFactors.card : ZMod 4) = 1 := by rw [← ZMod.natCast_mod _ 4, hcard, Nat.cast_one]
  rw [hc, neg_one_mul] at h
  have hz : (k : ZMod 4) = 0 := by linear_combination h
  exact (ZMod.natCast_eq_zero_iff k 4).mp hz

/-- In the 1 mod 4 branch, the 3 mod 4 prime factors come in multiples of four. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    n % 4 = 1 → (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 → False

/-- In the 3 mod 4 branch, every prime factor is 3 mod 4 and the index is at least four. -/
def H2 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    n % 4 = 3 → (∀ p ∈ n.primeFactors, p % 4 = 3) → n.primeFactors.card % 4 = 1 →
    0 < k → 4 ∣ k → ∑ p ∈ n.primeFactors, n / p = n * k + 1 → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hn hsq hcard hcombined
  have hgiuga : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 :=
    fun p hp => dvd_trans (dvd_mul_right p (p - 1)) (hcombined p hp)
  have hcount := count_three_mod_four hn hsq hgiuga
  have hprod := mod_four_of_prime_factors hn hsq
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn; omega
  rcases hcases with hmod | hmod
  · apply h1 n hn hsq hcard hcombined hmod
    rcases hcount with hzero | hone
    · exact hzero
    have hpodd : Odd (n.primeFactors.filter (fun p => p % 4 = 3)).card :=
      Nat.odd_iff.mpr (by omega)
    rw [hpodd.neg_one_pow, ← ZMod.natCast_mod n 4, hmod] at hprod
    exact ((by decide : (1 : ZMod 4) ≠ -1) hprod).elim
  · have hall := all_three_of_three hn hmod hcombined
    have hfilter : n.primeFactors.filter (fun p => p % 4 = 3) = n.primeFactors :=
      Finset.filter_true_of_mem hall
    rw [hfilter] at hcount hprod
    have hcard1 : n.primeFactors.card % 4 = 1 := by
      rcases hcount with hzero | hone
      · have hpeven : Even n.primeFactors.card := Nat.even_iff.mpr (by omega)
        rw [hpeven.neg_one_pow, ← ZMod.natCast_mod n 4, hmod] at hprod
        exact ((by decide : (3 : ZMod 4) ≠ 1) hprod).elim
      · exact hone
    obtain ⟨k, hkpos, hk⟩ := numerator_eq_mul_add_one hn.pos hsq hcard hgiuga
    exact h2 n k hn hsq hcard hcombined hmod hall hcard1 hkpos
      (index_four_dvd hmod hall hcard1 hk) hk

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1
