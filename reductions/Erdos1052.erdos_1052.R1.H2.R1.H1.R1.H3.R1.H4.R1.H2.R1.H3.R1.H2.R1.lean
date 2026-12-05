import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-!
The prescribed residue forces at least 5542 units of 17-adic valuation
in the unitary divisor product. Up to 36 simple and 36 repeated suppliers
give at most 73 suppliers including 2. If each exponent contributes at most
37 units and each factor q^16-1 contributes at most 38, their sum is at most
5475. Consequently 37 distinct suppliers of one type must occur, or a
supplier exponent is divisible by 17^38, or an exceptional prime satisfies
the Fermat congruence modulo 17^39. The five distinguished primes are excluded
from the last case. The incidence bound works for arbitrary valuation caps.

The general odd-prime LTE and exact product identity used below are due to
@Pixelstorm44's Fermat-valuation method and the merged reduction #47765 by
@futurum-dev. CataP97's parent supplies the cross-congruence at 354689.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

open Finset
open Classical

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)).card) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, q ∉ ({2,5,17,29,354689} : Finset ℕ) ∧ 17 ∣ 1+q^n.factorization q ∧ 17^39 ∣ q^16-1) → padicValNat 2 n ≤ A

theorem shift_valuation {r p a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp : 1 < p)
    (ha : a ≠ 0) (hd : r ∣ 1+p^a) :
    (1+p^a).factorization r = a.factorization r + (p^(r-1)-1).factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have oddr := hr.odd_of_ne_two hr2
  have rpos := hr.two_le
  let t := (r-1)/2
  have ht : 2*t = r-1 := by dsimp [t]; have := Nat.odd_iff.mp oddr; omega
  have ht0 : 0 < t := by omega
  have htr : t < r := by dsimp [t]; omega
  have htval : t.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ht0 htr)
  let u := p^a
  have hu : 1 < u := one_lt_pow₀ hp ha
  have hrU : ¬r ∣ u := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_left h).mpr hd)
  have hrP : ¬r ∣ p := fun h => hrU (dvd_pow h ha)
  have hU2 : 1 < u^2 := one_lt_pow₀ hu (by decide)
  have hr1 : 0 < r-1 := by omega
  have hV : 1 < p^(r-1) := one_lt_pow₀ hp hr1.ne'
  have hVd : r ∣ p^(r-1)-1 := by
    have hcast : (p : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff p r).mp hrP
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub hV.le,ZMod.pow_card_sub_one_eq_one hcast]
    ring
  have huplus : r ∣ u+1 := by simpa [u,Nat.add_comm] using hd
  have hminus : ¬r ∣ u-1 := by
    intro hh
    have h2 : r ∣ 2 := by
      have ht' : (u-1)+2=u+1 := by omega
      exact (Nat.dvd_add_iff_right hh).mpr (ht' ▸ huplus)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have split : u^2-1 = (u-1)*(u+1) := by
    have e : u = u-1+1 := by omega
    calc u^2-1 = (u-1+1)^2-1 := by rw [← e]
         _ = (u-1)*(u+1) := by nth_rw 3 [e]; ring_nf; omega
  have hUd : r ∣ u^2-1 := split ▸ huplus.mul_left _
  have hfac : (u^2-1).factorization r=(u+1).factorization r := by
    rw [split,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hminus,zero_add]
  have liftA := padicValNat.pow_sub_pow oddr (y := 1) hU2 hUd (fun h => hrU (hr.dvd_of_dvd_pow h)) ht0.ne'
  have liftB := padicValNat.pow_sub_pow oddr (y := 1) hV hVd (fun h => hrP (hr.dvd_of_dvd_pow h)) ha
  simp only [one_pow] at liftA liftB
  simp only [← Nat.factorization_def _ hr] at liftA liftB
  have same : (u^2)^t=(p^(r-1))^a := by
    dsimp [u]
    rw [← pow_mul,ht, ← pow_mul,← pow_mul,Nat.mul_comm a]
  rw [same,htval,hfac,add_zero] at liftA
  rw [liftB] at liftA
  simpa only [u,Nat.add_comm] using liftA.symm

theorem source_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r≠2) :
    n.factorization r = ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      ((n.factorization p).factorization r + (p^(r-1)-1).factorization r) := by
  have h := congrArg (fun m : ℕ => m.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod_apply (fun (p : ℕ) (_ : p ∈ n.primeFactors) => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)),zero_add] at h
  rw [← h,Finset.sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with hdiv
  · have pr := Nat.prime_of_mem_primeFactors hp
    exact shift_valuation hr hr2 pr.one_lt (pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)).ne' hdiv
  · exact Nat.factorization_eq_zero_of_not_dvd hdiv

/-- A simple supplier must be an odd prime congruent to 1 modulo 3 and to
-1 modulo 17, placing it in a single progression modulo 102. -/
private theorem simple_progression {n q : ℕ} (hq : q ∈ n.primeFactors) (ne : q ≠ 2)
    (e : n.factorization q = 1) (h3 : q%3=1) (hd : 17 ∣ 1+q^n.factorization q) :
    q%102=67 := by
  have odd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two ne)
  rw [e,pow_one] at hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  omega

/-- The exact valuation is bounded by the number of possible suppliers
times the sum of the exponent and Fermat valuation caps. -/
theorem incidence_bound {n E F : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (ex : ∀ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q → (n.factorization q).factorization 17 ≤ E)
    (fe : ∀ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q → (q^16-1).factorization 17 ≤ F) :
    n.factorization 17 ≤
      (1+(n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card+
        (S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)).card)*(E+F) := by
  classical
  let T := n.primeFactors.filter (fun q => 17 ∣ 1+q^n.factorization q)
  let U := n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)
  let V := S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)
  have sub : T ⊆ ({2} ∪ U) ∪ V := by
    intro q hq
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
    by_cases binary : q=2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [binary]))
    by_cases e : n.factorization q = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hm,e,simple_progression hm binary e (simple q hm binary e) hd⟩))
    have pr := Nat.prime_of_mem_primeFactors hm
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have mem := (hS q).mpr ⟨pr,binary,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have self : q ≠ 17 := by
      rintro rfl
      have dd := dvd_pow_self 17 pos.ne'
      exact (by decide : ¬17 ∣ 1) ((Nat.dvd_add_iff_left dd).mpr hd)
    have other : q ≠ 354689 := by
      rintro rfl
      exact Erdos1052Seed17Pair.no_seventeen_from_354689 _ hd
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,self,other,hd⟩)
  have card : T.card ≤ 1+U.card+V.card := by
    calc T.card ≤ _ := Finset.card_le_card sub
         _ ≤ _ := Finset.card_union_le _ _
         _ ≤ ({2}:Finset ℕ).card+U.card+V.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
         _ = _ := by simp
  have value := source_balance hn (by decide : Nat.Prime 17) (by decide)
  change n.factorization 17 = ∑ p ∈ T, ((n.factorization p).factorization 17+(p^16-1).factorization 17) at value
  calc n.factorization 17 = _ := value
       _ ≤ ∑ _p ∈ T, (E+F) := by
         apply Finset.sum_le_sum
         intro q hq
         obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
         exact Nat.add_le_add (ex q hm hd) (fe q hm hd)
       _ = T.card*(E+F) := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ card


theorem supply_alternatives {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (hmid : n.factorization 17 % 11084 = 5542) :
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) ∨
    (37 ≤ (S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)).card) ∨
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) ∨
    (∃ q ∈ n.primeFactors, q ∉ ({2,5,17,29,354689} : Finset ℕ) ∧ 17 ∣ 1+q^n.factorization q ∧ 17^39 ∣ q^16-1) := by
  classical
  by_contra! none
  obtain ⟨hs,hr,he,hf⟩ := none
  have P : Nat.Prime 17 := by decide
  have ex (q : ℕ) (hq : q ∈ n.primeFactors) (hd : 17 ∣ 1+q^n.factorization q) :
      (n.factorization q).factorization 17 ≤ 37 := by
    have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_contra! h
    exact he q hq hd ((P.pow_dvd_iff_le_factorization pos.ne').mpr (by omega))
  have fe (q : ℕ) (hq : q ∈ n.primeFactors) (hd : 17 ∣ 1+q^n.factorization q) :
      (q^16-1).factorization 17 ≤ 38 := by
    have pos : 1 < q^16 := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hq).one_lt (by decide)
    by_contra! h
    have large : 17^39 ∣ q^16-1 := (P.pow_dvd_iff_le_factorization (by omega : q^16-1 ≠ 0)).mpr (by omega)
    by_cases known : q ∈ ({2,5,17,29,354689} : Finset ℕ)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at known
      rcases known with rfl | rfl | rfl | rfl | rfl <;> norm_num at large
    · exact hf q hq known hd large
  have total := incidence_bound hn hS simple ex fe
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn S hs hcard hsmall h3 ha h125 hsimple heven hw hnc hsup hmod h17 h17a h354 hcard17 hlevels hnod hmiddle h5 h29
  have alternatives := supply_alternatives hn hs hsimple hmiddle
  rcases alternatives with h | h | h | h
  · have := hA n hn S hs hcard hsmall h3 ha h125 hsimple heven hw hnc hsup hmod h17 h17a h354 hcard17 hlevels hnod hmiddle h5 h29 h
    omega
  · have := hB n hn S hs hcard hsmall h3 ha h125 hsimple heven hw hnc hsup hmod h17 h17a h354 hcard17 hlevels hnod hmiddle h5 h29 h
    omega
  · have := hC n hn S hs hcard hsmall h3 ha h125 hsimple heven hw hnc hsup hmod h17 h17a h354 hcard17 hlevels hnod hmiddle h5 h29 h
    omega
  · have := hD n hn S hs hcard hsmall h3 ha h125 hsimple heven hw hnc hsup hmod h17 h17a h354 hcard17 hlevels hnod hmiddle h5 h29 h
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
