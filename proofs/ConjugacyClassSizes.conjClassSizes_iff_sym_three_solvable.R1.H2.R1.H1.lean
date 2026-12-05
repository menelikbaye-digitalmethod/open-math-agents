import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Centralizer of order four with Sylow two-subgroups of order eight

Proves `H1` of `ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H2.R1`:
a finite nontrivial group `G` of order `8 * 3^b * 5^c` (`b > 0`, `c > 0`) with distinct
conjugacy class sizes cannot contain an element whose centralizer has order `4`.
-/

namespace H1Part1
open Subgroup ConjClasses ConjugacyClassSizes Finset
open scoped Classical

section Helpers

variable {G : Type} [Group G] [Fintype G]

private theorem class_mul_cent (x : G) :
    conjClassCard (ConjClasses.mk x) * Nat.card (centralizer {x}) = Nat.card G := by
  classical
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer]
  simp only [Nat.card_eq_fintype_card, ConjClasses.card_carrier]
  apply Nat.div_mul_cancel
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (MulAction.stabilizer (ConjAct G) x).card_subgroup_dvd_card

omit [Fintype G] in
private theorem cent_one : centralizer {(1 : G)} = ⊤ := by
  ext
  simp [mem_centralizer_singleton_iff]

omit [Fintype G] in
private theorem self_le_cent (x : G) : zpowers x ≤ centralizer {x} := by
  simp [zpowers_le, mem_centralizer_singleton_iff]

private theorem cent_ne_one [Nontrivial G] (x : G) : Nat.card (centralizer {x}) ≠ 1 := by
  intro he
  have hx := card_le_of_le (self_le_cent x)
  rw [Nat.card_zpowers, he] at hx
  have hx1 := orderOf_pos x
  obtain rfl := orderOf_eq_one_iff.mp (by omega : orderOf x = 1)
  rw [cent_one, card_top] at he
  exact (ne_of_gt Finite.one_lt_card) he

omit [Fintype G] in
private theorem order_prime_of_cent {p : ℕ} (hp : p.Prime) {x : G}
    (hx : x ≠ 1) (hc : Nat.card (centralizer {x}) = p) : orderOf x = p := by
  have hd := card_dvd_of_le (self_le_cent x)
  rw [Nat.card_zpowers, hc] at hd
  exact ((Nat.dvd_prime hp).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hx)

private theorem cent_ne_prime {p : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ Nat.card G)
    (x : G) : Nat.card (centralizer {x}) ≠ p := by
  let : Fact p.Prime := ⟨hp⟩
  intro hc
  have hbig := Nat.le_of_dvd (Nat.card_pos (α := G)) hd
  have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
  by_cases hx : x = 1
  · subst x
    rw [cent_one, card_top] at hc
    omega
  have ho := order_prime_of_cent hp hx hc
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) hd
    (H := zpowers x) (by rw [Nat.card_zpowers, pow_one, ho])
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK
  have hKle : K ≤ centralizer {x} := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mul_comm' (⟨y, hy⟩ : K) ⟨x, hle (mem_zpowers x)⟩))
  have hle' := card_le_of_le hKle
  rw [hc, hK] at hle'
  exact hlt.not_ge hle'

private theorem sizes_mem {s : ℕ} :
    s ∈ (univ.image (conjClassCard (G := G))) ↔ ∃ x : G, conjClassCard (ConjClasses.mk x) = s := by
  classical
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.out, (congrArg conjClassCard (Quotient.out_eq c)).trans hc⟩
  · rintro ⟨x, hx⟩
    exact ⟨ConjClasses.mk x, hx⟩

private theorem size_sum (h : HasDistinctConjClassSizes G) :
    ∑ d ∈ (univ.image (conjClassCard (G := G))), d = Nat.card G := by
  classical
  rw [sum_image (fun _ _ _ _ he => h he)]
  simpa [conjClassCard, Nat.card_eq_fintype_card, Set.toFinset_card] using
    (sum_conjClasses_card_eq_card G)

private theorem sizes_sub : (univ.image (conjClassCard (G := G))) ⊆ (Nat.card G).divisors := by
  intro s hs
  obtain ⟨x, rfl⟩ := sizes_mem.mp hs
  exact Nat.mem_divisors.mpr ⟨⟨_, (class_mul_cent x).symm⟩, Nat.card_pos.ne'⟩

private theorem missing {k : ℕ} (hd : k ∣ Nat.card G)
    (hc : ∀ x : G, Nat.card (centralizer {x}) ≠ k) :
    Nat.card G / k ∉ (univ.image (conjClassCard (G := G))) := by
  intro hs
  obtain ⟨x, hx⟩ := sizes_mem.mp hs
  have he := class_mul_cent x
  rw [hx] at he
  have he' := he.trans (Nat.div_mul_cancel hd).symm
  apply hc x
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd)
    (Nat.pos_of_dvd_of_pos hd Nat.card_pos)) he'

private theorem budget (h : HasDistinctConjClassSizes G) (F : Finset ℕ)
    (hd : F ⊆ (Nat.card G).divisors) (hm : ∀ d ∈ F, d ∉ (univ.image (conjClassCard (G := G)))) :
    Nat.card G + ∑ d ∈ F, d ≤ (∑ d ∈ (Nat.card G).divisors, d) := by
  classical
  nth_rw 1 [← size_sum h]
  rw [← sum_union (Finset.disjoint_right.mpr hm)]
  exact sum_le_sum_of_subset_of_nonneg (union_subset sizes_sub hd) (by intros; positivity)

private theorem sigma_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * (∑ d ∈ (p ^ a).divisors, d) + 1 = p * p ^ a := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction a with
  | zero => simp; have := hp.two_le; omega
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.mul_add]
    have he : p - 1 + 1 = p := by have := hp.two_le; omega
    nlinarith [congrArg (fun t => t * p ^ a * p) he]

private theorem denominator_budget (h : HasDistinctConjClassSizes G) (D : Finset ℕ)
    (hd : ∀ k ∈ D, k ∣ Nat.card G) (hm : ∀ k ∈ D, ∀ x : G, Nat.card (centralizer {x}) ≠ k) :
    Nat.card G + ∑ k ∈ D, Nat.card G / k ≤ (∑ d ∈ (Nat.card G).divisors, d) := by
  classical
  let n := Nat.card G
  have hinj : Set.InjOn (fun k => n / k) (↑D : Set ℕ) := by
    intro k hk l hl he
    have he' := congrArg (fun t => n / t) he
    change Nat.card G / (Nat.card G / k) = Nat.card G / (Nat.card G / l) at he'
    rwa [Nat.div_div_self (hd k hk) Nat.card_pos.ne',
      Nat.div_div_self (hd l hl) Nat.card_pos.ne'] at he'
  have hb := budget h (D.image (fun k => n / k))
    (by intro d hh; obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd k hk), Nat.card_pos.ne'⟩)
    (by intro d hh; obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
        exact missing (hd k hk) (hm k hk))
  simpa only [sum_image hinj] using hb

private theorem pow_two_dvd {p a : ℕ} (ha : 2 ≤ a) : p ^ 2 ∣ p ^ a :=
  pow_dvd_pow p ha

omit [Fintype G] in
private theorem same_cent {x y : G} (he : zpowers x = zpowers y) :
    centralizer {x} = centralizer {y} := by
  rw [← centralizer_closure, ← centralizer_closure ({y} : Set G),
    ← zpowers_eq_closure, ← zpowers_eq_closure, he]

private theorem prime_cent_disjoint {p : ℕ} (hp : p.Prime)
    (hm : (Nat.card G).factorization p = 1) {x z : G}
    (hx : x ≠ 1) (hc : Nat.card (centralizer {x}) = p) (hz : z ≠ 1)
    (hd : p ∣ Nat.card (centralizer {z})) : Nat.card (centralizer {z}) = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have ox := order_prime_of_cent hp hx hc
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {z}) p hd
  let y : G := v
  have oy : orderOf y = p := (Subgroup.orderOf_coe v).trans hv
  let P := Sylow.ofCard (p := p) (zpowers x) (by rw [Nat.card_zpowers, ox, hm, pow_one])
  let Q := Sylow.ofCard (p := p) (zpowers y) (by rw [Nat.card_zpowers, oy, hm, pow_one])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  let w := (MulAut.conj g) x
  have he : zpowers w = zpowers y := by
    change (zpowers ((MulAut.conj g) x)) = _
    change zpowers ((MulAut.conj g).toMonoidHom x) = _
    rw [← MonoidHom.map_zpowers]
    exact congrArg Sylow.toSubgroup hg
  have hw : IsConj x w := isConj_iff.mpr ⟨g, rfl⟩
  have hec := mk_eq_mk_iff_isConj.mpr hw
  have hcard := class_mul_cent w
  rw [← hec, same_cent he] at hcard
  have hpos : 0 < conjClassCard (ConjClasses.mk x) := by
    have := class_mul_cent x
    by_contra! hh
    have hz' : conjClassCard (ConjClasses.mk x) = 0 := by omega
    rw [hz', zero_mul] at this
    exact Nat.card_pos.ne' this.symm
  have cy : Nat.card (centralizer {y}) = p :=
    (Nat.eq_of_mul_eq_mul_left hpos (hcard.trans (class_mul_cent x).symm)).trans hc
  have hyz : z ∈ centralizer {y} := mem_centralizer_singleton_iff.mpr
    (mem_centralizer_singleton_iff.mp v.property).symm
  have hdiv := card_dvd_of_le (zpowers_le.mpr hyz)
  rw [Nat.card_zpowers, cy] at hdiv
  have oz := ((Nat.dvd_prime hp).mp hdiv).resolve_left (mt orderOf_eq_one_iff.mp hz)
  have he1 := eq_of_le_of_card_ge (zpowers_le.mpr hyz) (by rw [Nat.card_zpowers, oz, cy])
  have he2 := eq_of_le_of_card_ge (self_le_cent y) (by rw [Nat.card_zpowers, oy, cy])
  rwa [same_cent (he1.trans he2.symm)]

private theorem prime_budget [Nontrivial G] (h : HasDistinctConjClassSizes G)
    {p m : ℕ} (hp : p.Prime) (hgt : 1 < m) (cop : p.Coprime m)
    (hn : Nat.card G = p * m) (hm : (Nat.card G).factorization p = 1)
    {x : G} (hx : x ≠ 1) (hc : Nat.card (centralizer {x}) = p)
    (D : Finset ℕ) (hd : ∀ k ∈ D, k ∣ m) (hf : ∀ k ∈ D, ∀ y : G, Nat.card (centralizer {y}) ≠ k) :
    Nat.card G + p * ∑ k ∈ D, m / k ≤ 1 + m + p * (∑ d ∈ m.divisors, d) := by
  classical
  let V := m.divisors.image (fun d => p * d)
  let T := D.image (fun k => p * (m / k))
  have hTinj : Set.InjOn (fun k => p * (m / k)) (↑D : Set ℕ) := by
    intro k hk l hl he
    have ht := congrArg (fun t => m / t) (Nat.eq_of_mul_eq_mul_left hp.pos he)
    change m / (m / k) = m / (m / l) at ht
    rwa [Nat.div_div_self (hd k hk) (by omega), Nat.div_div_self (hd l hl) (by omega)] at ht
  have dis : Disjoint ((univ.image (conjClassCard (G := G)))) T := by
    apply disjoint_right.mpr
    intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
    have hd' : k ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_right (hd k hk) _
    simpa only [hn, Nat.mul_div_assoc p (hd k hk)] using missing hd' (hf k hk)
  have hsub : (univ.image (conjClassCard (G := G))) ∪ T ⊆ insert 1 (insert m V) := by
    intro s hs
    rcases mem_union.mp hs with hh | hh
    · obtain ⟨y, rfl⟩ := sizes_mem.mp hh
      have he := class_mul_cent y
      by_cases hy : y = 1
      · subst y
        rw [cent_one, card_top] at he
        have e := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) (he.trans (one_mul _).symm)
        rw [e]; exact mem_insert_self ..
      apply mem_insert_of_mem
      by_cases dd : p ∣ Nat.card (centralizer {y})
      · rw [prime_cent_disjoint hp hm hx hc hy dd, hn, mul_comm p m] at he
        rw [Nat.eq_of_mul_eq_mul_right hp.pos he]
        exact mem_insert_self ..
      apply mem_insert_of_mem
      have dmul := (centralizer {y}).card_subgroup_dvd_card
      rw [hn] at dmul
      have d := (hp.coprime_iff_not_dvd.mpr dd).symm.dvd_of_dvd_mul_left dmul
      refine mem_image.mpr ⟨m / Nat.card (centralizer {y}),
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd d, by omega⟩, ?_⟩
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer {y}))
      rw [mul_assoc, Nat.div_mul_cancel d, he, hn]
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
        ⟨_, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd k hk), by omega⟩, rfl⟩))
  have hex : m ∉ V := by
    intro he
    obtain ⟨s, _, hs⟩ := mem_image.mp he
    exact hp.coprime_iff_not_dvd.mp cop ⟨s, hs.symm⟩
  have hone : 1 ∉ insert m V := by
    simp only [mem_insert, not_or]
    refine ⟨by omega, ?_⟩
    intro hh
    obtain ⟨s, _, hs⟩ := mem_image.mp hh
    exact hp.not_dvd_one ⟨s, hs.symm⟩
  have hb : ∑ s ∈ (univ.image (conjClassCard (G := G))) ∪ T, s ≤ ∑ s ∈ insert 1 (insert m V), s :=
    sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  rw [sum_union dis, size_sum h, sum_insert hone, sum_insert hex] at hb
  simp only [T, V, sum_image hTinj,
    sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)] at hb
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hb
  simpa only [add_assoc] using hb

private theorem no_cent_three_of_eight [Nontrivial G] (h : HasDistinctConjClassSizes G)
    {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c) (x : G) (hx : Nat.card (centralizer {x}) = 3) : False := by
  classical
  have b1 : b = 1 := by
    by_contra hne
    have d9 : 3 ^ 2 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_two_dvd (by omega : 2 ≤ b)) _) _
    exact cent_ne_prime Nat.prime_three d9 x hx
  subst b
  let m := 8 * 5 ^ c
  have n : Nat.card G = 3 * m := by rw [hn]; dsimp [m]; ring
  have d4 : 4 ∣ m := dvd_mul_of_dvd_left (by decide) _
  have d2 : 2 ∣ m := (by decide : 2 ∣ 4).trans d4
  have d5 : 5 ∣ m := dvd_mul_of_dvd_right (dvd_pow_self 5 hc.ne') _
  have d10 : 10 ∣ m := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd d2 d5
  have mpos : 0 < m := by dsimp [m]; positivity
  have m40 : 40 ≤ m := by
    have d8 : 8 ∣ m := dvd_mul_of_dvd_left (dvd_refl 8) _
    exact Nat.le_of_dvd mpos ((show Nat.Coprime 8 5 by decide).mul_dvd_of_dvd_of_dvd d8 d5)
  have cop : Nat.Coprime 3 m :=
    (by decide : Nat.Coprime 3 8).mul_right ((show Nat.Coprime 3 5 by decide).pow_right c)
  have hm : (Nat.card G).factorization 3 = 1 := by
    rw [n, Nat.factorization_mul (by decide) mpos.ne', Finsupp.add_apply,
      Nat.prime_three.factorization, Nat.factorization_eq_zero_of_not_dvd
        (Nat.prime_three.coprime_iff_not_dvd.mp cop)]
    simp
  have xn : x ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hx; omega
  have PB := prime_budget h Nat.prime_three (by omega : 1 < m) cop n hm xn hx
  have m2 := cent_ne_prime Nat.prime_two (n ▸ dvd_mul_of_dvd_right d4 3 : 4 ∣ Nat.card G)
  have choice : ∃ k : ℕ, (k = 5 ∨ (k = 10 ∧ c = 1)) ∧ ∀ z : G, Nat.card (centralizer {z}) ≠ k := by
    by_cases he : ∃ y : G, Nat.card (centralizer {y}) = 5
    · obtain ⟨y, hy⟩ := he
      have c1 : c = 1 := by
        by_contra hne
        have d25 : 5 ^ 2 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_right (pow_two_dvd (by omega : 2 ≤ c)) _
        exact cent_ne_prime (by decide) d25 y hy
      have yn : y ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy; omega
      have f5 : (Nat.card G).factorization 5 = 1 := by
        rw [hn, c1, pow_one, pow_one, Nat.factorization_mul (by positivity) (by decide),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 8 * 3),
          (show Nat.Prime 5 by decide).factorization]
        simp
      exact ⟨10, Or.inr ⟨rfl, c1⟩, fun z hz => by
        have zn : z ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hz; omega
        have := prime_cent_disjoint (by decide : Nat.Prime 5) f5 yn hy zn (by rw [hz]; decide)
        omega⟩
    · exact ⟨5, Or.inl rfl, not_exists.mp he⟩
  obtain ⟨k, hk, mk⟩ := choice
  have dk : k ∣ m := by rcases hk with rfl | ⟨rfl, _⟩ <;> assumption
  have hkmin : 4 < k := by rcases hk with rfl | ⟨rfl, _⟩ <;> decide
  have acc := PB ({1, 2, k} : Finset ℕ)
    (by simp only [mem_insert, mem_singleton]; rintro i (rfl | rfl | rfl); exacts [one_dvd _, d2, dk])
    (by simp only [mem_insert, mem_singleton]; rintro i (rfl | rfl | rfl); exacts [cent_ne_one, m2, mk])
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, Nat.div_one, n] at acc
  rcases hk with rfl | ⟨rfl, rfl⟩
  · have hs : (∑ d ∈ m.divisors, d) = 15 * (∑ d ∈ (5 ^ c).divisors, d) := by
      change (∑ d ∈ (8 * 5 ^ c).divisors, d) = _
      rw [((show Nat.Coprime 8 5 by decide).pow_right c).sum_divisors_mul]
      change (∑ d ∈ (8 : ℕ).divisors, d) * (∑ d ∈ (5 ^ c).divisors, d) = _
      rw [show (∑ d ∈ (8 : ℕ).divisors, d) = 15 by decide]
    have he := sigma_pow (by decide : Nat.Prime 5) c
    have mm : m = 8 * 5 ^ c := rfl
    omega
  · have mm : m = 40 := by decide
    rw [mm, show (∑ d ∈ (40 : ℕ).divisors, d) = 90 by decide] at acc
    omega

private theorem sigma_835 (b c : ℕ) :
    ∑ d ∈ (8 * 3 ^ b * 5 ^ c).divisors, d =
      15 * (∑ d ∈ (3 ^ b).divisors, d) * (∑ d ∈ (5 ^ c).divisors, d) := by
  have cop83 : Nat.Coprime 8 (3 ^ b) := (by decide : Nat.Coprime 8 3).pow_right b
  have cop83_5 : Nat.Coprime (8 * 3 ^ b) (5 ^ c) :=
    ((by decide : Nat.Coprime 8 5).mul_left ((by decide : Nat.Coprime 3 5).pow_left b)).pow_right c
  rw [cop83_5.sum_divisors_mul, cop83.sum_divisors_mul,
    show (∑ d ∈ (8 : ℕ).divisors, d) = 15 by decide]

end Helpers

theorem sylow_two_structure {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4) :
    ∃ (P : Sylow 2 G) (z : G),
      Nat.card P = 8 ∧
      centralizer ({x} : Set G) ≤ P.toSubgroup ∧
      z ∈ P.toSubgroup ∧
      orderOf z = 2 ∧
      (∀ g : P, g ∈ Subgroup.center P ↔ (g : G) = 1 ∨ (g : G) = z) ∧
      centralizer (P.toSubgroup : Set G) = zpowers z ∧
      (∀ g : G, g ≠ 1 → 8 ∣ Nat.card (centralizer ({g} : Set G)) → IsConj g z) ∧
      (∀ H : Subgroup G, H ≤ P.toSubgroup → Nat.card H = 4 → z ∈ H) ∧
      (∀ (A : Type) [CommGroup A] (f : P →* A) (g : P), f g ^ 2 = 1) := by
  classical
  have hc4 : IsPGroup 2 (centralizer ({x} : Set G)) :=
    isPGroup_iff_card_dvd_pow.mpr ⟨2, by rw [hx]; decide⟩
  obtain ⟨P, hCxP⟩ := hc4.exists_le_sylow
  have hcop2 : Nat.Coprime 2 (3 ^ b * 5 ^ c) :=
    ((show Nat.Coprime 2 3 by decide).pow_right b).mul_right
      ((show Nat.Coprime 2 5 by decide).pow_right c)
  have hm2 : (Nat.card G).factorization 2 = 3 := by
    rw [hn, mul_assoc, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop2)]
    simp
  have hPcard : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, hm2]
    decide
  have hxP : x ∈ P.toSubgroup := hCxP (mem_centralizer_singleton_iff.mpr rfl)
  have hP_noncomm : ¬ IsMulCommutative P := by
    intro hcomm
    have hPle : P.toSubgroup ≤ centralizer ({x} : Set G) := fun y hy =>
      mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
        (mul_comm' (⟨y, hy⟩ : P) ⟨x, hxP⟩))
    have hle := card_le_of_le hPle
    rw [hPcard, hx] at hle
    omega
  obtain ⟨k, hkpos, hkcard⟩ := IsPGroup.card_center_eq_prime_pow
    (by rw [hPcard]; decide : Nat.card P = 2 ^ 3) (by decide : 0 < 3)
  have hZdvd : Nat.card (Subgroup.center P) ∣ 8 := by
    rw [← hPcard]
    exact (Subgroup.center P).card_subgroup_dvd_card
  rw [hkcard] at hZdvd
  have hk_le : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (by
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using hZdvd)
  have hk_ne3 : k ≠ 3 := by
    intro hk3
    subst k
    have hZtop : Subgroup.center P = ⊤ := eq_top_of_card_eq _ (by rw [hkcard, hPcard]; decide)
    apply hP_noncomm
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center P := hZtop ▸ trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    subst k
    have hZ4 : Nat.card (Subgroup.center P) = 4 := by rw [hkcard]; decide
    have hqcard : Nat.card (P ⧸ Subgroup.center P) = 2 := by
      have hq := (Subgroup.center P).card_eq_card_quotient_mul_card_subgroup
      rw [hPcard, hZ4] at hq
      omega
    let : IsCyclic (P ⧸ Subgroup.center P) := isCyclic_of_prime_card (p := 2) hqcard
    have hcomm := (QuotientGroup.mk' (Subgroup.center P)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk'])
    exact hP_noncomm hcomm
  have hk1 : k = 1 := by omega
  have hZcard : Nat.card (Subgroup.center P) = 2 := by rw [hkcard, hk1, pow_one]
  obtain ⟨zZ, hzord⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) 2
    (by rw [hZcard])
  let zP : P := zZ
  let z : G := zP
  have hzP : z ∈ P.toSubgroup := zP.property
  have hoz : orderOf z = 2 := by
    change orderOf (zP : G) = 2
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hzord]
  have hz_mem_zpowers : ∀ w : G, w ∈ zpowers z ↔ w = 1 ∨ w = z := by
    intro w
    constructor
    · intro hw
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hw
      have hz2 : z ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hoz])
      have hm2 : z ^ m = z ^ (m % 2) := by
        have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, hz2, one_zpow, one_mul]
      rw [← hm, hm2]
      rcases Int.emod_two_eq_zero_or_one m with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    · rintro (rfl | rfl)
      · exact (zpowers z).one_mem
      · exact mem_zpowers z
  have hZ_eq : Subgroup.center P = zpowers zP := by
    apply Eq.symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr zZ.property)
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hzord, hZcard]
  have hZP : ∀ g : P, g ∈ Subgroup.center P ↔ (g : G) = 1 ∨ (g : G) = z := by
    intro g
    rw [hZ_eq, ← hz_mem_zpowers (g : G)]
    constructor
    · intro hg
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hg
      exact mem_zpowers_iff.mpr ⟨m, by rw [← hm]; rfl⟩
    · intro hg
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hg
      exact mem_zpowers_iff.mpr ⟨m, Subtype.ext hm⟩
  have hCGP : centralizer (P.toSubgroup : Set G) = zpowers z := by
    apply le_antisymm
    · intro y hy
      have hyx : y ∈ centralizer ({x} : Set G) := by
        rw [mem_centralizer_singleton_iff]
        exact (hy x hxP).symm
      have hyP : y ∈ P.toSubgroup := hCxP hyx
      have hyZ : (⟨y, hyP⟩ : P) ∈ Subgroup.center P :=
        Subgroup.mem_center_iff.mpr fun g => Subtype.ext (hy (g : G) g.property)
      exact (hz_mem_zpowers y).mpr ((hZP ⟨y, hyP⟩).mp hyZ)
    · rw [zpowers_le]
      intro g hg
      have hzZ : zP ∈ Subgroup.center P := zZ.property
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hzZ ⟨g, hg⟩)
  have h8conj : ∀ g : G, g ≠ 1 → 8 ∣ Nat.card (centralizer ({g} : Set G)) → IsConj g z := by
    intro g hg1 h8
    have hdvd : Nat.card (centralizer ({g} : Set G)) ∣ Nat.card G :=
      (centralizer ({g} : Set G)).card_subgroup_dvd_card
    have hfac_ge : 3 ≤ (Nat.card (centralizer ({g} : Set G))).factorization 2 := by
      have hpow : 2 ^ 3 ∣ Nat.card (centralizer ({g} : Set G)) := by simpa using h8
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (Nat.card_pos (α := centralizer ({g} : Set G))).ne').mp hpow
    have hfac_le : (Nat.card (centralizer ({g} : Set G))).factorization 2 ≤
        (Nat.card G).factorization 2 :=
      (Nat.factorization_le_iff_dvd (Nat.card_pos (α := centralizer ({g} : Set G))).ne'
        Nat.card_pos.ne').mpr hdvd 2
    have hfac_eq : (Nat.card (centralizer ({g} : Set G))).factorization 2 = 3 := by
      rw [hm2] at hfac_le; omega
    let Q0 : Sylow 2 (centralizer ({g} : Set G)) := default
    have hQ0card : Nat.card Q0 = 8 := by
      rw [Q0.card_eq_multiplicity, hfac_eq]
      decide
    let Q1 : Subgroup G := Q0.toSubgroup.map (centralizer ({g} : Set G)).subtype
    have hQ1card : Nat.card Q1 = 8 := by
      rw [← hQ0card]
      exact (Nat.card_congr
        (Q0.toSubgroup.equivMapOfInjective (centralizer ({g} : Set G)).subtype
          (Subgroup.subtype_injective _)).toEquiv).symm
    let Q := Sylow.ofCard (p := 2) Q1 (by rw [hQ1card, hm2]; decide)
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G Q P
    have hQmap : Q1.map (MulAut.conj t).toMonoidHom = P.toSubgroup :=
      congrArg Sylow.toSubgroup ht
    have htg_cent : (MulAut.conj t) g ∈ centralizer (P.toSubgroup : Set G) := by
      intro p hp
      rw [← hQmap] at hp
      change p ∈ Q1.map (MulAut.conj t).toMonoidHom at hp
      obtain ⟨q, hq1, rfl⟩ := Subgroup.mem_map.mp hp
      obtain ⟨q0, _, rfl⟩ := Subgroup.mem_map.mp hq1
      have hqg : q0.val * g = g * q0.val :=
        mem_centralizer_singleton_iff.mp q0.property
      change (t * q0.val * t⁻¹) * (t * g * t⁻¹) = (t * g * t⁻¹) * (t * q0.val * t⁻¹)
      calc
        (t * q0.val * t⁻¹) * (t * g * t⁻¹) = t * (q0.val * g) * t⁻¹ := by group
        _ = t * (g * q0.val) * t⁻¹ := by rw [hqg]
        _ = (t * g * t⁻¹) * (t * q0.val * t⁻¹) := by group
    rw [hCGP, hz_mem_zpowers] at htg_cent
    rcases htg_cent with h1 | hz'
    · exfalso
      apply hg1
      exact (MulAut.conj t).injective (h1.trans (map_one _).symm)
    · exact isConj_iff.mpr ⟨t, hz'⟩
  have hH4 : ∀ H : Subgroup G, H ≤ P.toSubgroup → Nat.card H = 4 → z ∈ H := by
    intro H hHP hH4
    by_contra hzH
    let H' : Subgroup P := H.subgroupOf P.toSubgroup
    have hH'4 : Nat.card H' = 4 := by
      rw [← hH4]
      exact Nat.card_congr (subgroupOfEquivOfLe hHP).toEquiv
    have hdisj : H' ⊓ Subgroup.center P = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rcases (hZP u).mp hu.2 with h1 | hz'
      · exact Subtype.ext h1
      · exfalso
        apply hzH
        have huH : (u : G) ∈ H := hu.1
        rwa [hz'] at huH
    let mulMap : H' × Subgroup.center P → P := fun p => p.1.val * p.2.val
    have hmulInj : Function.Injective mulMap := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      dsimp only [mulMap] at heq
      have h1 : a₂.val⁻¹ * a₁.val = b₂.val * b₁.val⁻¹ := by
        calc
          a₂.val⁻¹ * a₁.val = a₂.val⁻¹ * (a₁.val * b₁.val) * b₁.val⁻¹ := by group
          _ = a₂.val⁻¹ * (a₂.val * b₂.val) * b₁.val⁻¹ := by rw [heq]
          _ = b₂.val * b₁.val⁻¹ := by group
      have hmem : a₂.val⁻¹ * a₁.val ∈ H' ⊓ Subgroup.center P := by
        refine ⟨H'.mul_mem (H'.inv_mem a₂.property) a₁.property, ?_⟩
        rw [h1]
        exact (Subgroup.center P).mul_mem b₂.property ((Subgroup.center P).inv_mem b₁.property)
      rw [hdisj, mem_bot] at hmem
      have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      have hb : b₁ = b₂ := by
        rw [hmem] at h1
        exact Subtype.ext (eq_of_mul_inv_eq_one h1.symm).symm
      exact Prod.ext ha hb
    have hcard_eq : Fintype.card (H' × Subgroup.center P) = Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hH'4, hZcard]
      exact hPcard.symm
    have hmulSurj : Function.Surjective mulMap :=
      ((Fintype.bijective_iff_injective_and_card mulMap).mpr ⟨hmulInj, hcard_eq⟩).2
    have : IsMulCommutative H' :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (by rw [hH'4]; decide : Nat.card H' = 2 ^ 2)
    apply hP_noncomm
    refine ⟨⟨fun p q => ?_⟩⟩
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hmulSurj p
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := hmulSurj q
    dsimp only [mulMap]
    have ha : a₁.val * a₂.val = a₂.val * a₁.val := congrArg Subtype.val (mul_comm' a₁ a₂)
    have hb1 : ∀ t : P, b₁.val * t = t * b₁.val :=
      fun t => (Subgroup.mem_center_iff.mp b₁.property t).symm
    have hb2 : ∀ t : P, b₂.val * t = t * b₂.val :=
      fun t => (Subgroup.mem_center_iff.mp b₂.property t).symm
    calc
      (a₁.val * b₁.val) * (a₂.val * b₂.val)
          = a₁.val * (b₁.val * a₂.val) * b₂.val := by group
      _ = a₁.val * (a₂.val * b₁.val) * b₂.val := by rw [hb1]
      _ = (a₁.val * a₂.val) * (b₁.val * b₂.val) := by group
      _ = (a₂.val * a₁.val) * (b₁.val * b₂.val) := by rw [ha]
      _ = a₂.val * (a₁.val * b₁.val) * b₂.val := by group
      _ = a₂.val * ((a₁.val * b₁.val) * b₂.val) := by group
      _ = a₂.val * (b₂.val * (a₁.val * b₁.val)) := by rw [← hb2 (a₁.val * b₁.val)]
      _ = (a₂.val * b₂.val) * (a₁.val * b₁.val) := by group
  have hPab : ∀ (A : Type) [CommGroup A] (f : P →* A) (g : P), f g ^ 2 = 1 := by
    intro A _ f g
    let Q := P ⧸ Subgroup.center P
    have hQcard : Nat.card Q = 4 := by
      have hq := (Subgroup.center P).card_eq_card_quotient_mul_card_subgroup
      rw [hPcard, hZcard] at hq
      dsimp only [Q]
      omega
    have : IsMulCommutative Q :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (by rw [hQcard]; decide : Nat.card Q = 2 ^ 2)
    have hQ_not_cyc : ¬ IsCyclic Q := by
      intro hcyc
      exact hP_noncomm ((QuotientGroup.mk' (Subgroup.center P)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk']))
    have hQ_sq : ∀ q : Q, q ^ 2 = 1 := by
      intro q
      have hdvd : orderOf q ∣ 4 := by
        rw [← hQcard]
        exact orderOf_dvd_natCard q
      have hne4 : orderOf q ≠ 4 := by
        intro h4
        apply hQ_not_cyc
        refine ⟨⟨q, fun y => ?_⟩⟩
        have hztop : zpowers q = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h4, hQcard])
        rw [← mem_zpowers_iff]
        exact hztop ▸ trivial
      have hle4 : orderOf q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hposq : 0 < orderOf q := orderOf_pos q
      have hdvd2 : orderOf q ∣ 2 := by
        interval_cases ho : orderOf q
        · decide
        · decide
        · exact absurd hdvd (by decide)
        · exact (hne4 rfl).elim
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
    have hg2 : g ^ 2 ∈ Subgroup.center P := by
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' (Subgroup.center P)) (g ^ 2) = 1
      rw [map_pow]
      exact hQ_sq _
    have hc_exists : ∃ u v : P, u * v ≠ v * u := by
      by_contra! hcomm
      exact hP_noncomm ⟨⟨hcomm⟩⟩
    obtain ⟨u, v, huv⟩ := hc_exists
    let c : P := u * v * u⁻¹ * v⁻¹
    have hc1 : c ≠ 1 := by
      intro hc
      apply huv
      calc
        u * v = c * (v * u) := by dsimp [c]; group
        _ = v * u := by rw [hc, one_mul]
    have hcZ : c ∈ Subgroup.center P := by
      rw [← QuotientGroup.eq_one_iff]
      let q := QuotientGroup.mk' (Subgroup.center P)
      change q (u * v * u⁻¹ * v⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      change (q u * q v) * (q u)⁻¹ * (q v)⁻¹ = 1
      rw [mul_comm' (q u : Q) (q v : Q)]
      group
    have hcz : c = zP := by
      rcases (hZP c).mp hcZ with h1 | hz'
      · exact (hc1 (Subtype.ext h1)).elim
      · exact Subtype.ext hz'
    have hfz : f zP = 1 := by
      rw [← hcz]
      change f (u * v * u⁻¹ * v⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f u) (f v)]
      group
    rw [← map_pow]
    rcases (hZP (g ^ 2)).mp hg2 with h1 | hz'
    · have hg2_eq : g ^ 2 = 1 := Subtype.ext h1
      rw [hg2_eq, map_one]
    · have hg2_eq : g ^ 2 = zP := Subtype.ext hz'
      rw [hg2_eq, hfz]
  exact ⟨P, z, hPcard, hCxP, hzP, hoz, hZP, hCGP, h8conj, hH4, hPab⟩

theorem odd_cent_of_order_five {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G)
    {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4)
    {g : G} (hg : orderOf g = 5) :
    ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))) := by
  classical
  obtain ⟨P, _, hPcard, _, _, _, _, _, _, _, hPab⟩ := sylow_two_structure hn hx
  intro h2
  let H := zpowers g
  let u : H := ⟨g, mem_zpowers g⟩
  have hHcard : Nat.card H = 5 := (Nat.card_zpowers g).trans hg
  have hgen (t : H) : t ∈ zpowers u := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp t.property
    exact mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  have sur : Function.Surjective H.normalizerMonoidHom := by
    intro f
    let y : G := f u
    have oy : orderOf y = orderOf g := by
      change orderOf (↑(f u) : G) = _
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe u]
    have hy : zpowers y = H := eq_of_le_of_card_ge (zpowers_le.mpr (f u).property)
      (by change Nat.card (zpowers g) ≤ _; rw [Nat.card_zpowers, Nat.card_zpowers, oy])
    have ce := same_cent hy
    have hc : conjClassCard (ConjClasses.mk g) = conjClassCard (ConjClasses.mk y) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer {g}))
      rw [class_mul_cent, ← ce, class_mul_cent]
    obtain ⟨t, ht⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp (h hc))
    have hnorm : t ∈ normalizer (H : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      change (zpowers g).map (MulAut.conj t).toMonoidHom = _
      rw [MonoidHom.map_zpowers]
      exact (congrArg zpowers ht).trans hy
    refine ⟨⟨t, hnorm⟩, (MulEquiv.eq_iff_eq_on_generator hgen _ _).mpr ?_⟩
    exact Subtype.ext ht
  let N := normalizer (H : Set G)
  have hker : Nat.card H.normalizerMonoidHom.ker = Nat.card (centralizer ({g} : Set G)) := by
    have e := Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (H : Set G))).toEquiv
    rw [normalizerMonoidHom_ker, e]
    change Nat.card (centralizer (zpowers g : Set G)) = _
    rw [zpowers_eq_closure, centralizer_closure]
  have hNcard : Nat.card (centralizer ({g} : Set G)) * 4 = Nat.card N := by
    have eqn := H.normalizerMonoidHom.ker.card_mul_index
    have : IsCyclic H := isCyclic_zpowers g
    rw [index_ker, MonoidHom.range_eq_top.mpr sur, card_top, IsCyclic.card_mulAut, hker, hHcard,
      show Nat.totient 5 = 4 by decide] at eqn
    exact eqn
  have hcop2 : Nat.Coprime 2 (3 ^ b * 5 ^ c) :=
    ((show Nat.Coprime 2 3 by decide).pow_right b).mul_right
      ((show Nat.Coprime 2 5 by decide).pow_right c)
  have hm2 : (Nat.card G).factorization 2 = 3 := by
    rw [hn, mul_assoc, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop2)]
    simp
  have h8N : 8 ∣ Nat.card N := by
    rw [← hNcard]
    obtain ⟨k, hk⟩ := h2
    rw [hk]
    exact ⟨k, by ring⟩
  have hN_le : (Nat.card N).factorization 2 ≤ 3 := by
    rw [← hm2]
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      N.card_subgroup_dvd_card 2
  have hN_ge : 3 ≤ (Nat.card N).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp
      (by simpa using h8N)
  have hN_fac : (Nat.card N).factorization 2 = 3 := by omega
  have hnot4 : ¬ (4 ∣ Nat.card (centralizer ({g} : Set G))) := by
    intro h4
    have h16N : 16 ∣ Nat.card N := by
      rw [← hNcard]
      exact Nat.mul_dvd_mul_right h4 4
    have h16_ge : 4 ≤ (Nat.card N).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp
        (by simpa [show (16 : ℕ) = 2 ^ 4 by decide] using h16N)
    omega
  let Q0 : Sylow 2 N := default
  have hQ0card : Nat.card Q0 = 8 := by
    rw [Q0.card_eq_multiplicity, hN_fac]
    decide
  let Q1 : Subgroup G := Q0.toSubgroup.map N.subtype
  have hQ1card : Nat.card Q1 = 8 := by
    rw [← hQ0card]
    exact (Nat.card_congr (Q0.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective).toEquiv).symm
  let Q := Sylow.ofCard (p := 2) Q1 (by rw [hQ1card, hm2]; decide)
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G Q P
  have ePQ : Q1 ≃* P :=
    (Q1.equivMapOfInjective (MulAut.conj t).toMonoidHom (MulAut.conj t).injective).trans
      (MulEquiv.subgroupCongr (congrArg Sylow.toSubgroup ht))
  have eQQ0 : Q0 ≃* Q1 := Q0.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective
  let e : P ≃* Q0 := ePQ.symm.trans eQQ0.symm
  let φ : Q0 →* MulAut H := H.normalizerMonoidHom.comp Q0.toSubgroup.subtype
  let ψ : P →* MulAut H := φ.comp e.toMonoidHom
  have hcomm_aut : ∀ α β : MulAut H, α * β = β * α := by
    intro α β
    apply (MulEquiv.eq_iff_eq_on_generator hgen _ _).mpr
    obtain ⟨a, ha⟩ := mem_zpowers_iff.mp (hgen (α u))
    obtain ⟨b', hb'⟩ := mem_zpowers_iff.mp (hgen (β u))
    change α (β u) = β (α u)
    rw [← ha, ← hb']
    rw [map_zpow, map_zpow, ← ha, ← hb', ← zpow_mul, ← zpow_mul, mul_comm b' a]
  let : CommGroup (MulAut H) :=
    { (inferInstance : Group (MulAut H)) with mul_comm := hcomm_aut }
  have hφ_sq : ∀ q : Q0, φ q ^ 2 = 1 := by
    intro q
    simpa [ψ] using hPab (MulAut H) ψ (e.symm q)
  have hker_dvd1 : Nat.card φ.ker ∣ 8 := by
    rw [← hQ0card]
    exact φ.ker.card_subgroup_dvd_card
  have hker_dvd2 : Nat.card φ.ker ∣ Nat.card (centralizer ({g} : Set G)) := by
    rw [← hker]
    let emb : φ.ker →* H.normalizerMonoidHom.ker :=
      MonoidHom.mk' (fun v => ⟨v.val.val, v.property⟩) (fun _ _ => rfl)
    have hemb : Function.Injective emb := fun v w hvw =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : H.normalizerMonoidHom.ker → N) hvw))
    exact Subgroup.card_dvd_of_injective emb hemb
  have hker_not4 : ¬ (4 ∣ Nat.card φ.ker) := fun h4 => hnot4 (h4.trans hker_dvd2)
  have hker_le2 : Nat.card φ.ker ≤ 2 := by
    have hle8 : Nat.card φ.ker ≤ 8 := Nat.le_of_dvd (by decide) hker_dvd1
    have hpos : 0 < Nat.card φ.ker := Nat.card_pos
    interval_cases hk : Nat.card φ.ker <;> omega
  have hrange_card : Nat.card φ.range = 4 := by
    have eqn := φ.ker.card_mul_index
    rw [index_ker, hQ0card] at eqn
    have hle4 : Nat.card φ.range ≤ 4 := by
      have : IsCyclic H := isCyclic_zpowers g
      have hcard_aut : Nat.card (MulAut H) = 4 := by
        rw [IsCyclic.card_mulAut, hHcard]
        decide
      have hle_top := card_le_of_le (le_top : φ.range ≤ ⊤)
      rw [card_top, hcard_aut] at hle_top
      exact hle_top
    have hpos_ker : 0 < Nat.card φ.ker := Nat.card_pos
    rcases (by omega : Nat.card φ.ker = 1 ∨ Nat.card φ.ker = 2) with h1 | h2
    · rw [h1] at eqn; omega
    · rw [h2] at eqn; omega
  have hrange_top : φ.range = ⊤ := by
    apply eq_top_of_card_eq
    have : IsCyclic H := isCyclic_zpowers g
    rw [hrange_card, IsCyclic.card_mulAut, hHcard]
    decide
  have hsurj_φ : Function.Surjective φ := MonoidHom.range_eq_top.mp hrange_top
  have hH_comm : ∀ a b : H, a * b = b * a := by
    intro a b
    obtain ⟨ka, hka⟩ := mem_zpowers_iff.mp (hgen a)
    obtain ⟨kb, hkb⟩ := mem_zpowers_iff.mp (hgen b)
    rw [← hka, ← hkb, ← zpow_add, ← zpow_add, add_comm]
  let α : MulAut H :=
    { toFun := fun y => y ^ 2
      invFun := fun y => y ^ 3
      left_inv := fun y => by
        have hy5 : y ^ 5 = 1 := by
          have hd : orderOf y ∣ 5 := by rw [← hHcard]; exact orderOf_dvd_natCard y
          exact orderOf_dvd_iff_pow_eq_one.mp hd
        calc
          (y ^ 2) ^ 3 = y ^ (2 * 3) := (pow_mul y 2 3).symm
          _ = y ^ (5 + 1) := rfl
          _ = y ^ 5 * y := by rw [pow_add, pow_one]
          _ = y := by rw [hy5, one_mul]
      right_inv := fun y => by
        have hy5 : y ^ 5 = 1 := by
          have hd : orderOf y ∣ 5 := by rw [← hHcard]; exact orderOf_dvd_natCard y
          exact orderOf_dvd_iff_pow_eq_one.mp hd
        calc
          (y ^ 3) ^ 2 = y ^ (3 * 2) := (pow_mul y 3 2).symm
          _ = y ^ (5 + 1) := rfl
          _ = y ^ 5 * y := by rw [pow_add, pow_one]
          _ = y := by rw [hy5, one_mul]
      map_mul' := fun a b => Commute.mul_pow (hH_comm a b) 2 }
  obtain ⟨q, hq⟩ := hsurj_φ α
  have hα2 : α ^ 2 = 1 := by rw [← hq]; exact hφ_sq q
  have hαu : (α ^ 2) u = u := by rw [hα2]; rfl
  have hu4 : (α ^ 2) u = u ^ 4 := by
    change α (α u) = u ^ 4
    change (u ^ 2) ^ 2 = u ^ 4
    rw [← pow_mul]
  rw [hu4] at hαu
  have hu3 : u ^ 3 = 1 := by
    apply mul_right_cancel (b := u)
    calc
      u ^ 3 * u = u ^ 4 := (pow_succ u 3).symm
      _ = u := hαu
      _ = 1 * u := (one_mul u).symm
  have hdvd3 : 5 ∣ 3 := by
    have hou : orderOf u = 5 := (Subgroup.orderOf_coe u).symm.trans hg
    rw [← hou]
    exact orderOf_dvd_iff_pow_eq_one.mpr hu3
  omega

theorem not_five_dvd_cent_of_even_order {G : Type} [Group G] [Fintype G] [Nontrivial G]
    {b c : ℕ} (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G)
    {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4)
    (u : G) (hu : 2 ∣ orderOf u) :
    ¬ (5 ∣ Nat.card (centralizer ({u} : Set G))) := by
  intro h5
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({u} : Set G)) 5 h5
  have hov : orderOf (v : G) = 5 := (Subgroup.orderOf_coe v).trans hv
  have hu_cent : u ∈ centralizer ({(v : G)} : Set G) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp v.property).symm
  have hdvd : orderOf u ∣ Nat.card (centralizer ({(v : G)} : Set G)) := by
    simpa only [Nat.card_zpowers] using card_dvd_of_le (zpowers_le.mpr hu_cent)
  exact odd_cent_of_order_five hn h hx hov (hu.trans hdvd)

theorem cent_ne_two_pow_mul_five_pow {G : Type} [Group G] [Fintype G] [Nontrivial G]
    {b c : ℕ} (hb : 0 < b) (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G)
    {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4)
    (y : G) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    Nat.card (centralizer ({y} : Set G)) ≠ 2 ^ i * 5 ^ j := by
  intro hcard
  have hord_dvd : orderOf y ∣ 2 ^ i * 5 ^ j := by
    rw [← hcard, ← Nat.card_zpowers]
    exact card_dvd_of_le (self_le_cent y)
  by_cases hy1 : y = 1
  · subst y
    rw [cent_one, card_top, hn] at hcard
    have h3 : 3 ∣ 2 ^ i * 5 ^ j := by
      rw [← hcard]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hb.ne') _) _
    have hcop : Nat.Coprime 3 (2 ^ i * 5 ^ j) :=
      ((show Nat.Coprime 3 2 by decide).pow_right i).mul_right
        ((show Nat.Coprime 3 5 by decide).pow_right j)
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop h3
  · have h1lt : 1 < orderOf y := by
      have := orderOf_pos y
      have hne1 : orderOf y ≠ 1 := mt orderOf_eq_one_iff.mp hy1
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1lt.ne'
    have hp_dvd : p ∣ 2 ^ i * 5 ^ j := hpd.trans hord_dvd
    rcases hp.dvd_mul.mp hp_dvd with hp2 | hp5
    · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hp2)
      subst p
      have h5 : 5 ∣ Nat.card (centralizer ({y} : Set G)) := by
        rw [hcard]
        exact dvd_mul_of_dvd_right (dvd_pow_self 5 hj.ne') _
      exact not_five_dvd_cent_of_even_order hn h hx y hpd h5
    · have hp_eq5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        (hp.dvd_of_dvd_pow hp5)
      subst p
      let g := y ^ (orderOf y / 5)
      have hog : orderOf g = 5 := by
        rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos y) hpd) (by decide)).ne'
          (Nat.div_dvd_of_dvd hpd), Nat.div_div_self hpd (orderOf_pos y).ne']
      have hle : centralizer ({y} : Set G) ≤ centralizer ({g} : Set G) := by
        intro u hu
        rw [mem_centralizer_singleton_iff] at hu ⊢
        exact (Commute.pow_right hu _).eq
      have h2 : 2 ∣ Nat.card (centralizer ({g} : Set G)) := by
        have hdvd := card_dvd_of_le hle
        rw [hcard] at hdvd
        exact (dvd_mul_of_dvd_left (dvd_pow_self 2 hi.ne') _).trans hdvd
      exact odd_cent_of_order_five hn h hx hog h2

theorem two_le_b {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G) {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4) :
    2 ≤ b := by
  by_contra! hb2
  have hb1 : b = 1 := by omega
  subst b
  have d4 : 4 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have d2 : 2 ∣ Nat.card G := (by decide : 2 ∣ 4).trans d4
  have d3 : 3 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have d5 : 5 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_right (dvd_pow_self 5 hc.ne') _
  have m2 := cent_ne_prime Nat.prime_two d4
  have m3 := no_cent_three_of_eight h (by decide : 0 < 1) hc hn
  by_cases h5 : ∃ y : G, Nat.card (centralizer ({y} : Set G)) = 5
  · obtain ⟨y, hy⟩ := h5
    have hc1 : c = 1 := by
      by_contra hne
      have d25 : 5 ^ 2 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_right (pow_two_dvd (by omega : 2 ≤ c)) _
      exact cent_ne_prime (by decide) d25 y hy
    subst c
    have hn120 : Nat.card G = 5 * 24 := by rw [hn]; decide
    have hyn : y ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy; omega
    have hm5 : (Nat.card G).factorization 5 = 1 := by
      rw [hn120, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        (show Nat.Prime 5 by decide).factorization,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 24)]
      simp
    have pb := prime_budget h (by decide : Nat.Prime 5) (by decide : 1 < 24) (by decide)
      hn120 hm5 hyn hy ({1, 2, 3} : Finset ℕ)
      (by simp only [mem_insert, mem_singleton]; rintro k (rfl | rfl | rfl) <;> decide)
      (by simp only [mem_insert, mem_singleton]; rintro k (rfl | rfl | rfl);
          exacts [cent_ne_one, m2, m3])
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at pb
    have hdiv24 : ∑ d ∈ (24 : ℕ).divisors, d = 60 := by decide
    rw [hn120, hdiv24] at pb
    omega
  · push Not at h5
    have h120 : 120 ∣ Nat.card G := by
      rw [hn, pow_one]
      have h5c : 5 ∣ 5 ^ c := dvd_pow_self 5 hc.ne'
      obtain ⟨t, ht⟩ := h5c
      exact ⟨t, by rw [ht]; ring⟩
    obtain ⟨q, hq⟩ := h120
    have h120' : 120 ∣ Nat.card G := ⟨q, hq⟩
    have hq' : Nat.card G = q * 120 := by rw [hq]; ring
    have m10 : ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ 10 := fun y hy =>
      cent_ne_two_pow_mul_five_pow (by decide) hn h hx y 1 1 (by decide) (by decide) (by simpa using hy)
    have m20 : ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ 20 := fun y hy =>
      cent_ne_two_pow_mul_five_pow (by decide) hn h hx y 2 1 (by decide) (by decide) (by simpa using hy)
    have m40 : ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ 40 := fun y hy =>
      cent_ne_two_pow_mul_five_pow (by decide) hn h hx y 3 1 (by decide) (by decide) (by simpa using hy)
    let D : Finset ℕ := {1, 2, 3, 5, 10, 20, 40}
    have hD_dvd : ∀ k ∈ D, k ∣ 120 := by decide
    have hmD : ∀ k ∈ D, ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ k := by
      intro k hk
      fin_cases hk
      · exact cent_ne_one
      · exact m2
      · exact m3
      · exact h5
      · exact m10
      · exact m20
      · exact m40
    have db := denominator_budget h D (fun k hk => (hD_dvd k hk).trans h120') hmD
    have hsumD : ∑ k ∈ D, Nat.card G / k = q * 265 := by
      have hterm : ∀ k ∈ D, Nat.card G / k = q * (120 / k) := fun k hk => by
        rw [hq', Nat.mul_div_assoc q (hD_dvd k hk)]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        show ∑ k ∈ D, 120 / k = 265 by decide]
    rw [hsumD] at db
    have h31 : ∑ d ∈ (3 ^ 1).divisors, d = 4 := by decide
    have hsig : ∑ d ∈ (Nat.card G).divisors, d = 60 * ∑ d ∈ (5 ^ c).divisors, d := by
      rw [hn, sigma_835, h31]
    have hpow5 := sigma_pow (by decide : Nat.Prime 5) c
    have hupper : 8 * ∑ d ∈ (Nat.card G).divisors, d < 25 * Nat.card G := by
      rw [hsig, hn, pow_one]
      nlinarith
    linarith

theorem exists_cent_six {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hb : 2 ≤ b) (hc : 0 < c) (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G) {x : G} (hx : Nat.card (centralizer ({x} : Set G)) = 4) :
    ∃ y : G, Nat.card (centralizer ({y} : Set G)) = 6 := by
  classical
  by_contra! m6
  obtain ⟨P, z, hPcard, hCxP, hzP, hoz, hZP, hCGP, h8conj, hH4, hPab⟩ :=
    sylow_two_structure hn hx
  have d4 : 4 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have d9 : 3 ^ 2 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_two_dvd hb) _) _
  have m2 := cent_ne_prime Nat.prime_two d4
  have m3 := cent_ne_prime Nat.prime_three d9
  have isConj_cent_eq : ∀ a b : G, IsConj a b →
      Nat.card (centralizer ({a} : Set G)) = Nat.card (centralizer ({b} : Set G)) := by
    intro a b hab
    have hc1 : conjClassCard (ConjClasses.mk a) = conjClassCard (ConjClasses.mk b) :=
      congrArg conjClassCard (mk_eq_mk_iff_isConj.mpr hab)
    have hpos : 0 < conjClassCard (ConjClasses.mk a) := by
      have := class_mul_cent a
      by_contra! hh
      have hz' : conjClassCard (ConjClasses.mk a) = 0 := by omega
      rw [hz', zero_mul] at this
      exact Nat.card_pos.ne' this.symm
    have he := (class_mul_cent a).trans (class_mul_cent b).symm
    rw [← hc1] at he
    exact Nat.eq_of_mul_eq_mul_left hpos he
  have h1gt : 180 ≤ Nat.card G := by
    have h3 : 9 ≤ 3 ^ b := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
    have h5 : 5 ≤ 5 ^ c := by
      calc 5 = 5 ^ 1 := by decide
        _ ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) hc
    rw [hn]
    nlinarith
  have h8_or_24 : ∃ k ∈ ({8, 24} : Finset ℕ), ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ k := by
    by_cases hz8 : ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ 8
    · exact ⟨8, by decide, hz8⟩
    · push Not at hz8
      obtain ⟨y0, hy0⟩ := hz8
      have hy01 : y0 ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy0; omega
      have hconj0 : IsConj y0 z := h8conj y0 hy01 (by rw [hy0])
      refine ⟨24, by decide, fun y hy => ?_⟩
      have hy1 : y ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy; omega
      have hconj : IsConj y z := h8conj y hy1 (by rw [hy]; decide)
      have heq_y0 := isConj_cent_eq y y0 (hconj.trans hconj0.symm)
      omega
  by_cases h5 : ∃ y : G, Nat.card (centralizer ({y} : Set G)) = 5
  · obtain ⟨y, hy⟩ := h5
    have hc1 : c = 1 := by
      by_contra hne
      have d25 : 5 ^ 2 ∣ Nat.card G := hn ▸ dvd_mul_of_dvd_right (pow_two_dvd (by omega : 2 ≤ c)) _
      exact cent_ne_prime (by decide) d25 y hy
    subst c
    let m := 8 * 3 ^ b
    have n : Nat.card G = 5 * m := by rw [hn, pow_one]; dsimp [m]; ring
    have hm_ge72 : 72 ≤ m := by
      have h3 : 9 ≤ 3 ^ b := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
      dsimp [m]; omega
    have hd24_m : 24 ∣ m := by
      have h9 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      obtain ⟨t, ht⟩ := h9
      exact ⟨t, by dsimp [m]; rw [ht]; ring⟩
    have cop : Nat.Coprime 5 m :=
      (by decide : Nat.Coprime 5 8).mul_right ((by decide : Nat.Coprime 5 3).pow_right b)
    have hm5 : (Nat.card G).factorization 5 = 1 := by
      have hmpos : 0 < m := by omega
      rw [n, Nat.factorization_mul (by decide) hmpos.ne', Finsupp.add_apply,
        (show Nat.Prime 5 by decide).factorization,
        Nat.factorization_eq_zero_of_not_dvd ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp cop)]
      simp
    have hyn : y ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy; omega
    obtain ⟨k, hkmem, hmk⟩ := h8_or_24
    have hk_not : k ∉ ({1, 2, 3, 6} : Finset ℕ) := by
      fin_cases hkmem <;> decide
    have hk_dvd : k ∣ m := (show k ∣ 24 by fin_cases hkmem <;> decide).trans hd24_m
    have pb := prime_budget h (by decide : Nat.Prime 5) (by omega : 1 < m) cop n hm5 hyn hy
      (insert k {1, 2, 3, 6})
      (by intro d hd
          rcases mem_insert.mp hd with rfl | hd
          · exact hk_dvd
          · exact (show d ∣ 24 by fin_cases hd <;> decide).trans hd24_m)
      (by intro d hd
          rcases mem_insert.mp hd with rfl | hd
          · exact hmk
          · fin_cases hd
            · exact cent_ne_one
            · exact m2
            · exact m3
            · exact m6)
    rw [sum_insert hk_not, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, Nat.div_one] at pb
    obtain ⟨q, hq⟩ := hd24_m
    have hq' : m = q * 24 := by rw [hq]; ring
    have hm2 : m / 2 = q * 12 := by rw [hq', Nat.mul_div_assoc q (by decide : 2 ∣ 24)]
    have hm3 : m / 3 = q * 8 := by rw [hq', Nat.mul_div_assoc q (by decide : 3 ∣ 24)]
    have hm6 : m / 6 = q * 4 := by rw [hq', Nat.mul_div_assoc q (by decide : 6 ∣ 24)]
    have hmk_ge : q ≤ m / k := by
      have hdvd_k24 : k ∣ 24 := by fin_cases hkmem <;> decide
      rw [hq', Nat.mul_div_assoc q hdvd_k24]
      have hpos_k : 1 ≤ 24 / k := by fin_cases hkmem <;> decide
      exact Nat.le_mul_of_pos_right q hpos_k
    have hsig_m : 16 * (∑ d ∈ m.divisors, d) + 120 = 45 * m := by
      have cop83 : Nat.Coprime 8 (3 ^ b) := (by decide : Nat.Coprime 8 3).pow_right b
      change 16 * (∑ d ∈ (8 * 3 ^ b).divisors, d) + 120 = 45 * (8 * 3 ^ b)
      have h8div : ∑ d ∈ (8 : ℕ).divisors, d = 15 := by decide
      rw [cop83.sum_divisors_mul, h8div]
      have hsig3 := sigma_pow Nat.prime_three b
      omega
    linarith
  · push Not at h5
    have m_twopow5 : ∀ (y : G) (i j : ℕ), 0 < i → 0 < j →
        Nat.card (centralizer ({y} : Set G)) ≠ 2 ^ i * 5 ^ j :=
      fun y i j hi hj => cent_ne_two_pow_mul_five_pow (by omega) hn h hx y i j hi hj
    by_cases hc1 : c = 1
    · subst c
      have h120 : 120 ∣ Nat.card G := by
        have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        obtain ⟨t, ht⟩ := h3
        exact ⟨t, by rw [hn, pow_one, ht]; ring⟩
      obtain ⟨q, hq⟩ := h120
      have h120' : 120 ∣ Nat.card G := ⟨q, hq⟩
      have hq' : Nat.card G = q * 120 := by rw [hq]; ring
      obtain ⟨k, hkmem, hmk⟩ := h8_or_24
      let S : Finset ℕ := {1, 2, 3, 5, 6, 10, 20, 40}
      have hk_not : k ∉ S := by fin_cases hkmem <;> decide
      have hS_dvd : ∀ d ∈ S, d ∣ 120 := by decide
      have hk_dvd120 : k ∣ 120 := by fin_cases hkmem <;> decide
      have db := denominator_budget h (insert k S)
        (by intro d hd
            rcases mem_insert.mp hd with rfl | hd
            · exact hk_dvd120.trans h120'
            · exact (hS_dvd d hd).trans h120')
        (by intro d hd
            rcases mem_insert.mp hd with rfl | hd
            · exact hmk
            · fin_cases hd
              · exact cent_ne_one
              · exact m2
              · exact m3
              · exact h5
              · exact m6
              · exact fun y hy => m_twopow5 y 1 1 (by decide) (by decide) (by simpa using hy)
              · exact fun y hy => m_twopow5 y 2 1 (by decide) (by decide) (by simpa using hy)
              · exact fun y hy => m_twopow5 y 3 1 (by decide) (by decide) (by simpa using hy))
      rw [sum_insert hk_not] at db
      have hsumS : ∑ d ∈ S, Nat.card G / d = q * 285 := by
        have hterm : ∀ d ∈ S, Nat.card G / d = q * (120 / d) := fun d hd => by
          rw [hq', Nat.mul_div_assoc q (hS_dvd d hd)]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          show ∑ d ∈ S, 120 / d = 285 by decide]
      have hkdvd : Nat.card G / k ≥ q * 5 := by
        rw [hq', Nat.mul_div_assoc q hk_dvd120]
        have hk5 : 5 ≤ 120 / k := by fin_cases hkmem <;> decide
        exact Nat.mul_le_mul_left q hk5
      rw [hsumS] at db
      have hsig_upper : 8 * ∑ d ∈ (Nat.card G).divisors, d < 27 * Nat.card G := by
        have h5div : ∑ d ∈ (5 : ℕ).divisors, d = 6 := by decide
        rw [hn, sigma_835, pow_one, h5div]
        have hsig3 := sigma_pow Nat.prime_three b
        have hsig3' : 2 * ∑ d ∈ (3 ^ b).divisors, d + 1 = 3 * 3 ^ b := by omega
        nlinarith
      linarith
    · have hc2 : 2 ≤ c := by omega
      have hsig_upper : 64 * ∑ d ∈ (Nat.card G).divisors, d < 225 * Nat.card G := by
        rw [hn, sigma_835]
        have h3lt : 2 * ∑ d ∈ (3 ^ b).divisors, d < 3 * 3 ^ b := by
          have := sigma_pow Nat.prime_three b
          omega
        have h5lt : 4 * ∑ d ∈ (5 ^ c).divisors, d < 5 * 5 ^ c := by
          have := sigma_pow (by decide : Nat.Prime 5) c
          omega
        have hmul := Nat.mul_lt_mul_of_lt_of_le h3lt h5lt.le (by positivity : 0 < 5 * 5 ^ c)
        nlinarith
      have hlarge : 1800 ≤ Nat.card G := by
        have h3 : 9 ≤ 3 ^ b := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
        have h5 : 25 ≤ 5 ^ c := by
          calc 25 = 5 ^ 2 := by decide
            _ ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) hc2
        rw [hn]
        nlinarith
      by_cases hz8 : Nat.card (centralizer ({z} : Set G)) = 8
      · have hPCz : P.toSubgroup ≤ centralizer ({z} : Set G) := by
          intro y hy
          rw [mem_centralizer_singleton_iff]
          have hz_cent : z ∈ centralizer (P.toSubgroup : Set G) := by
            rw [hCGP]
            exact mem_zpowers z
          exact hz_cent y hy
        have hCP : centralizer ({z} : Set G) = P.toSubgroup :=
          (eq_of_le_of_card_ge hPCz (by rw [hz8, hPcard])).symm
        have m_div8 : ∀ k : ℕ, 8 ∣ k → k ≠ 8 → k < 1800 →
            ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ k := by
          intro k hk8 hkne hkl y hy
          by_cases hy1 : y = 1
          · subst y; rw [cent_one, card_top] at hy; omega
          · have hconj := h8conj y hy1 (by rw [hy]; exact hk8)
            have heq := isConj_cent_eq y z hconj
            rw [hy, hz8] at heq
            exact hkne heq
        have conj_in_P_of_four_dvd : ∀ g : G, g ≠ 1 →
            4 ∣ Nat.card (centralizer ({g} : Set G)) →
            ∃ u ∈ P.toSubgroup, u ≠ 1 ∧ IsConj g u := by
          intro g hg1 hg4
          let Cg := centralizer ({g} : Set G)
          have h2Cg : 2 ^ 1 ∣ Nat.card Cg := by
            obtain ⟨t, ht⟩ := hg4
            exact ⟨2 * t, by rw [ht]; ring⟩
          obtain ⟨H1, hH1, _⟩ := Sylow.exists_subgroup_card_pow_succ (n := 0) h2Cg
            (H := (⊥ : Subgroup Cg)) (by simp)
          have h4Cg : 2 ^ 2 ∣ Nat.card Cg := by simpa using hg4
          obtain ⟨H2, hH2, _⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) h4Cg
            (H := H1) hH1
          let H : Subgroup G := H2.map Cg.subtype
          have hHcard : Nat.card H = 4 := by
            have hcongr := Nat.card_congr (H2.equivMapOfInjective Cg.subtype
              (Subgroup.subtype_injective _)).toEquiv
            change Nat.card H2 = Nat.card H at hcongr
            rw [← hcongr, hH2]
            decide
          have hHpg : IsPGroup 2 H :=
            isPGroup_iff_card_dvd_pow.mpr ⟨2, by rw [hHcard]; decide⟩
          obtain ⟨Q, hHQ⟩ := hHpg.exists_le_sylow
          obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G Q P
          let H' : Subgroup G := H.map (MulAut.conj t).toMonoidHom
          have hH'P : H' ≤ P.toSubgroup := by
            have hQmap : Q.toSubgroup.map (MulAut.conj t).toMonoidHom = P.toSubgroup :=
              congrArg Sylow.toSubgroup ht
            rw [← hQmap]
            exact Subgroup.map_mono hHQ
          have hH'card : Nat.card H' = 4 := by
            rw [← hHcard]
            exact (Nat.card_congr (H.equivMapOfInjective (MulAut.conj t).toMonoidHom
              (MulAut.conj t).injective).toEquiv).symm
          have hzH' : z ∈ H' := hH4 H' hH'P hH'card
          obtain ⟨w, hwH, hwz⟩ := Subgroup.mem_map.mp hzH'
          obtain ⟨w0, _, rfl⟩ := Subgroup.mem_map.mp hwH
          have hwg : g * w0.val = w0.val * g := by
            have hw0 := w0.property
            dsimp only [Cg] at hw0
            exact (mem_centralizer_singleton_iff.mp hw0).symm
          have htg_cent : (MulAut.conj t) g ∈ centralizer ({z} : Set G) := by
            rw [mem_centralizer_singleton_iff]
            have hconj_comm : (MulAut.conj t) g * (MulAut.conj t) w0.val =
                (MulAut.conj t) w0.val * (MulAut.conj t) g := by
              rw [← map_mul, ← map_mul, hwg]
            change (MulAut.conj t) g * z = z * (MulAut.conj t) g
            have hzw : (MulAut.conj t) w0.val = z := hwz
            rw [← hzw]
            exact hconj_comm
          rw [hCP] at htg_cent
          refine ⟨(MulAut.conj t) g, htg_cent, ?_, isConj_iff.mpr ⟨t, rfl⟩⟩
          intro h1
          apply hg1
          exact (MulAut.conj t).injective (h1.trans (map_one _).symm)
        have m_div20 : ∀ k : ℕ, 20 ∣ k → k < 1800 →
            ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ k := by
          intro k hk20 hkl y hy
          by_cases hy1 : y = 1
          · subst y; rw [cent_one, card_top] at hy; omega
          have hy4 : 4 ∣ Nat.card (centralizer ({y} : Set G)) := by
            rw [hy]; exact (by decide : 4 ∣ 20).trans hk20
          have hy5 : 5 ∣ Nat.card (centralizer ({y} : Set G)) := by
            rw [hy]; exact (by decide : 5 ∣ 20).trans hk20
          obtain ⟨u, huP, hu1, hconj⟩ := conj_in_P_of_four_dvd y hy1 hy4
          have hu_ord_dvd : orderOf u ∣ 8 := by
            change orderOf ((⟨u, huP⟩ : P) : G) ∣ 8
            rw [Subgroup.orderOf_coe, ← hPcard]
            exact orderOf_dvd_natCard (⟨u, huP⟩ : P)
          have hu_even : 2 ∣ orderOf u := by
            have hne1 : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu1
            have hle8 : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hu_ord_dvd
            have hposu : 0 < orderOf u := orderOf_pos u
            interval_cases ho : orderOf u
            · exact (hne1 rfl).elim
            · decide
            · exact absurd hu_ord_dvd (by decide)
            · decide
            · exact absurd hu_ord_dvd (by decide)
            · exact absurd hu_ord_dvd (by decide)
            · exact absurd hu_ord_dvd (by decide)
            · decide
          have hnot5 := not_five_dvd_cent_of_even_order hn h hx u hu_even
          rw [← isConj_cent_eq y u hconj] at hnot5
          exact hnot5 hy5
        have h_12_36_108 : ∃ k ∈ ({12, 36, 108} : Finset ℕ),
            ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ k := by
          by_contra! hall
          have hall' : ∀ k ∈ ({12, 36, 108} : Finset ℕ),
              ∃ u ∈ P.toSubgroup, Nat.card (centralizer ({u} : Set G)) = k := by
            intro k hk
            obtain ⟨y, hy⟩ := hall k hk
            have hy1 : y ≠ 1 := by
              rintro rfl; rw [cent_one, card_top] at hy
              fin_cases hk <;> omega
            have hy4 : 4 ∣ Nat.card (centralizer ({y} : Set G)) := by
              rw [hy]; fin_cases hk <;> decide
            obtain ⟨u, huP, _, hconj⟩ := conj_in_P_of_four_dvd y hy1 hy4
            exact ⟨u, huP, (isConj_cent_eq y u hconj).symm.trans hy⟩
          obtain ⟨u1, hu1P, hu1c⟩ := hall' 12 (by decide)
          obtain ⟨u2, hu2P, hu2c⟩ := hall' 36 (by decide)
          obtain ⟨u3, hu3P, hu3c⟩ := hall' 108 (by decide)
          have conj_mate : ∀ w ∈ P.toSubgroup,
              Nat.card (centralizer ({w} : Set G)) ≠ Nat.card G →
              Nat.card (centralizer ({w} : Set G)) ≠ 8 →
              ∃ w' ∈ P.toSubgroup, w' ≠ w ∧
                Nat.card (centralizer ({w'} : Set G)) = Nat.card (centralizer ({w} : Set G)) := by
            intro w hwP hwn1 hwn8
            have hw1 : w ≠ 1 := by rintro rfl; apply hwn1; rw [cent_one, card_top]
            have hwz : w ≠ z := by rintro rfl; exact hwn8 hz8
            have hnotZ : (⟨w, hwP⟩ : P) ∉ Subgroup.center P := by
              rw [hZP]
              rintro (h1 | hz')
              · exact hw1 h1
              · exact hwz hz'
            have hex_v : ∃ v : P, v * ⟨w, hwP⟩ ≠ ⟨w, hwP⟩ * v := by
              by_contra! hc
              exact hnotZ (Subgroup.mem_center_iff.mpr hc)
            obtain ⟨v, hv⟩ := hex_v
            let w' := (v : G) * w * (v : G)⁻¹
            have hw'P : w' ∈ P.toSubgroup :=
              P.toSubgroup.mul_mem (P.toSubgroup.mul_mem v.property hwP) (P.toSubgroup.inv_mem v.property)
            have hw'ne : w' ≠ w := by
              intro heq
              apply hv
              apply Subtype.ext
              change (v : G) * w = w * (v : G)
              calc
                (v : G) * w = w' * (v : G) := by simp [w']
                _ = w * (v : G) := by rw [heq]
            have hconj : IsConj w w' := isConj_iff.mpr ⟨(v : G), rfl⟩
            exact ⟨w', hw'P, hw'ne, (isConj_cent_eq w w' hconj).symm⟩
          have hxP : x ∈ P.toSubgroup := hCxP (mem_centralizer_singleton_iff.mpr rfl)
          obtain ⟨x', hx'P, hx'ne, hx'c⟩ := conj_mate x hxP (by omega) (by omega)
          obtain ⟨u1', hu1'P, hu1'ne, hu1'c⟩ := conj_mate u1 hu1P (by omega) (by omega)
          obtain ⟨u2', hu2'P, hu2'ne, hu2'c⟩ := conj_mate u2 hu2P (by omega) (by omega)
          obtain ⟨u3', hu3'P, hu3'ne, hu3'c⟩ := conj_mate u3 hu3P (by omega) (by omega)
          let c := fun g : G => Nat.card (centralizer ({g} : Set G))
          have h1c : c 1 = Nat.card G := by simp [c, cent_one]
          have hzc : c z = 8 := hz8
          have hxc : c x = 4 := hx
          have hx'c' : c x' = 4 := hx'c.trans hx
          have hu1c' : c u1 = 12 := hu1c
          have hu1'c' : c u1' = 12 := hu1'c.trans hu1c
          have hu2c' : c u2 = 36 := hu2c
          have hu2'c' : c u2' = 36 := hu2'c.trans hu2c
          have hu3c' : c u3 = 108 := hu3c
          have hu3'c' : c u3' = 108 := hu3'c.trans hu3c
          let F : Finset G := {1, z, x, x', u1, u1', u2, u2', u3, u3'}
          have hFcard : F.card = 10 := by
            have neq_of_c : ∀ a b : G, c a ≠ c b → a ≠ b := fun a b hne heq => hne (by rw [heq])
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨hx'ne.symm, neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨hu1'ne.symm, neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨neq_of_c _ _ (by omega), neq_of_c _ _ (by omega), neq_of_c _ _ (by omega),
                neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨hu2'ne.symm, neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨neq_of_c _ _ (by omega), neq_of_c _ _ (by omega)⟩)]
            rw [Finset.card_insert_of_notMem (by
              simp only [mem_singleton]; exact hu3'ne.symm)]
            simp
          have hFP : ∀ g ∈ F, g ∈ P.toSubgroup := by
            intro g hg
            simp only [F, mem_insert, mem_singleton] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact P.toSubgroup.one_mem
            · exact hzP
            · exact hxP
            · exact hx'P
            · exact hu1P
            · exact hu1'P
            · exact hu2P
            · exact hu2'P
            · exact hu3P
            · exact hu3'P
          have hinj : Function.Injective (fun g : F => (⟨g.1, hFP g.1 g.2⟩ : P.toSubgroup)) :=
            fun a b hab => Subtype.ext (congrArg (fun p : P.toSubgroup => (p : G)) hab)
          have hle := Fintype.card_le_of_injective _ hinj
          have hP8 : Fintype.card P.toSubgroup = 8 := by
            rw [← Nat.card_eq_fintype_card]
            exact hPcard
          rw [Fintype.card_coe, hFcard, hP8] at hle
          omega
        by_cases hb2 : b = 2
        · subst b
          have h1800 : 1800 ∣ Nat.card G := by
            have h25 : 25 ∣ 5 ^ c := (by decide : 25 = 5 ^ 2) ▸ pow_two_dvd hc2
            obtain ⟨t, ht⟩ := h25
            exact ⟨t, by rw [hn, ht]; ring⟩
          obtain ⟨q, hq⟩ := h1800
          have h1800' : 1800 ∣ Nat.card G := ⟨q, hq⟩
          have hq' : Nat.card G = q * 1800 := by rw [hq]; ring
          let D : Finset ℕ := {1, 2, 3, 5, 6, 10, 20, 24, 40, 50, 72, 100, 120, 200}
          have hD_dvd : ∀ d ∈ D, d ∣ 1800 := by decide
          have db := denominator_budget h D
            (fun d hd => (hD_dvd d hd).trans h1800')
            (fun d hd => by
              fin_cases hd
              · exact cent_ne_one
              · exact m2
              · exact m3
              · exact h5
              · exact m6
              · exact fun y hy => m_twopow5 y 1 1 (by decide) (by decide) (by simpa using hy)
              · exact fun y hy => m_twopow5 y 2 1 (by decide) (by decide) (by simpa using hy)
              · exact m_div8 24 (by decide) (by decide) (by decide)
              · exact fun y hy => m_twopow5 y 3 1 (by decide) (by decide) (by simpa using hy)
              · exact fun y hy => m_twopow5 y 1 2 (by decide) (by decide) (by simpa using hy)
              · exact m_div8 72 (by decide) (by decide) (by decide)
              · exact fun y hy => m_twopow5 y 2 2 (by decide) (by decide) (by simpa using hy)
              · exact m_div8 120 (by decide) (by decide) (by decide)
              · exact fun y hy => m_twopow5 y 3 2 (by decide) (by decide) (by simpa using hy))
          have hsumD : ∑ d ∈ D, Nat.card G / d = q * 4453 := by
            have hterm : ∀ d ∈ D, Nat.card G / d = q * (1800 / d) := fun d hd => by
              rw [hq', Nat.mul_div_assoc q (hD_dvd d hd)]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
              show ∑ d ∈ D, 1800 / d = 4453 by decide]
          rw [hsumD] at db
          have h32 : ∑ d ∈ (3 ^ 2).divisors, d = 13 := by decide
          have hsig_b2 : 96 * ∑ d ∈ (Nat.card G).divisors, d < 325 * Nat.card G := by
            rw [hn, sigma_835, h32]
            have h5lt : 4 * ∑ d ∈ (5 ^ c).divisors, d < 5 * 5 ^ c := by
              have := sigma_pow (by decide : Nat.Prime 5) c
              omega
            nlinarith
          linarith
        · have hb3 : 3 ≤ b := by omega
          have h5400 : 5400 ∣ Nat.card G := by
            have h27 : 27 ∣ 3 ^ b := (by decide : 27 = 3 ^ 3) ▸ pow_dvd_pow 3 hb3
            have h25 : 25 ∣ 5 ^ c := (by decide : 25 = 5 ^ 2) ▸ pow_two_dvd hc2
            obtain ⟨t3, ht3⟩ := h27
            obtain ⟨t5, ht5⟩ := h25
            exact ⟨t3 * t5, by rw [hn, ht3, ht5]; ring⟩
          obtain ⟨q, hq⟩ := h5400
          have h5400' : 5400 ∣ Nat.card G := ⟨q, hq⟩
          have hq' : Nat.card G = q * 5400 := by rw [hq]; ring
          obtain ⟨k, hkmem, hmk⟩ := h_12_36_108
          let S1 : Finset ℕ := {1, 2, 3, 5, 6}
          let S2 : Finset ℕ := {10, 20, 40, 50, 100, 200}
          let S3 : Finset ℕ := {24, 72, 120, 216, 1080}
          let S4 : Finset ℕ := {60, 180, 300, 540, 600, 900}
          let S : Finset ℕ := S1 ∪ S2 ∪ S3 ∪ S4
          have hk_not : k ∉ S := by fin_cases hkmem <;> decide
          have hS_dvd : ∀ d ∈ S, d ∣ 5400 := by decide
          have hk_dvd5400 : k ∣ 5400 := by fin_cases hkmem <;> decide
          have hS2_spec : ∀ d ∈ S2, ∃ p ∈ ({(1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2)} :
              Finset (ℕ × ℕ)), 0 < p.1 ∧ 0 < p.2 ∧ d = 2 ^ p.1 * 5 ^ p.2 := by decide
          have hS3_spec : ∀ d ∈ S3, 8 ∣ d ∧ d ≠ 8 ∧ d < 1800 := by decide
          have hS4_spec : ∀ d ∈ S4, 20 ∣ d ∧ d < 1800 := by decide
          have db := denominator_budget h (insert k S)
            (by intro d hd
                rcases mem_insert.mp hd with rfl | hd
                · exact hk_dvd5400.trans h5400'
                · exact (hS_dvd d hd).trans h5400')
            (by intro d hd
                rcases mem_insert.mp hd with rfl | hd
                · exact hmk
                · simp only [S, mem_union] at hd
                  rcases hd with ((hd | hd) | hd) | hd
                  · fin_cases hd
                    · exact cent_ne_one
                    · exact m2
                    · exact m3
                    · exact h5
                    · exact m6
                  · obtain ⟨p, _, hp1, hp2, rfl⟩ := hS2_spec d hd
                    exact fun y => m_twopow5 y p.1 p.2 hp1 hp2
                  · obtain ⟨hd8, hdne, hdlt⟩ := hS3_spec d hd
                    exact m_div8 d hd8 hdne hdlt
                  · obtain ⟨hd20, hdlt⟩ := hS4_spec d hd
                    exact m_div20 d hd20 hdlt)
          rw [sum_insert hk_not] at db
          have hsumS : ∑ d ∈ S, Nat.card G / d = q * 13552 := by
            have hterm : ∀ d ∈ S, Nat.card G / d = q * (5400 / d) := fun d hd => by
              rw [hq', Nat.mul_div_assoc q (hS_dvd d hd)]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
              show ∑ d ∈ S, 5400 / d = 13552 by decide]
          have hkdvd : Nat.card G / k ≥ q * 50 := by
            rw [hq', Nat.mul_div_assoc q hk_dvd5400]
            have hk50 : 50 ≤ 5400 / k := by fin_cases hkmem <;> decide
            exact Nat.mul_le_mul_left q hk50
          rw [hsumS] at db
          linarith
      · have m8 : ∀ y : G, Nat.card (centralizer ({y} : Set G)) ≠ 8 := by
          intro y hy
          have hy1 : y ≠ 1 := by rintro rfl; rw [cent_one, card_top] at hy; omega
          have hconj := h8conj y hy1 (by rw [hy])
          have heq_z := isConj_cent_eq y z hconj
          exact hz8 (heq_z.symm.trans hy)
        have h600 : 600 ∣ Nat.card G := by
          have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
          have h25 : 25 ∣ 5 ^ c := (by decide : 25 = 5 ^ 2) ▸ pow_two_dvd hc2
          obtain ⟨t3, ht3⟩ := h3
          obtain ⟨t5, ht5⟩ := h25
          exact ⟨t3 * t5, by rw [hn, ht3, ht5]; ring⟩
        obtain ⟨q, hq⟩ := h600
        have h600' : 600 ∣ Nat.card G := ⟨q, hq⟩
        have hq' : Nat.card G = q * 600 := by rw [hq]; ring
        let D : Finset ℕ := {1, 2, 3, 5, 6, 8, 10, 20, 40, 50, 100, 200}
        have hD_dvd : ∀ d ∈ D, d ∣ 600 := by decide
        have db := denominator_budget h D
          (fun d hd => (hD_dvd d hd).trans h600')
          (fun d hd => by
            fin_cases hd
            · exact cent_ne_one
            · exact m2
            · exact m3
            · exact h5
            · exact m6
            · exact m8
            · exact fun y hy => m_twopow5 y 1 1 (by decide) (by decide) (by simpa using hy)
            · exact fun y hy => m_twopow5 y 2 1 (by decide) (by decide) (by simpa using hy)
            · exact fun y hy => m_twopow5 y 3 1 (by decide) (by decide) (by simpa using hy)
            · exact fun y hy => m_twopow5 y 1 2 (by decide) (by decide) (by simpa using hy)
            · exact fun y hy => m_twopow5 y 2 2 (by decide) (by decide) (by simpa using hy)
            · exact fun y hy => m_twopow5 y 3 2 (by decide) (by decide) (by simpa using hy))
        have hsumD : ∑ d ∈ D, Nat.card G / d = q * 1521 := by
          have hterm : ∀ d ∈ D, Nat.card G / d = q * (600 / d) := fun d hd => by
            rw [hq', Nat.mul_div_assoc q (hD_dvd d hd)]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            show ∑ d ∈ D, 600 / d = 1521 by decide]
        rw [hsumD] at db
        linarith

end H1Part1

namespace H1Part2
open Subgroup ConjClasses ConjugacyClassSizes Finset
open scoped Classical


section Helpers

private lemma class_mul_cent {G : Type} [Group G] [Fintype G] (x : G) :
    conjClassCard (ConjClasses.mk x) * Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer]
  simp only [Nat.card_eq_fintype_card, ConjClasses.card_carrier]
  apply Nat.div_mul_cancel
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (MulAction.stabilizer (ConjAct G) x).card_subgroup_dvd_card

private lemma isConj_of_cent_eq {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x y : G}
    (hce : Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G))) :
    IsConj x y := by
  apply mk_eq_mk_iff_isConj.mp
  apply h
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer ({x} : Set G)))
  rw [class_mul_cent, hce, class_mul_cent]

private lemma cent_card_eq_of_isConj {G : Type} [Group G] [Fintype G] {x y : G}
    (hc : IsConj x y) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  have he : centralizer ({y} : Set G) = (centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom := by
    ext t
    simp only [mem_centralizer_singleton_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · intro ht
      refine ⟨g⁻¹ * t * g, ?_, by group⟩
      calc
        g⁻¹ * t * g * x = g⁻¹ * (t * (g * x * g⁻¹)) * g := by group
        _ = g⁻¹ * (t * y) * g := by rw [hg]
        _ = g⁻¹ * (y * t) * g := by rw [← ht]
        _ = g⁻¹ * ((g * x * g⁻¹) * t) * g := by rw [hg]
        _ = x * (g⁻¹ * t * g) := by group
    · rintro ⟨a, ha, rfl⟩
      calc
        g * a * g⁻¹ * y = (g * a * g⁻¹) * (g * x * g⁻¹) := by rw [hg]
        _ = g * (a * x) * g⁻¹ := by group
        _ = g * (x * a) * g⁻¹ := by rw [ha]
        _ = (g * x * g⁻¹) * (g * a * g⁻¹) := by group
        _ = y * (g * a * g⁻¹) := by rw [hg]
  rw [he]
  exact (Nat.card_congr ((centralizer ({x} : Set G)).equivMapOfInjective _
    (MulAut.conj g).injective).symm.toEquiv).symm

private lemma cent_inv_eq {G : Type} [Group G] (x : G) :
    centralizer ({x⁻¹} : Set G) = centralizer ({x} : Set G) := by
  ext g
  simp only [mem_centralizer_singleton_iff]
  constructor
  · intro hg
    calc
      g * x = (x⁻¹ * g⁻¹)⁻¹ := by group
      _ = (g⁻¹ * x⁻¹)⁻¹ := by
        have h1 : g⁻¹ * x⁻¹ = x⁻¹ * g⁻¹ := by
          calc
            g⁻¹ * x⁻¹ = g⁻¹ * (x⁻¹ * g) * g⁻¹ := by group
            _ = g⁻¹ * (g * x⁻¹) * g⁻¹ := by rw [← hg]
            _ = x⁻¹ * g⁻¹ := by group
        rw [h1]
      _ = x * g := by group
  · intro hg
    calc
      g * x⁻¹ = (x * g⁻¹)⁻¹ := by group
      _ = (g⁻¹ * x)⁻¹ := by
        have h1 : g⁻¹ * x = x * g⁻¹ := by
          calc
            g⁻¹ * x = g⁻¹ * (x * g) * g⁻¹ := by group
            _ = g⁻¹ * (g * x) * g⁻¹ := by rw [← hg]
            _ = x * g⁻¹ := by group
        rw [h1]
      _ = x⁻¹ * g := by group

private lemma zpow_comm_of_comm {M : Type*} [Group M] {a b : M} (h : a * b = b * a) (k : ℤ) :
    a * b ^ k = b ^ k * a := by
  have hinv : a * b⁻¹ = b⁻¹ * a := by
    calc
      a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by group
      _ = b⁻¹ * (a * b) * b⁻¹ := by rw [← h]
      _ = b⁻¹ * a := by group
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    calc
      a * b ^ ((n : ℤ) + 1) = (a * b ^ (n : ℤ)) * b := by rw [zpow_add_one]; group
      _ = (b ^ (n : ℤ) * a) * b := by rw [ih]
      _ = b ^ (n : ℤ) * (a * b) := by group
      _ = b ^ (n : ℤ) * (b * a) := by rw [h]
      _ = b ^ ((n : ℤ) + 1) * a := by rw [zpow_add_one]; group
  | pred n ih =>
    calc
      a * b ^ (-(n : ℤ) - 1) = (a * b ^ (-(n : ℤ))) * b⁻¹ := by rw [zpow_sub_one]; group
      _ = (b ^ (-(n : ℤ)) * a) * b⁻¹ := by rw [ih]
      _ = b ^ (-(n : ℤ)) * (a * b⁻¹) := by group
      _ = b ^ (-(n : ℤ)) * (b⁻¹ * a) := by rw [hinv]
      _ = b ^ (-(n : ℤ) - 1) * a := by rw [zpow_sub_one]; group

private lemma zpow_mod_two {M : Type*} [Group M] {x : M} (hx : x ^ 2 = 1) (k : ℤ) :
    x ^ k = x ^ (k % 2) := by
  have hk : (2 : ℤ) * (k / 2) + k % 2 = k := by omega
  nth_rw 1 [← hk]
  rw [zpow_add, zpow_mul, show x ^ (2 : ℤ) = 1 from by exact_mod_cast hx, one_zpow, one_mul]

private lemma zpow_mod_four {M : Type*} [Group M] {x : M} (hx : x ^ 4 = 1) (k : ℤ) :
    x ^ k = x ^ (k % 4) := by
  have hk : (4 : ℤ) * (k / 4) + k % 4 = k := by omega
  nth_rw 1 [← hk]
  rw [zpow_add, zpow_mul, show x ^ (4 : ℤ) = 1 from by exact_mod_cast hx, one_zpow, one_mul]

private lemma card_lt_of_lt {G : Type} [Group G] [Fintype G] {H K : Subgroup G} (hHK : H < K) :
    Nat.card H < Nat.card K := by
  have hle : H ≤ K := hHK.le
  have hne : H.subgroupOf K ≠ ⊤ := by
    intro htop
    apply hHK.ne
    apply le_antisymm hle
    intro k hk
    have : (⟨k, hk⟩ : K) ∈ H.subgroupOf K := htop ▸ mem_top _
    exact this
  have h1 : 1 < (H.subgroupOf K).index := by
    by_contra hle1
    have hpos : 0 < (H.subgroupOf K).index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
    have heq1 : (H.subgroupOf K).index = 1 := by omega
    exact hne (Subgroup.index_eq_one.mp heq1)
  have hmul := (H.subgroupOf K).card_mul_index
  have hcard : Nat.card (H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
  rw [hcard] at hmul
  have hHpos : 0 < Nat.card H := Nat.card_pos
  nlinarith

private lemma four_dvd_cent_of_involution {G : Type} [Group G] [Fintype G]
    {b c : ℕ} (hn : Nat.card G = 8 * 3^b * 5^c)
    {u : G} (hu : orderOf u = 2) :
    4 ∣ Nat.card (centralizer ({u} : Set G)) := by
  have hu2 : IsPGroup 2 (zpowers u) := by
    rw [IsPGroup.iff_card]
    exact ⟨1, by rw [Nat.card_zpowers, hu, pow_one]⟩
  obtain ⟨Q, hQ⟩ := hu2.exists_le_sylow
  have hQcard : Nat.card Q = 8 := by
    rw [Q.card_eq_multiplicity, hn]
    have hcop : Nat.Coprime 2 (3^b * 5^c) :=
      ((show Nat.Coprime 2 3 by decide).pow_right b).mul_right
        ((show Nat.Coprime 2 5 by decide).pow_right c)
    rw [mul_assoc, show (8 : ℕ) = 2^3 by decide]
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h0 : (3^b * 5^c).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => by
        have := Nat.dvd_gcd (dvd_refl 2) hd
        rw [hcop] at this; omega)
    rw [h0, add_zero, (Nat.prime_two).factorization_pow, Finsupp.single_eq_same]
  let uQ : Q := ⟨u, hQ (mem_zpowers u)⟩
  let Z := Subgroup.center Q
  by_cases huZ : uQ ∈ Z
  · have hQle : (Q : Subgroup G) ≤ centralizer ({u} : Set G) := by
      intro q hq
      rw [mem_centralizer_singleton_iff]
      exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp huZ) ⟨q, hq⟩)
    exact (show 4 ∣ 8 by decide).trans (hQcard ▸ card_dvd_of_le hQle)
  · obtain ⟨k, hk, hZcard⟩ := IsPGroup.card_center_eq_prime_pow
      (show Nat.card Q = 2^3 by omega) (by decide : 0 < 3)
    let K := Z ⊔ zpowers uQ
    have hZlt : Z < K := lt_of_le_of_ne le_sup_left (fun he =>
      huZ (he ▸ (le_sup_right : zpowers uQ ≤ K) (mem_zpowers uQ)))
    have hKcard_lt : Nat.card Z < Nat.card K := card_lt_of_lt hZlt
    have hKdvd : Nat.card K ∣ 8 := hQcard ▸ K.card_subgroup_dvd_card
    have hZ2 : 2 ∣ Nat.card Z := hZcard ▸ dvd_pow_self 2 hk.ne'
    have hZge : 2 ≤ Nat.card Z := Nat.le_of_dvd Nat.card_pos hZ2
    have h4dvd : 4 ∣ Nat.card K := by
      obtain ⟨m, hm, hm8⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hKdvd
      rw [hm8] at hKcard_lt ⊢
      have h2lt : 2 < 2^m := by omega
      have : 2 ≤ m := by
        by_contra hlt
        interval_cases m <;> omega
      exact pow_dvd_pow 2 this
    have hKle : K.map (Q : Subgroup G).subtype ≤ centralizer ({u} : Set G) := by
      rw [Subgroup.map_le_iff_le_comap]
      intro q hq
      rw [mem_comap, Subgroup.coe_subtype, mem_centralizer_singleton_iff]
      have hKcomm : K ≤ centralizer ({uQ} : Set Q) := by
        rw [sup_le_iff]
        constructor
        · intro z hz
          rw [mem_centralizer_singleton_iff]
          exact ((Subgroup.mem_center_iff.mp hz) uQ).symm
        · intro z hz
          rw [mem_centralizer_singleton_iff]
          obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hz
          group
      exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp (hKcomm hq))
    have hKin : Nat.card K = Nat.card (K.map (Q : Subgroup G).subtype) :=
      Nat.card_congr (K.equivMapOfInjective (Q : Subgroup G).subtype
        (Q : Subgroup G).subtype_injective).toEquiv
    rw [hKin] at h4dvd
    exact h4dvd.trans (card_dvd_of_le hKle)

private lemma order_four_of_eight {H : Type} [Group H] [Fintype H] (hc : Nat.card H = 8)
    (x : H) (hx : Nat.card (centralizer ({x} : Set H)) ≤ 4) : ∃ y : H, orderOf y = 4 := by
  by_contra! hn
  have sqone (y : H) : y^2 = 1 := by
    have hd := orderOf_dvd_natCard y
    rw [hc] at hd
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
    interval_cases k
    · apply orderOf_dvd_iff_pow_eq_one.mp; rw [he]; decide
    · apply orderOf_dvd_iff_pow_eq_one.mp; rw [he]; decide
    · exact (hn y he).elim
    · have hv := orderOf_pow_of_dvd (x := y) (by decide : 2 ≠ 0)
        (show 2 ∣ orderOf y by rw [he]; decide)
      exact (hn (y^2) (by rw [hv, he]; decide)).elim
  have hi (y : H) : y⁻¹ = y := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [sq] using sqone y
  have htop : centralizer ({x} : Set H) = ⊤ := top_unique fun y _ =>
    mem_centralizer_singleton_iff.mpr (by
      calc
        y * x = (y * x)⁻¹ := (hi _).symm
        _ = x * y := by rw [mul_inv_rev, hi x, hi y])
  rw [htop, card_top, hc] at hx
  omega

private lemma cycle_pow_apply {α : Type*} [Fintype α] [DecidableEq α]
    {σ p : Equiv.Perm α} (hp : p ∈ σ.cycleFactorsFinset) :
    ∀ n : ℕ, ∀ a ∈ p.support, (p ^ n) a = (σ ^ n) a ∧ (p ^ n) a ∈ p.support := by
  have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp
  intro n
  induction n with
  | zero =>
    intro a ha
    simp [ha]
  | succ n ih =>
    intro a ha
    obtain ⟨heq, hsupp⟩ := ih a ha
    have hstep : (p ^ (n + 1)) a = p ((p ^ n) a) := by
      rw [pow_succ']
      rfl
    have hstep2 : (σ ^ (n + 1)) a = σ ((σ ^ n) a) := by
      rw [pow_succ']
      rfl
    have hnext : p ((p ^ n) a) ∈ p.support := by
      have hne : p ((p ^ n) a) ≠ (p ^ n) a := Equiv.Perm.mem_support.mp hsupp
      rw [Equiv.Perm.mem_support]
      exact fun hc => hne (p.injective hc)
    refine ⟨?_, ?_⟩
    · rw [hstep, hstep2, hmem.2 _ hsupp, heq]
    · rw [hstep]; exact hnext

private lemma sign_of_pow_two_no_fixed {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h2 : σ ^ 2 = 1) (hnf : ∀ a : α, σ a ≠ a)
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hm : Odd m) :
    Equiv.Perm.sign σ = -1 := by
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun a => Equiv.Perm.mem_support.mpr (hnf a)
  have hsum : σ.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hcyc : ∀ k ∈ σ.cycleType, k = 2 := by
    intro k hk
    rw [Equiv.Perm.cycleType_def] at hk
    obtain ⟨p, hp, hpk⟩ := Multiset.mem_map.mp hk
    have hp' : p ∈ σ.cycleFactorsFinset := hp
    have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp'
    have hp2 : p ^ 2 = 1 := by
      ext x
      by_cases hx : x ∈ p.support
      · have := (cycle_pow_apply hp' 2 x hx).1
        rw [h2] at this
        exact this
      · have hpx : p x = x := by
          by_contra hne
          exact hx (Equiv.Perm.mem_support.mpr hne)
        change p (p x) = x
        rw [hpx, hpx]
    have hdvd : orderOf p ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hp2
    have hge2 : 2 ≤ #p.support := hmem.1.two_le_card_support
    rw [← hmem.1.orderOf] at hge2
    have hord2 : orderOf p = 2 := by
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    dsimp [Function.comp_def] at hpk
    rw [← hmem.1.orderOf, hord2] at hpk
    exact hpk.symm
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate_of_mem hcyc
  have hcard_cyc : Multiset.card σ.cycleType = m := by
    have hs : σ.cycleType.sum = Multiset.card σ.cycleType * 2 := by
      conv_lhs => rw [hrep]
      rw [Multiset.sum_replicate, smul_eq_mul]
    omega
  rw [Equiv.Perm.sign_of_cycleType, hsum, hcard_cyc]
  have hodd : Odd (2 * m + m) := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨3 * k + 1, by ring⟩
  exact hodd.neg_one_pow

private lemma sign_mulLeft_order_four {M : Type*} [Group M] [Fintype M]
    {r : M} (hr : orderOf r = 4) {m : ℕ} (hcard : Fintype.card M = 4 * m) (hm : Odd m) :
    Equiv.Perm.sign (MulAction.toPermHom M M r) = -1 := by
  let σ : Equiv.Perm M := MulAction.toPermHom M M r
  have hr4 : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr])
  have hr2 : r ^ 2 ≠ 1 := by
    intro h2
    have := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [hr] at this
    omega
  have hr1 : r ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hr
    omega
  have h4 : σ ^ 4 = 1 := by
    dsimp [σ]
    rw [← map_pow, hr4, map_one]
  have hnf1 : ∀ a : M, σ a ≠ a := fun a ha => by
    have h1 : r * a = 1 * a := ha.trans (one_mul a).symm
    exact hr1 (mul_right_cancel h1)
  have hnf2 : ∀ a : M, (σ ^ 2) a ≠ a := by
    intro a ha
    have h1 : r ^ 2 * a = 1 * a := by
      calc
        r ^ 2 * a = (MulAction.toPermHom M M (r ^ 2)) a := rfl
        _ = ((MulAction.toPermHom M M r) ^ 2) a := by rw [map_pow]
        _ = a := ha
        _ = 1 * a := (one_mul a).symm
    exact hr2 (mul_right_cancel h1)
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun a => Equiv.Perm.mem_support.mpr (hnf1 a)
  have hsum : σ.cycleType.sum = 4 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hcyc : ∀ k ∈ σ.cycleType, k = 4 := by
    intro k hk
    rw [Equiv.Perm.cycleType_def] at hk
    obtain ⟨p, hp, hpk⟩ := Multiset.mem_map.mp hk
    have hp' : p ∈ σ.cycleFactorsFinset := hp
    have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp'
    obtain ⟨a, ha⟩ := hmem.1.nonempty_support
    have hp4 : p ^ 4 = 1 := by
      ext x
      by_cases hx : x ∈ p.support
      · have := (cycle_pow_apply hp' 4 x hx).1
        rw [h4] at this
        exact this
      · have hpx : p x = x := by
          by_contra hne
          exact hx (Equiv.Perm.mem_support.mpr hne)
        change p (p (p (p x))) = x
        rw [hpx, hpx, hpx, hpx]
    have hp2 : p ^ 2 ≠ 1 := by
      intro h2
      have := (cycle_pow_apply hp' 2 a ha).1
      rw [h2] at this
      exact hnf2 a this.symm
    have hdvd : orderOf p ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hp4
    have hndvd2 : ¬ (orderOf p ∣ 2) := fun h2 => hp2 (orderOf_dvd_iff_pow_eq_one.mp h2)
    have hord4 : orderOf p = 4 := by
      have hle := Nat.le_of_dvd (by decide) hdvd
      interval_cases ho : orderOf p <;> simp_all
    dsimp [Function.comp_def] at hpk
    rw [← hmem.1.orderOf, hord4] at hpk
    exact hpk.symm
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 4 :=
    Multiset.eq_replicate_of_mem hcyc
  have hcard_cyc : Multiset.card σ.cycleType = m := by
    have hs : σ.cycleType.sum = Multiset.card σ.cycleType * 4 := by
      conv_lhs => rw [hrep]
      rw [Multiset.sum_replicate, smul_eq_mul]
    omega
  change Equiv.Perm.sign σ = -1
  rw [Equiv.Perm.sign_of_cycleType, hsum, hcard_cyc]
  have hodd : Odd (4 * m + m) := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨5 * k + 2, by ring⟩
  exact hodd.neg_one_pow

private lemma units_int_eq_one_or (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

private lemma card_units_int : Nat.card ℤˣ = 2 := by
  have e : ℤˣ ≃ Bool :=
    { toFun := fun u => u == 1
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by
        rcases units_int_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by
        cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma cent_ne_two {G : Type} [Group G] [Fintype G]
    (h4 : 4 ∣ Nat.card G) (x : G) : Nat.card (centralizer ({x} : Set G)) ≠ 2 := by
  intro hc
  by_cases hx : x = 1
  · subst x
    have htop : centralizer ({(1 : G)} : Set G) = ⊤ := by ext; simp [mem_centralizer_singleton_iff]
    rw [htop, card_top] at hc
    omega
  have hd := card_dvd_of_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl : x ∈ centralizer {x}))
  rw [Nat.card_zpowers, hc] at hd
  have ho : orderOf x = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hx)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) h4
    (H := zpowers x) (by rw [Nat.card_zpowers, pow_one, ho])
  have : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK
  have hKle : K ≤ centralizer ({x} : Set G) := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mul_comm' (⟨y, hy⟩ : K) ⟨x, hle (mem_zpowers x)⟩))
  have hle' := card_le_of_le hKle
  rw [hc, hK] at hle'
  omega

private lemma sum_image_le_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ∑ y ∈ s.image f, y ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hfa]
      omega
    · rw [Finset.sum_insert hfa]
      omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      omega
    omega

private lemma sum_geom_three (n : ℕ) (hn2 : 2 ≤ n) :
    2 * ∑ j ∈ Finset.Icc 2 n, 3^(n - j) = 3^(n - 1) - 1 := by
  induction n, hn2 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
    have hre : ∑ j ∈ Finset.Icc 2 k, 3 ^ (k + 1 - j) = 3 * ∑ j ∈ Finset.Icc 2 k, 3 ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this, pow_succ']
    rw [Nat.sub_self, pow_zero, mul_add, hre, mul_left_comm, ih]
    have hpow_pos : 1 ≤ 3^(k - 1) := Nat.one_le_pow _ _ (by decide)
    have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk1, pow_succ']
    set t := 3^(k - 1)
    omega

end Helpers

lemma cent_u_eq_twelve {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hb : 2 ≤ b) (hc : 0 < c) (hn : Nat.card G = 8 * 3^b * 5^c)
    (h : HasDistinctConjClassSizes G)
    (hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))))
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z : G) (hzP : z ∈ (P : Subgroup G))
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    {y : G} (hyo : orderOf y = 6) (hyc : Nat.card (centralizer ({y} : Set G)) = 6) :
    orderOf (y^3) = 2 ∧ orderOf (y^2) = 3 ∧
      Nat.card (centralizer ({y^3} : Set G)) = 12 ∧ ¬ IsConj (y^3) z ∧
      centralizer ({y^3} : Set G) ⊓ centralizer ({y^2} : Set G) = zpowers y := by
  let u := y^3
  let w := y^2
  have huo : orderOf u = 2 := by
    dsimp [u]
    rw [orderOf_pow_of_dvd (by decide) (by rw [hyo]; decide), hyo]
  have hwo : orderOf w = 3 := by
    dsimp [w]
    rw [orderOf_pow_of_dvd (by decide) (by rw [hyo]; decide), hyo]
  have hcy : centralizer ({y} : Set G) = zpowers y := by
    apply (Subgroup.eq_of_le_of_card_ge _ _).symm
    · exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (rfl : y * y = y * y))
    · rw [Nat.card_zpowers, hyo, hyc]
  have hinf : centralizer ({u} : Set G) ⊓ centralizer ({w} : Set G) = zpowers y := by
    rw [← hcy]
    ext g
    simp only [Subgroup.mem_inf, mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨hgu, hgw⟩
      have hgw' : g * w⁻¹ = w⁻¹ * g := by
        calc
          g * w⁻¹ = w⁻¹ * (w * g) * w⁻¹ := by group
          _ = w⁻¹ * (g * w) * w⁻¹ := by rw [← hgw]
          _ = w⁻¹ * g := by group
      have hyuw : y = u * w⁻¹ := by
        dsimp [u, w]
        group
      rw [hyuw]
      calc
        g * (u * w⁻¹) = (g * u) * w⁻¹ := (mul_assoc _ _ _).symm
        _ = (u * g) * w⁻¹ := by rw [hgu]
        _ = u * (g * w⁻¹) := mul_assoc _ _ _
        _ = u * (w⁻¹ * g) := by rw [hgw']
        _ = u * w⁻¹ * g := (mul_assoc _ _ _).symm
    · intro hgy
      constructor
      · dsimp [u]
        have hy3 : y^3 = y * y * y := by rw [pow_succ, pow_succ, pow_one]
        rw [hy3]
        calc
          g * (y * y * y) = (g * y) * y * y := by group
          _ = (y * g) * y * y := by rw [hgy]
          _ = y * (g * y) * y := by group
          _ = y * (y * g) * y := by rw [hgy]
          _ = y * y * (g * y) := by group
          _ = y * y * (y * g) := by rw [hgy]
          _ = y * y * y * g := by group
      · dsimp [w]
        have hy2 : y^2 = y * y := sq y
        rw [hy2]
        calc
          g * (y * y) = (g * y) * y := by group
          _ = (y * g) * y := by rw [hgy]
          _ = y * (g * y) := by group
          _ = y * (y * g) := by rw [hgy]
          _ = y * y * g := by group
  have hCu12 : Nat.card (centralizer ({u} : Set G)) = 12 := by
    let C := centralizer ({u} : Set G)
    have hyC : y ∈ C := by
      rw [mem_centralizer_singleton_iff]
      dsimp [u]
      group
    have hwC : w ∈ C := by
      dsimp [w]
      exact C.pow_mem hyC 2
    let wC : C := ⟨w, hwC⟩
    have hwCo : orderOf wC = 3 := (Subgroup.orderOf_coe wC).symm.trans hwo
    have hCwC_card : Nat.card (centralizer ({wC} : Set C)) = 6 := by
      have e : centralizer ({wC} : Set C) ≃* ↥(C ⊓ centralizer ({w} : Set G)) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, by
            change x.1.1 ∈ centralizer ({w} : Set G)
            rw [mem_centralizer_singleton_iff]
            exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp x.2)⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
            rw [mem_centralizer_singleton_iff]
            exact Subtype.ext (mem_centralizer_singleton_iff.mp x.2.2)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_mul' := fun _ _ => rfl }
      rw [Nat.card_congr e.toEquiv, hinf, Nat.card_zpowers, hyo]
    have h5ndvd : ¬ (5 ∣ Nat.card C) := by
      intro h5
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := C) 5 h5
      have hgG : orderOf (g : G) = 5 := (Subgroup.orderOf_coe g).trans hg
      have hu_in : u ∈ centralizer ({(g : G)} : Set G) := by
        rw [mem_centralizer_singleton_iff]
        exact (mem_centralizer_singleton_iff.mp g.2).symm
      have h2dvd : 2 ∣ Nat.card (centralizer ({(g : G)} : Set G)) := by
        rw [← huo, ← Nat.card_zpowers]
        exact card_dvd_of_le (zpowers_le.mpr hu_in)
      exact hodd5 (g : G) hgG h2dvd
    have h4dvd : 4 ∣ Nat.card C := four_dvd_cent_of_involution hn huo
    have h3dvd : 3 ∣ Nat.card C :=
      (show 3 ∣ 6 by decide).trans (hCwC_card ▸ (centralizer ({wC} : Set C)).card_subgroup_dvd_card)
    have h9ndvd : ¬ (9 ∣ Nat.card C) := by
      intro h9
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨R, hR, hle⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) (G := C) h9
        (H := zpowers wC) (by rw [Nat.card_zpowers, pow_one, hwCo])
      have : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq hR
      have hRle : R ≤ centralizer ({wC} : Set C) := by
        intro r hr
        rw [mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (mul_comm' (⟨r, hr⟩ : R) ⟨wC, hle (mem_zpowers wC)⟩)
      have h9dvd6 := hR ▸ card_dvd_of_le hRle
      rw [hCwC_card] at h9dvd6
      omega
    have hCdvd : Nat.card C ∣ 24 := by
      have hCG : Nat.card C ∣ Nat.card G := C.card_subgroup_dvd_card
      rw [hn] at hCG
      obtain ⟨m, hm⟩ := h4dvd
      rw [hm] at hCG h5ndvd h3dvd h9ndvd
      have hm1 : m ∣ 2 * 3^b * 5^c := by
        have : 4 * m ∣ 4 * (2 * 3^b * 5^c) := by
          calc
            4 * m ∣ 8 * 3^b * 5^c := hCG
            _ = 4 * (2 * 3^b * 5^c) := by ring
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp this
      have hm_cop5 : Nat.Coprime m (5^c) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (fun hd =>
          h5ndvd (dvd_mul_of_dvd_right hd 4))).symm
      have hm2 : m ∣ 2 * 3^b := hm_cop5.dvd_of_dvd_mul_right hm1
      have h3m : 3 ∣ m :=
        (show Nat.Coprime 3 4 by decide).dvd_of_dvd_mul_left h3dvd
      obtain ⟨k, hk⟩ := h3m
      rw [hk] at hm2 h9ndvd
      have hk3 : ¬ (3 ∣ k) := by
        intro h3k
        apply h9ndvd
        obtain ⟨t, rfl⟩ := h3k
        exact ⟨4 * t, by ring⟩
      have hk_cop3 : Nat.Coprime k (3^b) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hk3).symm
      have hk2 : k ∣ 2 := by
        have h3k_dvd : 3 * k ∣ 3 * (2 * 3^(b-1)) := by
          have hb1 : b = 1 + (b - 1) := by omega
          calc
            3 * k ∣ 2 * 3^b := hm2
            _ = 2 * 3^(1 + (b - 1)) := by rw [← hb1]
            _ = 3 * (2 * 3^(b - 1)) := by rw [pow_add, pow_one]; ring
        have hk_dvd := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h3k_dvd
        rw [mul_comm] at hk_dvd
        exact hk_cop3.dvd_of_dvd_mul_left (hk_dvd.trans (by
          rw [mul_comm, mul_comm (3^b) 2]
          exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega : b - 1 ≤ b))))
      rw [hm, hk]
      have : 4 * (3 * k) = 12 * k := by ring
      rw [this]
      exact Nat.mul_dvd_mul_left 12 hk2
    have h12dvd : 12 ∣ Nat.card C := by
      have : Nat.lcm 4 3 ∣ Nat.card C := Nat.lcm_dvd h4dvd h3dvd
      rw [show Nat.lcm 4 3 = 12 by decide] at this
      exact this
    have hCor : Nat.card C = 12 ∨ Nat.card C = 24 := by
      obtain ⟨t, ht⟩ := h12dvd
      rw [ht] at hCdvd
      have ht2 : t ∣ 2 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 12)).mp hCdvd
      have htpos : 0 < t := by
        by_contra h0
        have : t = 0 := by omega
        subst t
        have := Nat.card_pos (α := C)
        omega
      have htle : t ≤ 2 := Nat.le_of_dvd (by decide) ht2
      interval_cases t <;> omega
    rcases hCor with h12 | h24
    · exact h12
    · exfalso
      have hconj_inv : IsConj y y⁻¹ :=
        isConj_of_cent_eq h (congrArg (fun S : Subgroup G => Nat.card S) (cent_inv_eq y).symm)
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj_inv
      have hgC : g ∈ C := by
        rw [mem_centralizer_singleton_iff]
        have hgu : g * u * g⁻¹ = u⁻¹ := by
          dsimp [u]
          calc
            g * y^3 * g⁻¹ = (g * y * g⁻¹)^3 := by rw [conj_pow]
            _ = (y⁻¹)^3 := by rw [hg]
            _ = (y^3)⁻¹ := by group
        have hu_inv : u⁻¹ = u := by
          apply inv_eq_of_mul_eq_one_left
          rw [← sq]
          exact orderOf_dvd_iff_pow_eq_one.mp (by rw [huo])
        calc
          g * u = (g * u * g⁻¹) * g := by group
          _ = u * g := by rw [hgu, hu_inv]
      have hgw : g * w * g⁻¹ = w⁻¹ := by
        dsimp [w]
        calc
          g * y^2 * g⁻¹ = (g * y * g⁻¹)^2 := by rw [conj_pow]
          _ = (y⁻¹)^2 := by rw [hg]
          _ = (y^2)⁻¹ := by group
      let W := zpowers wC
      let N0 := normalizer (W : Set C)
      let gC : C := ⟨g, hgC⟩
      have hconj_w : gC * wC * gC⁻¹ = wC⁻¹ := Subtype.ext hgw
      have hconj_w' : gC⁻¹ * wC * gC = wC⁻¹ := by
        have h_inv : gC * wC⁻¹ * gC⁻¹ = wC := by
          calc
            gC * wC⁻¹ * gC⁻¹ = (gC * wC * gC⁻¹)⁻¹ := by group
            _ = (wC⁻¹)⁻¹ := by rw [hconj_w]
            _ = wC := inv_inv wC
        calc
          gC⁻¹ * wC * gC = gC⁻¹ * (gC * wC⁻¹ * gC⁻¹) * gC := by rw [h_inv]
          _ = wC⁻¹ := by group
      have hgN0 : gC ∈ N0 := by
        rw [mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
          have : gC * wC^k * gC⁻¹ = (wC⁻¹)^k := by
            change (MulAut.conj gC) (wC ^ k) = (wC⁻¹) ^ k
            rw [map_zpow]
            exact congrArg (· ^ k) hconj_w
          rw [this]
          exact mem_zpowers_iff.mpr ⟨-k, by group⟩
        · intro hx
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx
          have hx_eq : x = gC⁻¹ * (gC * x * gC⁻¹) * gC := by group
          rw [hx_eq, ← hk]
          have : gC⁻¹ * wC^k * gC = (wC⁻¹)^k := by
            have he1 : gC⁻¹ * wC^k * gC = (MulAut.conj gC⁻¹) (wC ^ k) := by
              rw [MulAut.conj_apply, inv_inv]
            rw [he1, map_zpow]
            have he2 : (MulAut.conj gC⁻¹) wC = wC⁻¹ := by
              change gC⁻¹ * wC * (gC⁻¹)⁻¹ = wC⁻¹
              simpa using hconj_w'
            rw [he2]
          rw [this]
          exact mem_zpowers_iff.mpr ⟨-k, by group⟩
      have hg_not_cent : gC ∉ centralizer ({wC} : Set C) := by
        intro hmem
        have hcomm : gC * wC = wC * gC := mem_centralizer_singleton_iff.mp hmem
        have hww : wC = wC⁻¹ := by
          calc
            wC = gC * wC * gC⁻¹ := by rw [hcomm]; group
            _ = wC⁻¹ := hconj_w
        have hw2 : wC^2 = 1 := by
          calc
            wC^2 = wC * wC := sq wC
            _ = wC * wC⁻¹ := by nth_rw 2 [hww]
            _ = 1 := mul_inv_cancel wC
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hw2
        rw [hwCo] at hdvd
        omega
      have hC_le_N0 : centralizer ({wC} : Set C) ≤ N0 := by
        calc
          centralizer ({wC} : Set C) = centralizer (W : Set C) := by
            dsimp [W]
            rw [zpowers_eq_closure, centralizer_closure]
          _ ≤ N0 := centralizer_le_normalizer (W : Set C)
      have hN0_gt : 6 < Nat.card N0 := by
        rw [← hCwC_card]
        exact card_lt_of_lt (lt_of_le_of_ne hC_le_N0 (fun he => hg_not_cent (he ▸ hgN0)))
      have hN0_dvd : Nat.card N0 ∣ 12 := by
        have hker : Nat.card W.normalizerMonoidHom.ker = 6 := by
          have e := (subgroupOfEquivOfLe (centralizer_le_normalizer (W : Set C))).toEquiv
          rw [normalizerMonoidHom_ker]
          change Nat.card (↥((centralizer (W : Set C)).subgroupOf N0)) = 6
          rw [Nat.card_congr e]
          have hCW : centralizer (W : Set C) = centralizer ({wC} : Set C) := by
            dsimp [W]
            rw [zpowers_eq_closure, centralizer_closure]
          rw [hCW, hCwC_card]
        have : IsCyclic W := isCyclic_zpowers wC
        have hAut : Nat.card (MulAut W) = 2 := by
          rw [IsCyclic.card_mulAut, Nat.card_zpowers, hwCo]
          decide
        have eqn := W.normalizerMonoidHom.ker.card_mul_index
        rw [index_ker, hker] at eqn
        have hd : Nat.card W.normalizerMonoidHom.range ∣ 2 := by
          rw [← hAut]
          exact W.normalizerMonoidHom.range.card_subgroup_dvd_card
        rw [← eqn]
        exact Nat.mul_dvd_mul_left 6 hd
      have hN0_card : Nat.card N0 = 12 := by
        have hle := Nat.le_of_dvd (by decide) hN0_dvd
        interval_cases hcard : Nat.card N0 <;> omega
      have hN0_idx : N0.index = 2 := by
        have h1 := N0.card_mul_index
        rw [hN0_card, h24] at h1
        omega
      have hN0_norm : N0.Normal := Subgroup.normal_of_index_eq_two hN0_idx
      have hW_idx : (W.subgroupOf N0).index = 4 := by
        have h1 := (W.subgroupOf N0).card_mul_index
        have hWle : W ≤ N0 := le_normalizer
        have hWc : Nat.card (W.subgroupOf N0) = 3 := by
          rw [Nat.card_congr (subgroupOfEquivOfLe hWle).toEquiv, Nat.card_zpowers, hwCo]
        rw [hWc, hN0_card] at h1
        omega
      have hWN0_norm : (W.subgroupOf N0).Normal := by
        constructor
        intro x hx n
        exact (mem_normalizer_iff.mp n.2 _).mp hx
      have hW_norm_C : W.Normal := by
        constructor
        intro x hx c
        have hxN0 : c * x * c⁻¹ ∈ N0 := hN0_norm.conj_mem x (le_normalizer hx) c
        let yN : N0 := ⟨c * x * c⁻¹, hxN0⟩
        have hyo : yN ^ 3 = 1 := by
          apply Subtype.ext
          change (c * x * c⁻¹) ^ 3 = 1
          calc
            (c * x * c⁻¹) ^ 3 = c * x ^ 3 * c⁻¹ := conj_pow
            _ = c * 1 * c⁻¹ := by
              have hx3 : x ^ 3 = 1 := by
                obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
                calc
                  (wC ^ k) ^ 3 = (wC ^ 3) ^ k := by group
                  _ = 1 ^ k := by rw [orderOf_dvd_iff_pow_eq_one.mp (by rw [hwCo])]
                  _ = 1 := one_zpow k
              rw [hx3]
            _ = 1 := by group
        have hq : QuotientGroup.mk' (W.subgroupOf N0) yN = 1 := by
          have hq3 : (QuotientGroup.mk' (W.subgroupOf N0) yN) ^ 3 = 1 := by
            rw [← map_pow, hyo, map_one]
          have hq4 : (QuotientGroup.mk' (W.subgroupOf N0) yN) ^ 4 = 1 := by
            rw [← hW_idx]
            exact pow_card_eq_one' (G := N0 ⧸ W.subgroupOf N0)
          calc
            QuotientGroup.mk' (W.subgroupOf N0) yN =
              (QuotientGroup.mk' (W.subgroupOf N0) yN) ^ 4 *
                ((QuotientGroup.mk' (W.subgroupOf N0) yN) ^ 3)⁻¹ := by group
            _ = 1 := by rw [hq4, hq3]; group
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hq
        exact hq
      have hN0_top : N0 = ⊤ := normalizer_eq_top_iff.mpr hW_norm_C
      rw [hN0_top, card_top, h24] at hN0_card
      omega
  refine ⟨huo, hwo, hCu12, ?_, hinf⟩
  intro hconj
  have hz_in_CP : z ∈ centralizer ((P : Subgroup G) : Set G) := by
    rw [hCP]
    exact mem_zpowers z
  have hPle : (P : Subgroup G) ≤ centralizer ({z} : Set G) := by
    intro p hp
    rw [mem_centralizer_singleton_iff]
    exact mem_centralizer_iff.mp hz_in_CP p hp
  have h8dvd : 8 ∣ Nat.card (centralizer ({z} : Set G)) := hP ▸ card_dvd_of_le hPle
  rw [← cent_card_eq_of_isConj hconj, hCu12] at h8dvd
  omega

lemma dihedral_sylow_and_self_norm {G : Type} [Group G] [Fintype G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3^b * 5^c)
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z : G) (hzP : z ∈ (P : Subgroup G)) (hz2 : orderOf z = 2)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    {u : G} (huP : u ∈ (P : Subgroup G)) (hu2 : orderOf u = 2) (huz : ¬ IsConj u z) :
    (∃ r : G, r ∈ (P : Subgroup G) ∧ orderOf r = 4 ∧ r^2 = z ∧ u * r * u⁻¹ = r⁻¹) ∧
      normalizer ((P : Subgroup G) : Set G) = (P : Subgroup G) := by
  have huz_ne : u ≠ z := fun he => huz (he ▸ IsConj.refl z)
  have hu_ne1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
  let uP : P := ⟨u, huP⟩
  let zP : P := ⟨z, hzP⟩
  have hzPo : orderOf zP = 2 := (Subgroup.orderOf_coe zP).symm.trans hz2
  have hz_in_CP : z ∈ centralizer ((P : Subgroup G) : Set G) := by
    rw [hCP]
    exact mem_zpowers z
  have hZeq : Subgroup.center P = zpowers zP := by
    ext ⟨a, ha⟩
    constructor
    · intro haZ
      have haCP : a ∈ centralizer ((P : Subgroup G) : Set G) := by
        rw [mem_centralizer_iff]
        intro p hp
        exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp haZ) ⟨p, hp⟩)
      rw [hCP] at haCP
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp haCP
      exact mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
    · intro haz
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp haz
      rw [← hk, Subgroup.mem_center_iff]
      intro ⟨p, hp⟩
      apply Subtype.ext
      change p * (zP ^ k).1 = (zP ^ k).1 * p
      have hzk_val : (zP ^ k).1 = z ^ k := rfl
      rw [hzk_val]
      exact zpow_comm_of_comm (mem_centralizer_iff.mp hz_in_CP p hp) k
  have hZcard : Nat.card (Subgroup.center P) = 2 := by
    rw [hZeq, Nat.card_zpowers, hzPo]
  have huP_not_Z : uP ∉ Subgroup.center P := by
    intro huZ
    rw [hZeq] at huZ
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp huZ
    have hz2' : zP ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hzPo])
    have hk_or : zP ^ k = 1 ∨ zP ^ k = zP := by
      rw [zpow_mod_two hz2' k]
      have hkmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hkmod with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    rcases hk_or with h1 | hz1
    · exact hu_ne1 (congrArg Subtype.val (hk.symm.trans h1))
    · exact huz_ne (congrArg Subtype.val (hk.symm.trans hz1))
  have hCuP_le4 : Nat.card (centralizer ({uP} : Set P)) ≤ 4 := by
    have hne_top : centralizer ({uP} : Set P) ≠ ⊤ := by
      intro htop
      apply huP_not_Z
      rw [Subgroup.mem_center_iff (G := P)]
      intro p
      have hp : p ∈ centralizer ({uP} : Set P) := htop ▸ mem_top p
      exact mem_centralizer_singleton_iff.mp hp
    have hdvd : Nat.card (centralizer ({uP} : Set P)) ∣ 8 :=
      hP ▸ (centralizer ({uP} : Set P)).card_subgroup_dvd_card
    have hlt : Nat.card (centralizer ({uP} : Set P)) < 8 := by
      rw [← hP, ← card_top (G := P)]
      exact card_lt_of_lt (lt_of_le_of_ne le_top hne_top)
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hdvd
    rw [he] at hlt ⊢
    interval_cases k <;> omega
  obtain ⟨rP, hrPo⟩ := order_four_of_eight hP uP hCuP_le4
  let r : G := rP.1
  have hrP_mem : r ∈ (P : Subgroup G) := rP.2
  have hr4 : orderOf r = 4 := (Subgroup.orderOf_coe rP).trans hrPo
  let R := zpowers rP
  have hRcard : Nat.card R = 4 := (Nat.card_zpowers rP).trans hrPo
  have hRidx : R.index = 2 := by
    have h1 := R.card_mul_index
    rw [hRcard, hP] at h1
    omega
  have hRnorm : R.Normal := Subgroup.normal_of_index_eq_two hRidx
  have hR_ord4 : ∀ a ∈ R, orderOf a = 4 → a = rP ∨ a = rP⁻¹ := by
    intro a ha ha4
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp ha
    have hrP4 : rP ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrPo])
    rw [zpow_mod_four hrP4 k] at ha4 ⊢
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hm with h0 | h1 | h2 | h3
    · rw [h0, zpow_zero, orderOf_one] at ha4; omega
    · left; rw [h1, zpow_one]
    · rw [h2] at ha4
      have hsq : (rP ^ (2 : ℤ)) ^ 2 = 1 := by
        rw [show (rP ^ (2 : ℤ)) = rP ^ 2 by norm_cast, ← pow_mul, hrP4]
      have := orderOf_dvd_iff_pow_eq_one.mpr hsq
      rw [ha4] at this
      omega
    · right
      rw [h3]
      calc
        rP ^ (3 : ℤ) = rP ^ (4 : ℤ) * rP⁻¹ := by group
        _ = rP⁻¹ := by rw [show rP ^ (4 : ℤ) = rP ^ 4 by norm_cast, hrP4, one_mul]
  have hr2_Z : rP ^ 2 ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff (G := P)]
    intro p
    have hconj_in : p * rP * p⁻¹ ∈ R := hRnorm.conj_mem rP (mem_zpowers rP) p
    have hconj_ord : orderOf (p * rP * p⁻¹) = 4 := by
      change orderOf ((MulAut.conj p) rP) = 4
      rw [MulEquiv.orderOf_eq, hrPo]
    have hsq_eq : (p * rP * p⁻¹) ^ 2 = rP ^ 2 := by
      rcases hR_ord4 _ hconj_in hconj_ord with h1 | h1
      · rw [h1]
      · rw [h1]
        have hrP4 : rP ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrPo])
        calc
          (rP⁻¹) ^ 2 = (rP ^ 4) * (rP⁻¹) ^ 2 := by rw [hrP4, one_mul]
          _ = rP ^ 2 := by group
    calc
      p * rP ^ 2 = (p * rP ^ 2 * p⁻¹) * p := by group
      _ = (p * rP * p⁻¹) ^ 2 * p := by rw [conj_pow]
      _ = rP ^ 2 * p := by rw [hsq_eq]
  have hr2_eq_z : r ^ 2 = z := by
    have hr2_in : rP ^ 2 ∈ zpowers zP := hZeq ▸ hr2_Z
    have hr2_ord : orderOf (rP ^ 2) = 2 := by
      rw [orderOf_pow_of_dvd (by decide) (by rw [hrPo]; decide), hrPo]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hr2_in
    have hz2' : zP ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hzPo])
    rw [zpow_mod_two hz2' k] at hk
    have hkmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hkmod with h0 | h1
    · rw [h0, zpow_zero] at hk
      rw [← hk, orderOf_one] at hr2_ord
      omega
    · rw [h1, zpow_one] at hk
      exact congrArg Subtype.val hk.symm
  have hu_not_R : uP ∉ R := by
    intro huR
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp huR
    have hrP4 : rP ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrPo])
    rw [zpow_mod_four hrP4 k] at hk
    have huPo : orderOf uP = 2 := (Subgroup.orderOf_coe uP).symm.trans hu2
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hm with h0 | h1 | h2 | h3
    · rw [h0, zpow_zero] at hk
      rw [← hk, orderOf_one] at huPo
      omega
    · rw [h1, zpow_one] at hk
      rw [← hk, hrPo] at huPo
      omega
    · rw [h2] at hk
      have hur2 : uP = rP ^ 2 := by
        rw [← hk]
        norm_cast
      have : u = r ^ 2 := congrArg Subtype.val hur2
      rw [hr2_eq_z] at this
      exact huz_ne this
    · rw [h3] at hk
      have huP_inv : uP = rP⁻¹ := by
        rw [← hk]
        calc
          rP ^ (3 : ℤ) = rP ^ (4 : ℤ) * rP⁻¹ := by group
          _ = rP⁻¹ := by rw [show rP ^ (4 : ℤ) = rP ^ 4 by norm_cast, hrP4, one_mul]
      rw [huP_inv, orderOf_inv, hrPo] at huPo
      omega
  have hRu_top : R ⊔ zpowers uP = ⊤ := by
    let Ru : Subgroup P := R ⊔ zpowers uP
    have hRlt : R < Ru := lt_of_le_of_ne le_sup_left (fun he =>
      hu_not_R (he ▸ (le_sup_right : zpowers uP ≤ Ru) (mem_zpowers uP)))
    have hlt : 4 < Nat.card ↥Ru := hRcard ▸ card_lt_of_lt hRlt
    have hdvd : Nat.card ↥Ru ∣ 8 := hP ▸ Ru.card_subgroup_dvd_card
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hcard8 : Nat.card ↥Ru = 8 := by
      set n := Nat.card ↥Ru
      interval_cases n <;> omega
    exact Subgroup.eq_top_of_card_eq Ru (hcard8.trans hP.symm)
  have hur_inv : u * r * u⁻¹ = r⁻¹ := by
    have hconj_in : uP * rP * uP⁻¹ ∈ R := hRnorm.conj_mem rP (mem_zpowers rP) uP
    have hconj_ord : orderOf (uP * rP * uP⁻¹) = 4 := by
      change orderOf ((MulAut.conj uP) rP) = 4
      rw [MulEquiv.orderOf_eq, hrPo]
    rcases hR_ord4 _ hconj_in hconj_ord with h_eq | h_inv
    · exfalso
      have hcomm : rP * uP = uP * rP := by
        calc
          rP * uP = uP * rP * uP⁻¹ * uP := by rw [h_eq]
          _ = uP * rP := by group
      have hle_cent : R ⊔ zpowers uP ≤ centralizer ({uP} : Set P) := by
        rw [sup_le_iff]
        exact ⟨zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hcomm),
          zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (rfl : uP * uP = uP * uP))⟩
      rw [hRu_top] at hle_cent
      have htop_cent : centralizer ({uP} : Set P) = ⊤ := top_unique hle_cent
      rw [htop_cent, card_top, hP] at hCuP_le4
      omega
    · exact congrArg Subtype.val h_inv
  refine ⟨⟨r, hrP_mem, hr4, hr2_eq_z, hur_inv⟩, ?_⟩
  have hP_nonR_sq : ∀ p : P, p ∉ R → p ^ 2 = 1 := by
    intro p hp
    have hcos : QuotientGroup.mk' R p = QuotientGroup.mk' R uP := by
      have hcardQ : Nat.card (P ⧸ R) = 2 := hRidx
      have huQ : QuotientGroup.mk' R uP ≠ 1 := by
        rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact hu_not_R
      have hpQ : QuotientGroup.mk' R p ≠ 1 := by
        rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact hp
      have htwo := (Nat.card_eq_two_iff' (1 : P ⧸ R)).mp hcardQ
      exact htwo.unique hpQ huQ
    have hmem : uP⁻¹ * p ∈ R := by
      rw [← QuotientGroup.ker_mk' R, MonoidHom.mem_ker, map_mul, map_inv, hcos]
      group
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
    have hp_eq : p = uP * rP ^ k := by
      calc
        p = uP * (uP⁻¹ * p) := by group
        _ = uP * rP ^ k := by rw [← hk]
    have hconj_r : uP * rP * uP⁻¹ = rP⁻¹ := Subtype.ext hur_inv
    have hconj_rk : uP * rP ^ k * uP⁻¹ = rP ^ (-k) := by
      change (MulAut.conj uP) (rP ^ k) = rP ^ (-k)
      rw [map_zpow]
      calc
        ((MulAut.conj uP) rP) ^ k = (rP⁻¹) ^ k := congrArg (· ^ k) hconj_r
        _ = rP ^ (-k) := by group
    have huP2 : uP ^ 2 = 1 := Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]))
    have huP_inv : uP⁻¹ = uP := inv_eq_of_mul_eq_one_left (by rw [← sq, huP2])
    rw [hp_eq, sq]
    calc
      (uP * rP ^ k) * (uP * rP ^ k) = (uP * rP ^ k * uP⁻¹) * (uP * uP) * rP ^ k := by group
      _ = rP ^ (-k) * (uP ^ 2) * rP ^ k := by rw [hconj_rk, sq]
      _ = 1 := by rw [huP2]; group
  have hAut_le : Nat.card (MulAut P) ≤ 8 := by
    let S1 : Finset P := {rP, rP⁻¹}
    let S2 : Finset P := Finset.univ.filter (fun p : P => p ∉ R)
    let Φ : MulAut P → S1 × S2 := fun f =>
      (⟨f rP, by
        have hfo : orderOf (f rP) = 4 := (MulEquiv.orderOf_eq f rP).trans hrPo
        have hfR : f rP ∈ R := by
          by_contra hnot
          have h2 := hP_nonR_sq (f rP) hnot
          have := orderOf_dvd_iff_pow_eq_one.mpr h2
          rw [hfo] at this
          omega
        rcases hR_ord4 (f rP) hfR hfo with h1 | h1 <;> simp [S1, h1]⟩,
       ⟨f uP, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]
        intro hfR
        have huPo : orderOf (f uP) = 2 :=
          (MulEquiv.orderOf_eq f uP).trans ((Subgroup.orderOf_coe uP).symm.trans hu2)
        have hfz_in : f uP ∈ zpowers zP := by
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hfR
          have hrP4 : rP ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrPo])
          rw [zpow_mod_four hrP4 k] at hk
          have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          rcases hm with h0 | h1 | h2 | h3
          · rw [h0, zpow_zero] at hk; rw [← hk, orderOf_one] at huPo; omega
          · rw [h1, zpow_one] at hk; rw [← hk, hrPo] at huPo; omega
          · rw [h2] at hk
            have hzP_eq : zP = rP ^ (2 : ℤ) := Subtype.ext (by
              calc
                z = r ^ 2 := hr2_eq_z.symm
                _ = (rP ^ (2 : ℤ)).1 := by norm_cast)
            rw [← hk, ← hzP_eq]
            exact mem_zpowers zP
          · rw [h3] at hk
            have : f uP = rP⁻¹ := by
              rw [← hk]
              calc
                rP ^ (3 : ℤ) = rP ^ (4 : ℤ) * rP⁻¹ := by group
                _ = rP⁻¹ := by rw [show rP ^ (4 : ℤ) = rP ^ 4 by norm_cast, hrP4, one_mul]
            rw [this, orderOf_inv, hrPo] at huPo
            omega
        have hfu_Z : f uP ∈ Subgroup.center P := hZeq ▸ hfz_in
        apply huP_not_Z
        rw [Subgroup.mem_center_iff (G := P)]
        intro p
        apply f.injective
        rw [map_mul, map_mul]
        exact (Subgroup.mem_center_iff.mp hfu_Z) (f p)⟩)
    have hΦ_inj : Function.Injective Φ := by
      intro f1 f2 heq
      have hr_eq : f1 rP = f2 rP := congrArg (fun p => p.1.1) heq
      have hu_eq : f1 uP = f2 uP := congrArg (fun p => p.2.1) heq
      ext x
      have hx : x ∈ R ⊔ zpowers uP := hRu_top ▸ mem_top x
      have hagree : R ⊔ zpowers uP ≤ f1.toMonoidHom.eqLocus f2.toMonoidHom := by
        rw [sup_le_iff]
        constructor
        · rw [zpowers_le]
          exact hr_eq
        · rw [zpowers_le]
          exact hu_eq
      exact congrArg Subtype.val (hagree hx)
    have hS1 : Fintype.card S1 ≤ 2 := by
      rw [Fintype.card_coe]
      exact Finset.card_le_two
    have hS2 : Fintype.card S2 = 4 := by
      rw [Fintype.card_coe]
      have hpart : #S2 + #(Finset.univ.filter (fun p : P => p ∈ R)) = Fintype.card P := by
        rw [← Finset.card_univ, add_comm]
        exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p : P => p ∈ R)
      have hRfin : #(Finset.univ.filter (fun p : P => p ∈ R)) = Nat.card R := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        rfl
      rw [hRfin, hRcard, ← Nat.card_eq_fintype_card, hP] at hpart
      omega
    have hcard_le := Nat.card_le_card_of_injective Φ hΦ_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := S1),
      Nat.card_eq_fintype_card (α := S2), hS2] at hcard_le
    nlinarith
  let N := normalizer ((P : Subgroup G) : Set G)
  have hN_le16 : Nat.card N ≤ 16 := by
    have hker : Nat.card (P : Subgroup G).normalizerMonoidHom.ker = 2 := by
      have e := (subgroupOfEquivOfLe (centralizer_le_normalizer ((P : Subgroup G) : Set G))).toEquiv
      rw [normalizerMonoidHom_ker]
      change Nat.card (↥((centralizer ((P : Subgroup G) : Set G)).subgroupOf N)) = 2
      rw [Nat.card_congr e, hCP, Nat.card_zpowers, hz2]
    have eqn := (P : Subgroup G).normalizerMonoidHom.ker.card_mul_index
    rw [index_ker, hker] at eqn
    have hrange : Nat.card (P : Subgroup G).normalizerMonoidHom.range ≤ 8 :=
      (Nat.card_le_card_of_injective _ (P : Subgroup G).normalizerMonoidHom.range.subtype_injective).trans hAut_le
    rw [← eqn]
    exact Nat.mul_le_mul_left 2 hrange
  have hP_le_N : (P : Subgroup G) ≤ N := le_normalizer
  have h8dvd : 8 ∣ Nat.card N := hP ▸ card_dvd_of_le hP_le_N
  have hNdvd : Nat.card N ∣ 8 * 3^b * 5^c := hn ▸ N.card_subgroup_dvd_card
  obtain ⟨m, hm⟩ := h8dvd
  rw [hm] at hNdvd hN_le16
  have hm_dvd : m ∣ 3^b * 5^c := by
    have : 8 * m ∣ 8 * (3^b * 5^c) := by
      calc
        8 * m ∣ 8 * 3^b * 5^c := hNdvd
        _ = 8 * (3^b * 5^c) := by ring
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp this
  have hm_odd : Odd m := by
    have hodd_prod : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
    exact hodd_prod.of_dvd_nat hm_dvd
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst m
    have := Nat.card_pos (α := N)
    omega
  have hm1 : m = 1 := by
    obtain ⟨k, rfl⟩ := hm_odd
    omega
  rw [hm1, mul_one] at hm
  exact (Subgroup.eq_of_le_of_card_ge hP_le_N (by rw [hP, hm])).symm

lemma index_two_subgroup_and_split {G : Type} [Group G] [Fintype G] {b c : ℕ}
    (hc : 0 < c) (hn : Nat.card G = 8 * 3^b * 5^c)
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z : G) (hzP : z ∈ (P : Subgroup G)) (hz2 : orderOf z = 2)
    (u r : G) (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hrz : r^2 = z) (hur : u * r * u⁻¹ = r⁻¹) (huz : ¬ IsConj u z) :
    let v := u * r
    ∃ N : Subgroup G, N.Normal ∧ N.index = 2 ∧ u ∉ N ∧
      ((∃ K : Subgroup G, K.Normal ∧ Nat.card K = 3^b * 5^c) ∨
        (∃ (hv : v ∈ N) (hz : z ∈ N), IsConj (⟨v, hv⟩ : N) (⟨z, hz⟩ : N))) := by
  dsimp only
  let R := zpowers r
  let φ : G →* Equiv.Perm (G ⧸ R) := MulAction.toPermHom G (G ⧸ R)
  let s : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]))
  have hsu : s u = -1 := by
    have h2 : (φ u) ^ 2 = 1 := by
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]), map_one]
    have hnf : ∀ q : G ⧸ R, φ u q ≠ q := by
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : g⁻¹ * u * g ∈ R := by
        change QuotientGroup.mk (u * g) = QuotientGroup.mk g at hq
        rw [QuotientGroup.eq] at hq
        simpa [mul_assoc, hu_inv] using hq
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
      have hr4' : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr4])
      rw [zpow_mod_four hr4' k] at hk
      have ho : orderOf (g⁻¹ * u * g) = 2 := by
        have he1 : g⁻¹ * u * g = (MulAut.conj g⁻¹) u := by rw [MulAut.conj_apply, inv_inv]
        rw [he1, MulEquiv.orderOf_eq, hu2]
      have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hm with h0 | h1 | h2' | h3
      · rw [h0, zpow_zero] at hk; rw [← hk, orderOf_one] at ho; omega
      · rw [h1, zpow_one] at hk; rw [← hk, hr4] at ho; omega
      · rw [h2'] at hk
        have hguz : g⁻¹ * u * g = z := by
          rw [← hk, ← hrz]
          norm_cast
        exact huz (isConj_iff.mpr ⟨g⁻¹, by simpa [mul_assoc] using hguz⟩)
      · rw [h3] at hk
        have hinv : g⁻¹ * u * g = r⁻¹ := by
          rw [← hk]
          calc
            r ^ (3 : ℤ) = r ^ (4 : ℤ) * r⁻¹ := by group
            _ = r⁻¹ := by rw [show r ^ (4 : ℤ) = r ^ 4 by norm_cast, hr4', one_mul]
        rw [hinv, orderOf_inv, hr4] at ho
        omega
    have hcard_q : Fintype.card (G ⧸ R) = 2 * (3^b * 5^c) := by
      rw [← Nat.card_eq_fintype_card]
      have h1 := R.index_mul_card
      change Nat.card (G ⧸ R) * Nat.card R = Nat.card G at h1
      rw [Nat.card_zpowers, hr4, hn] at h1
      have hmul : 8 * 3^b * 5^c = (2 * (3^b * 5^c)) * 4 := by ring
      rw [hmul] at h1
      omega
    have hodd : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
    exact sign_of_pow_two_no_fixed h2 hnf hcard_q hodd
  let N := s.ker
  have hNnorm : N.Normal := inferInstance
  have hu_not_N : u ∉ N := by
    intro huN
    rw [MonoidHom.mem_ker] at huN
    rw [hsu] at huN
    exact absurd huN (by decide)
  have hNidx : N.index = 2 := by
    have hrange : s.range = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      rcases units_int_eq_one_or x with rfl | rfl
      · exact ⟨1, map_one s⟩
      · exact ⟨u, hsu⟩
    rw [index_ker, hrange, card_top, card_units_int]
  have hNcard : Nat.card N = 4 * (3^b * 5^c) := by
    have h1 := N.card_mul_index
    rw [hNidx, hn] at h1
    have hmul : 8 * 3^b * 5^c = (4 * (3^b * 5^c)) * 2 := by ring
    rw [hmul] at h1
    omega
  have hz_in_N : z ∈ N := by
    rw [MonoidHom.mem_ker, ← hrz, map_pow]
    rcases units_int_eq_one_or (s r) with h1 | h1 <;> simp [h1]
  have hr_or_v : r ∈ N ∨ (u * r) ∈ N := by
    by_cases hrN : r ∈ N
    · exact Or.inl hrN
    · right
      rw [MonoidHom.mem_ker, map_mul, hsu]
      have hsr : s r = -1 := by
        rcases units_int_eq_one_or (s r) with h1 | h1
        · exact absurd (MonoidHom.mem_ker.mpr h1) hrN
        · exact h1
      rw [hsr]
      decide
  have lift_K_of_index_two :
      ∀ N1 : Subgroup N, N1.Normal → N1.index = 2 →
        ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 3^b * 5^c := by
    intro N1 hN1_norm hN1_idx
    have hN1_card : Nat.card N1 = 2 * (3^b * 5^c) := by
      have h1 := N1.card_mul_index
      rw [hN1_idx, hNcard] at h1
      have hmul : 4 * (3^b * 5^c) = (2 * (3^b * 5^c)) * 2 := by ring
      rw [hmul] at h1
      omega
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := N1) 2
      (by rw [hN1_card]; exact dvd_mul_right 2 _)
    let ψ : N1 →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom N1 N1)
    have hψt : ψ t = -1 := by
      have h2 : (MulAction.toPermHom N1 N1 t) ^ 2 = 1 := by
        rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [ht]), map_one]
      have ht1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
      have hnf : ∀ a : N1, (MulAction.toPermHom N1 N1 t) a ≠ a := by
        intro a ha
        change t * a = a at ha
        exact ht1 (mul_right_cancel (ha.trans (one_mul a).symm))
      have hcard_N1 : Fintype.card N1 = 2 * (3^b * 5^c) := by
        rw [← Nat.card_eq_fintype_card, hN1_card]
      have hodd : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
      exact sign_of_pow_two_no_fixed h2 hnf hcard_N1 hodd
    let K1 := ψ.ker
    have hK1_idx : K1.index = 2 := by
      have hrange : ψ.range = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro x
        rcases units_int_eq_one_or x with rfl | rfl
        · exact ⟨1, map_one ψ⟩
        · exact ⟨t, hψt⟩
      rw [index_ker, hrange, card_top, card_units_int]
    have hK1_card : Nat.card K1 = 3^b * 5^c := by
      have h1 := K1.card_mul_index
      rw [hK1_idx, hN1_card] at h1
      omega
    let K : Subgroup G := (K1.map N1.subtype).map N.subtype
    have hKcard : Nat.card K = 3^b * 5^c := by
      have e1 := Nat.card_congr (K1.equivMapOfInjective N1.subtype N1.subtype_injective).toEquiv
      have e2 := Nat.card_congr ((K1.map N1.subtype).equivMapOfInjective N.subtype N.subtype_injective).toEquiv
      rw [← e2, ← e1, hK1_card]
    have hK_char : ∀ g ∈ N, g ∈ K ↔ Odd (orderOf g) := by
      intro g hgN
      constructor
      · intro hgK
        have hd : orderOf g ∣ Nat.card K := by
          have hgK' : orderOf (⟨g, hgK⟩ : K) = orderOf g := (Subgroup.orderOf_coe ⟨g, hgK⟩).symm
          rw [← hgK']
          exact orderOf_dvd_natCard (⟨g, hgK⟩ : K)
        rw [hKcard] at hd
        have hodd : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
        exact hodd.of_dvd_nat hd
      · intro hodd
        let gN : N := ⟨g, hgN⟩
        have hgNo : orderOf gN = orderOf g := (Subgroup.orderOf_coe gN).symm
        have hgN_in_N1 : gN ∈ N1 := by
          have hq1 : QuotientGroup.mk' N1 gN = 1 := by
            have hq2 : (QuotientGroup.mk' N1 gN) ^ 2 = 1 := by
              rw [← hN1_idx]
              exact pow_card_eq_one' (G := N ⧸ N1)
            have hqord : (QuotientGroup.mk' N1 gN) ^ orderOf gN = 1 := by
              rw [← map_pow, pow_orderOf_eq_one, map_one]
            obtain ⟨m, hm⟩ := hodd
            have hm' : orderOf gN = 2 * m + 1 := by rw [hgNo, hm]
            rw [hm', pow_add, pow_one, pow_mul, hq2, one_pow, one_mul] at hqord
            exact hqord
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hq1
          exact hq1
        let gN1 : N1 := ⟨gN, hgN_in_N1⟩
        have hgN1o : orderOf gN1 = orderOf g := (Subgroup.orderOf_coe gN1).symm.trans hgNo
        have hgN1_in_K1 : gN1 ∈ K1 := by
          have hq1 : QuotientGroup.mk' K1 gN1 = 1 := by
            have hq2 : (QuotientGroup.mk' K1 gN1) ^ 2 = 1 := by
              rw [← hK1_idx]
              exact pow_card_eq_one' (G := N1 ⧸ K1)
            have hqord : (QuotientGroup.mk' K1 gN1) ^ orderOf gN1 = 1 := by
              rw [← map_pow, pow_orderOf_eq_one, map_one]
            obtain ⟨m, hm⟩ := hodd
            have hm' : orderOf gN1 = 2 * m + 1 := by rw [hgN1o, hm]
            rw [hm', pow_add, pow_one, pow_mul, hq2, one_pow, one_mul] at hqord
            exact hqord
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hq1
          exact hq1
        exact ⟨gN, ⟨gN1, hgN1_in_K1, rfl⟩, rfl⟩
    have hKN : K.Normal := by
      constructor
      intro k hk a
      have hkN : k ∈ N := by
        obtain ⟨kN, _, rfl⟩ := hk
        exact kN.2
      have hconjN : a * k * a⁻¹ ∈ N := hNnorm.conj_mem k hkN a
      rw [hK_char _ hconjN]
      have hord_eq : orderOf (a * k * a⁻¹) = orderOf k := by
        change orderOf ((MulAut.conj a) k) = orderOf k
        exact MulEquiv.orderOf_eq _ k
      rw [hord_eq]
      exact (hK_char k hkN).mp hk
    exact ⟨K, hKN, hKcard⟩
  refine ⟨N, hNnorm, hNidx, hu_not_N, ?_⟩
  rcases hr_or_v with hrN | hvN
  · left
    let ψ : N →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom N N)
    have hrNo : orderOf (⟨r, hrN⟩ : N) = 4 := (Subgroup.orderOf_coe ⟨r, hrN⟩).symm.trans hr4
    have hψr : ψ ⟨r, hrN⟩ = -1 := by
      have hcard_N : Fintype.card N = 4 * (3^b * 5^c) := by
        rw [← Nat.card_eq_fintype_card, hNcard]
      have hodd : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
      dsimp [ψ]
      convert sign_mulLeft_order_four hrNo hcard_N hodd
    let N1 := ψ.ker
    have hN1_idx : N1.index = 2 := by
      have hrange : ψ.range = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro x
        rcases units_int_eq_one_or x with rfl | rfl
        · exact ⟨1, map_one ψ⟩
        · exact ⟨⟨r, hrN⟩, hψr⟩
      rw [index_ker, hrange, card_top, card_units_int]
    exact lift_K_of_index_two N1 inferInstance hN1_idx
  · by_cases hconj : IsConj (⟨u * r, hvN⟩ : N) (⟨z, hz_in_N⟩ : N)
    · exact Or.inr ⟨hvN, hz_in_N, hconj⟩
    · left
      let vN : N := ⟨u * r, hvN⟩
      let zN : N := ⟨z, hz_in_N⟩
      have hv_sq : (u * r) ^ 2 = 1 := by
        rw [sq]
        calc
          (u * r) * (u * r) = (u * r * u⁻¹) * r := by rw [hu_inv]; group
          _ = r⁻¹ * r := by rw [hur]
          _ = 1 := inv_mul_cancel r
      have hv_ne1 : u * r ≠ 1 := by
        intro h1
        have : u = r⁻¹ := eq_inv_of_mul_eq_one_left h1
        rw [this, orderOf_inv, hr4] at hu2
        omega
      have hvNo : orderOf vN = 2 := by
        have hdvd : orderOf vN ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext hv_sq)
        have hne1 : vN ≠ 1 := fun h1 => hv_ne1 (congrArg Subtype.val h1)
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hne1' : orderOf vN ≠ 1 := mt orderOf_eq_one_iff.mp hne1
        have hpos := orderOf_pos vN
        omega
      have hvN_inv : vN⁻¹ = vN :=
        inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hvNo]))
      have hzNo : orderOf zN = 2 := (Subgroup.orderOf_coe zN).symm.trans hz2
      let ZN := zpowers zN
      let φN : N →* Equiv.Perm (N ⧸ ZN) := MulAction.toPermHom N (N ⧸ ZN)
      let ψ : N →* ℤˣ := Equiv.Perm.sign.comp φN
      have hψv : ψ vN = -1 := by
        have h2 : (φN vN) ^ 2 = 1 := by
          rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [hvNo]), map_one]
        have hnf : ∀ q : N ⧸ ZN, φN vN q ≠ q := by
          intro q hq
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          have hg : g⁻¹ * vN * g ∈ ZN := by
            change QuotientGroup.mk (vN * g) = QuotientGroup.mk g at hq
            rw [QuotientGroup.eq] at hq
            simpa [mul_assoc, hvN_inv] using hq
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
          have hz2' : zN ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hzNo])
          rw [zpow_mod_two hz2' k] at hk
          have ho : orderOf (g⁻¹ * vN * g) = 2 := by
            have he1 : g⁻¹ * vN * g = (MulAut.conj g⁻¹) vN := by rw [MulAut.conj_apply, inv_inv]
            rw [he1, MulEquiv.orderOf_eq, hvNo]
          have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hm with h0 | h1
          · rw [h0, zpow_zero] at hk; rw [← hk, orderOf_one] at ho; omega
          · rw [h1, zpow_one] at hk
            exact hconj (isConj_iff.mpr ⟨g⁻¹, by simpa [vN, zN, mul_assoc] using hk.symm⟩)
        have hcard_q : Fintype.card (N ⧸ ZN) = 2 * (3^b * 5^c) := by
          rw [← Nat.card_eq_fintype_card]
          have h1 := ZN.index_mul_card
          change Nat.card (N ⧸ ZN) * Nat.card ZN = Nat.card N at h1
          rw [Nat.card_zpowers, hzNo, hNcard] at h1
          omega
        have hodd : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
        exact sign_of_pow_two_no_fixed h2 hnf hcard_q hodd
      let N1 := ψ.ker
      have hN1_idx : N1.index = 2 := by
        have hrange : ψ.range = ⊤ := by
          rw [Subgroup.eq_top_iff']
          intro x
          rcases units_int_eq_one_or x with rfl | rfl
          · exact ⟨1, map_one ψ⟩
          · exact ⟨vN, hψv⟩
        rw [index_ker, hrange, card_top, card_units_int]
      exact lift_K_of_index_two N1 inferInstance hN1_idx

private lemma cent_v_ne_four {G : Type} [Group G] [Fintype G] {b c : ℕ}
    (hc : 0 < c)
    (hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))))
    (z : G) (hz2 : orderOf z = 2)
    {v : G} (hv_sq : v ^ 2 = 1) (hvzo : orderOf (v * z) = 2)
    (K : Subgroup G) (hKN : K.Normal) (hKcard : Nat.card K = 3^b * 5^c) :
    Nat.card (centralizer ({v} : Set G)) ≠ 4 := by
  intro hv4
  have hK_inf_v : K ⊓ centralizer ({v} : Set G) = ⊥ := by
    let Kv : Subgroup G := K ⊓ centralizer ({v} : Set G)
    apply Subgroup.eq_bot_of_card_eq Kv
    have hd1 : Nat.card ↥Kv ∣ 3^b * 5^c :=
      hKcard ▸ card_dvd_of_le (inf_le_left : Kv ≤ K)
    have hd2 : Nat.card ↥Kv ∣ 4 :=
      hv4 ▸ card_dvd_of_le (inf_le_right : Kv ≤ centralizer ({v} : Set G))
    have hcop : Nat.Coprime (3^b * 5^c) 4 :=
      ((show Nat.Coprime 3 4 by decide).pow_left b).mul_left
        ((show Nat.Coprime 5 4 by decide).pow_left c)
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hd2)
  let f : K → K := fun k => ⟨k.1⁻¹ * (v * k.1 * v⁻¹), K.mul_mem (K.inv_mem k.2) (hKN.conj_mem k.1 k.2 v)⟩
  have hf_inj : Function.Injective f := by
    intro k1 k2 heq
    have hval : k1.1⁻¹ * (v * k1.1 * v⁻¹) = k2.1⁻¹ * (v * k2.1 * v⁻¹) := congrArg Subtype.val heq
    have hcomm : v * (k2.1 * k1.1⁻¹) = (k2.1 * k1.1⁻¹) * v := by
      calc
        v * (k2.1 * k1.1⁻¹) = (v * k2.1 * v⁻¹) * (v * k1.1⁻¹ * v⁻¹) * v := by group
        _ = k2.1 * (k2.1⁻¹ * (v * k2.1 * v⁻¹)) * (k1.1⁻¹ * (v * k1.1 * v⁻¹))⁻¹ * k1.1⁻¹ * v := by group
        _ = k2.1 * (k1.1⁻¹ * (v * k1.1 * v⁻¹)) * (k1.1⁻¹ * (v * k1.1 * v⁻¹))⁻¹ * k1.1⁻¹ * v := by rw [← hval]
        _ = (k2.1 * k1.1⁻¹) * v := by group
    have hmem : k2.1 * k1.1⁻¹ ∈ K ⊓ centralizer ({v} : Set G) :=
      ⟨K.mul_mem k2.2 (K.inv_mem k1.2), mem_centralizer_singleton_iff.mpr hcomm.symm⟩
    rw [hK_inf_v, mem_bot] at hmem
    exact Subtype.ext (eq_of_mul_inv_eq_one hmem).symm
  have hf_surj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩ |>.2
  have hv_inverts_K : ∀ k ∈ K, v * k * v⁻¹ = k⁻¹ := by
    intro k hk
    obtain ⟨a, ha⟩ := hf_surj ⟨k, hk⟩
    have ha_val : a.1⁻¹ * (v * a.1 * v⁻¹) = k := congrArg Subtype.val ha
    calc
      v * k * v⁻¹ = v * (a.1⁻¹ * (v * a.1 * v⁻¹)) * v⁻¹ := by rw [ha_val]
      _ = (v * a.1⁻¹ * v⁻¹) * (v ^ (2 : ℤ) * a.1 * v ^ (-2 : ℤ)) := by group
      _ = (v * a.1⁻¹ * v⁻¹) * a.1 := by
        have hv2z : v ^ (2 : ℤ) = 1 := by exact_mod_cast hv_sq
        have hvm2 : v ^ (-2 : ℤ) = 1 := by rw [zpow_neg, hv2z, inv_one]
        rw [hv2z, hvm2]; group
      _ = (a.1⁻¹ * (v * a.1 * v⁻¹))⁻¹ := by group
      _ = k⁻¹ := by rw [ha_val]
  have hK_comm : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 * k2 = k2 * k1 := by
    intro k1 hk1 k2 hk2
    have h1 : (k1 * k2)⁻¹ = k1⁻¹ * k2⁻¹ := by
      calc
        (k1 * k2)⁻¹ = v * (k1 * k2) * v⁻¹ := (hv_inverts_K _ (K.mul_mem hk1 hk2)).symm
        _ = (v * k1 * v⁻¹) * (v * k2 * v⁻¹) := by group
        _ = k1⁻¹ * k2⁻¹ := by rw [hv_inverts_K k1 hk1, hv_inverts_K k2 hk2]
    calc
      k1 * k2 = ((k1 * k2)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (k1⁻¹ * k2⁻¹)⁻¹ := by rw [h1]
      _ = k2 * k1 := by group
  have h5dvdK : 5 ∣ Nat.card K := by
    rw [hKcard]
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 hc.ne') _
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨k5, hk5⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 h5dvdK
  have hk5G : orderOf (k5 : G) = 5 := (Subgroup.orderOf_coe k5).trans hk5
  let K5 : Subgroup G :=
    { carrier := {k : G | k ∈ K ∧ k ^ 5 = 1}
      mul_mem' := by
        rintro a b ⟨haK, ha5⟩ ⟨hbK, hb5⟩
        refine ⟨K.mul_mem haK hbK, ?_⟩
        have hc_ab : Commute a b := hK_comm a haK b hbK
        rw [hc_ab.mul_pow, ha5, hb5, one_mul]
      one_mem' := ⟨K.one_mem, one_pow 5⟩
      inv_mem' := by
        rintro a ⟨haK, ha5⟩
        exact ⟨K.inv_mem haK, by rw [inv_pow, ha5, inv_one]⟩ }
  have hk5_in_K5 : (k5 : G) ∈ K5 := ⟨k5.2, orderOf_dvd_iff_pow_eq_one.mp (by rw [hk5G])⟩
  have hK5_inf_z : K5 ⊓ centralizer ({z} : Set G) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro a ⟨⟨haK, ha5⟩, haz⟩
    by_contra ha1
    have hao : orderOf a = 5 := by
      have hd := orderOf_dvd_iff_pow_eq_one.mpr ha5
      exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left (mt orderOf_eq_one_iff.mp ha1)
    have hz_in : z ∈ centralizer ({a} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp haz).symm
    have h2dvd : 2 ∣ Nat.card (centralizer ({a} : Set G)) := by
      rw [← hz2, ← Nat.card_zpowers]
      exact card_dvd_of_le (zpowers_le.mpr hz_in)
    exact hodd5 a hao h2dvd
  have hz_norm_K5 : ∀ a ∈ K5, z * a * z⁻¹ ∈ K5 := by
    rintro a ⟨haK, ha5⟩
    refine ⟨hKN.conj_mem a haK z, ?_⟩
    rw [conj_pow, ha5]
    group
  let g5 : K5 → K5 := fun k => ⟨k.1⁻¹ * (z * k.1 * z⁻¹), K5.mul_mem (K5.inv_mem k.2) (hz_norm_K5 k.1 k.2)⟩
  have hg5_inj : Function.Injective g5 := by
    intro k1 k2 heq
    have hval : k1.1⁻¹ * (z * k1.1 * z⁻¹) = k2.1⁻¹ * (z * k2.1 * z⁻¹) := congrArg Subtype.val heq
    have hcomm : z * (k2.1 * k1.1⁻¹) = (k2.1 * k1.1⁻¹) * z := by
      calc
        z * (k2.1 * k1.1⁻¹) = (z * k2.1 * z⁻¹) * (z * k1.1⁻¹ * z⁻¹) * z := by group
        _ = k2.1 * (k2.1⁻¹ * (z * k2.1 * z⁻¹)) * (k1.1⁻¹ * (z * k1.1 * z⁻¹))⁻¹ * k1.1⁻¹ * z := by group
        _ = k2.1 * (k1.1⁻¹ * (z * k1.1 * z⁻¹)) * (k1.1⁻¹ * (z * k1.1 * z⁻¹))⁻¹ * k1.1⁻¹ * z := by rw [← hval]
        _ = (k2.1 * k1.1⁻¹) * z := by group
    have hmem : k2.1 * k1.1⁻¹ ∈ K5 ⊓ centralizer ({z} : Set G) :=
      ⟨K5.mul_mem k2.2 (K5.inv_mem k1.2), mem_centralizer_singleton_iff.mpr hcomm.symm⟩
    rw [hK5_inf_z, mem_bot] at hmem
    exact Subtype.ext (eq_of_mul_inv_eq_one hmem).symm
  have hg5_surj : Function.Surjective g5 := (Fintype.bijective_iff_injective_and_card g5).mpr ⟨hg5_inj, rfl⟩ |>.2
  have hz_inverts_k5 : z * (k5 : G) * z⁻¹ = (k5 : G)⁻¹ := by
    obtain ⟨a, ha⟩ := hg5_surj ⟨k5.1, hk5_in_K5⟩
    have ha_val : a.1⁻¹ * (z * a.1 * z⁻¹) = k5.1 := congrArg Subtype.val ha
    have hz2' : z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2])
    calc
      z * k5.1 * z⁻¹ = z * (a.1⁻¹ * (z * a.1 * z⁻¹)) * z⁻¹ := by rw [ha_val]
      _ = (z * a.1⁻¹ * z⁻¹) * (z ^ (2 : ℤ) * a.1 * z ^ (-2 : ℤ)) := by group
      _ = (z * a.1⁻¹ * z⁻¹) * a.1 := by
        have hz2z : z ^ (2 : ℤ) = 1 := by exact_mod_cast hz2'
        have hzm2 : z ^ (-2 : ℤ) = 1 := by rw [zpow_neg, hz2z, inv_one]
        rw [hz2z, hzm2]; group
      _ = (a.1⁻¹ * (z * a.1 * z⁻¹))⁻¹ := by group
      _ = k5.1⁻¹ := by rw [ha_val]
  have hvz_comm_k5 : (v * z) * (k5 : G) = (k5 : G) * (v * z) := by
    have hconj : (v * z) * (k5 : G) * (v * z)⁻¹ = k5.1 := by
      calc
        (v * z) * k5.1 * (v * z)⁻¹ = v * (z * k5.1 * z⁻¹) * v⁻¹ := by group
        _ = v * k5.1⁻¹ * v⁻¹ := by rw [hz_inverts_k5]
        _ = (k5.1⁻¹)⁻¹ := hv_inverts_K k5.1⁻¹ (K.inv_mem k5.2)
        _ = k5.1 := inv_inv _
    calc
      (v * z) * k5.1 = ((v * z) * k5.1 * (v * z)⁻¹) * (v * z) := by group
      _ = k5.1 * (v * z) := by rw [hconj]
  have h2dvd : 2 ∣ Nat.card (centralizer ({(k5 : G)} : Set G)) := by
    rw [← hvzo, ← Nat.card_zpowers]
    exact card_dvd_of_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hvz_comm_k5))
  exact hodd5 k5.1 hk5G h2dvd

private lemma cent_of_mem_S_helper {G : Type} [Group G] [Fintype G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3^b * 5^c)
    (h : HasDistinctConjClassSizes G)
    (hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))))
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z : G) (hz2 : orderOf z = 2)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (h8z : ∀ g : G, g ≠ 1 → 8 ∣ Nat.card (centralizer ({g} : Set G)) → IsConj g z)
    {y u r v : G}
    (hyc : Nat.card (centralizer ({y} : Set G)) = 6)
    (huc : Nat.card (centralizer ({u} : Set G)) = 12)
    (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hrz : r^2 = z) (hur : u * r * u⁻¹ = r⁻¹) (huz : ¬ IsConj u z)
    (hv_def : v = u * r)
    (hu_inv : u⁻¹ = u)
    (hz_in_CP : z ∈ centralizer ((P : Subgroup G) : Set G))
    (hv_not4 : Nat.card (centralizer ({v} : Set G)) ≠ 4)
    (K H : Subgroup G) [K.Normal] (hKcard : Nat.card K = 3^b * 5^c)
    (hGK_card : Nat.card (G ⧸ K) = 8)
    (hK_le_H : K ≤ H) (hz_le_H : zpowers z ≤ H)
    (S : Finset G)
    (hu_not_S : u ∉ S) (hy_not_S : y ∉ S)
    (hS_not_H : ∀ g ∈ S, g ∉ H)
    (hS_conj_mem : ∀ g ∈ S, ∀ a : G, IsConj g a → a ∈ S)
    (hS_g2_K : ∀ g ∈ S, g ^ 2 ∈ K) :
    ∀ g ∈ S, ∃ j ∈ Finset.Icc 2 b,
      Nat.card (centralizer ({g} : Set G)) = 2 * 3^j ∨
        Nat.card (centralizer ({g} : Set G)) = 4 * 3^j := by
  intro g hg
  have hg_not_H : g ∉ H := hS_not_H g hg
  have hg_ne1 : g ≠ 1 := fun h1 => hg_not_H (h1 ▸ H.one_mem)
  have hg_not_K : g ∉ K := fun hgK => hg_not_H (hK_le_H hgK)
  have h2_ord : 2 ∣ orderOf g := by
    by_contra hnot2
    have hq1 : QuotientGroup.mk' K g = 1 := by
      have hq8 : (QuotientGroup.mk' K g) ^ 8 = 1 := by
        rw [← hGK_card]
        exact pow_card_eq_one' (G := G ⧸ K)
      have hqord : (QuotientGroup.mk' K g) ^ orderOf g = 1 := by
        rw [← map_pow, pow_orderOf_eq_one, map_one]
      have hcop : Nat.Coprime 8 (orderOf g) := by
        have : Nat.Coprime 2 (orderOf g) := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
        simpa using this.pow_left 3
      have hd1 : orderOf (QuotientGroup.mk' K g) ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr hq8
      have hd2 : orderOf (QuotientGroup.mk' K g) ∣ orderOf g := orderOf_dvd_iff_pow_eq_one.mpr hqord
      have hd_gcd := Nat.dvd_gcd hd1 hd2
      rw [hcop] at hd_gcd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd_gcd)
    rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff] at hq1
    exact hg_not_K hq1
  have h2_cent : 2 ∣ Nat.card (centralizer ({g} : Set G)) :=
    h2_ord.trans (by
      rw [← Nat.card_zpowers]
      exact card_dvd_of_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)))
  have h5_ndvd : ¬ (5 ∣ Nat.card (centralizer ({g} : Set G))) := by
    intro h5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨f, hf⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({g} : Set G)) 5 h5
    have hfG : orderOf (f : G) = 5 := (Subgroup.orderOf_coe f).trans hf
    have hg_in_Cf : g ∈ centralizer ({(f : G)} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp f.2).symm
    have h2_Cf : 2 ∣ Nat.card (centralizer ({(f : G)} : Set G)) :=
      h2_ord.trans (by
        rw [← Nat.card_zpowers]
        exact card_dvd_of_le (zpowers_le.mpr hg_in_Cf))
    exact hodd5 (f : G) hfG h2_Cf
  have h8_ndvd : ¬ (8 ∣ Nat.card (centralizer ({g} : Set G))) := by
    intro h8
    have hconj := h8z g hg_ne1 h8
    have hz_in_S : z ∈ S := hS_conj_mem g hg z hconj
    exact hS_not_H z hz_in_S (hz_le_H (mem_zpowers z))
  have hne2 : Nat.card (centralizer ({g} : Set G)) ≠ 2 :=
    cent_ne_two (hn ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) _) _) g
  have hne4 : Nat.card (centralizer ({g} : Set G)) ≠ 4 := by
    intro hc4
    have hord_dvd4 : orderOf g ∣ 4 := by
      rw [← hc4, ← Nat.card_zpowers]
      exact card_dvd_of_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
    have h4_ndvd : ¬ (4 ∣ orderOf g) := by
      intro h4
      have hgo4 : orderOf g = 4 := Nat.dvd_antisymm hord_dvd4 h4
      have hg2o : orderOf (g ^ 2) = 2 := by
        rw [orderOf_pow_of_dvd (by decide) (by rw [hgo4]; decide), hgo4]
      have hg2_dvdK : orderOf (g ^ 2) ∣ 3^b * 5^c := by
        rw [← hKcard, Subgroup.orderOf_coe (⟨g^2, hS_g2_K g hg⟩ : K)]
        exact orderOf_dvd_natCard (⟨g^2, hS_g2_K g hg⟩ : K)
      rw [hg2o] at hg2_dvdK
      have hodd_K : Odd (3^b * 5^c) := (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))
      have h2odd := hodd_K.of_dvd_nat hg2_dvdK
      obtain ⟨k, hk⟩ := h2odd
      omega
    have hgo2 : orderOf g = 2 := by
      have hle := Nat.le_of_dvd (by decide) hord_dvd4
      interval_cases ho : orderOf g <;> simp_all
    have hg2P : IsPGroup 2 (zpowers g) := by
      rw [IsPGroup.iff_card]
      exact ⟨1, by rw [Nat.card_zpowers, hgo2, pow_one]⟩
    obtain ⟨Q, hQ⟩ := hg2P.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G Q P
    let w : G := (MulAut.conj a) g
    have hw_in_P : w ∈ (P : Subgroup G) := by
      have hsub : (Q : Subgroup G).map (MulAut.conj a).toMonoidHom = (P : Subgroup G) :=
        congrArg Sylow.toSubgroup ha
      rw [← hsub]
      exact Subgroup.mem_map.mpr ⟨g, hQ (mem_zpowers g), rfl⟩
    have hw_conj : IsConj g w := isConj_iff.mpr ⟨a, rfl⟩
    have hwo2 : orderOf w = 2 := (MulEquiv.orderOf_eq (MulAut.conj a) g).trans hgo2
    let R := zpowers (⟨r, hrP⟩ : P)
    have hRcard : Nat.card R = 4 :=
      (Nat.card_zpowers (⟨r, hrP⟩ : P)).trans ((Subgroup.orderOf_coe ⟨r, hrP⟩).symm.trans hr4)
    have hRidx : R.index = 2 := by
      have h1 := R.card_mul_index
      rw [hRcard, show Nat.card ↥P = 8 from hP] at h1
      omega
    have hwu_or : IsConj w z ∨ IsConj w u ∨ IsConj w v := by
      let wP : P := ⟨w, hw_in_P⟩
      by_cases hwR : wP ∈ R
      · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hwR
        have hw_eq : w = r ^ k := congrArg Subtype.val hk.symm
        have hr4' : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr4])
        rw [zpow_mod_four hr4' k] at hw_eq
        have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hm with h0 | h1 | h2 | h3
        · rw [h0, zpow_zero] at hw_eq; rw [hw_eq, orderOf_one] at hwo2; omega
        · rw [h1, zpow_one] at hw_eq; rw [hw_eq, hr4] at hwo2; omega
        · rw [h2] at hw_eq
          have hwz : w = z := by rw [hw_eq, ← hrz]; norm_cast
          exact Or.inl (hwz ▸ IsConj.refl z)
        · rw [h3] at hw_eq
          have hwinv : w = r⁻¹ := by
            rw [hw_eq]
            calc
              r ^ (3 : ℤ) = r ^ (4 : ℤ) * r⁻¹ := by group
              _ = r⁻¹ := by rw [show r ^ (4 : ℤ) = r ^ 4 by norm_cast, hr4', one_mul]
          rw [hwinv, orderOf_inv, hr4] at hwo2
          omega
      · have hu_not_R : (⟨u, huP⟩ : P) ∉ R := by
          intro huR
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp huR
          have hu_eq : u = r ^ k := congrArg Subtype.val hk.symm
          have hr4' : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr4])
          rw [zpow_mod_four hr4' k] at hu_eq
          have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          rcases hm with h0 | h1 | h2 | h3
          · rw [h0, zpow_zero] at hu_eq; rw [hu_eq, orderOf_one] at hu2; omega
          · rw [h1, zpow_one] at hu_eq; rw [hu_eq, hr4] at hu2; omega
          · rw [h2] at hu_eq
            have huz_eq : u = z := by rw [hu_eq, ← hrz]; norm_cast
            exact huz (huz_eq ▸ IsConj.refl z)
          · rw [h3] at hu_eq
            have hu_inv' : u = r⁻¹ := by
              rw [hu_eq]
              calc
                r ^ (3 : ℤ) = r ^ (4 : ℤ) * r⁻¹ := by group
                _ = r⁻¹ := by rw [show r ^ (4 : ℤ) = r ^ 4 by norm_cast, hr4', one_mul]
            rw [hu_inv', orderOf_inv, hr4] at hu2
            omega
        have hRnorm : R.Normal := Subgroup.normal_of_index_eq_two hRidx
        have hcos : QuotientGroup.mk' R wP = QuotientGroup.mk' R ⟨u, huP⟩ := by
          have huQ : QuotientGroup.mk' R (⟨u, huP⟩ : P) ≠ 1 := by
            rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hu_not_R
          have hwQ : QuotientGroup.mk' R wP ≠ 1 := by
            rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hwR
          exact ((Nat.card_eq_two_iff' (1 : P ⧸ R)).mp hRidx).unique hwQ huQ
        have hmem : (⟨u, huP⟩ : P)⁻¹ * wP ∈ R := by
          rw [← QuotientGroup.ker_mk' R, MonoidHom.mem_ker, map_mul, map_inv, hcos]
          group
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
        have hw_eq : w = u * r ^ k := by
          have hval : u⁻¹ * w = r ^ k := congrArg Subtype.val hk.symm
          calc
            w = u * (u⁻¹ * w) := by group
            _ = u * r ^ k := by rw [hval]
        have hr4' : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr4])
        rw [zpow_mod_four hr4' k] at hw_eq
        have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hm with h0 | h1 | h2 | h3
        · rw [h0, zpow_zero, mul_one] at hw_eq
          exact Or.inr (Or.inl (hw_eq ▸ IsConj.refl u))
        · rw [h1, zpow_one] at hw_eq
          exact Or.inr (Or.inr (hw_eq ▸ hv_def ▸ IsConj.refl v))
        · rw [h2] at hw_eq
          have hconj_uz : r * u * r⁻¹ = u * r^2 := by
            have hur' : r * u = u * r⁻¹ := by
              calc
                r * u = u * (u⁻¹ * r * u) := by group
                _ = u * (u * r * u⁻¹) := by rw [hu_inv]
                _ = u * r⁻¹ := by rw [hur]
            calc
              r * u * r⁻¹ = u * r⁻¹ * r⁻¹ := by rw [hur']
              _ = u * (r ^ 4 * r⁻¹ * r⁻¹) := by rw [hr4', one_mul]; group
              _ = u * r ^ 2 := by rw [show r^4 = r^2 * r^2 by rw [← pow_add]]; group
          have hwu : w = r * u * r⁻¹ := by
            calc
              w = u * r ^ (2 : ℤ) := hw_eq
              _ = u * r ^ 2 := by norm_cast
              _ = r * u * r⁻¹ := hconj_uz.symm
          exact Or.inr (Or.inl (isConj_iff.mpr ⟨r, hwu.symm⟩).symm)
        · rw [h3] at hw_eq
          have hwr3 : w = u * r⁻¹ := by
            rw [hw_eq]
            calc
              u * r ^ (3 : ℤ) = u * (r ^ (4 : ℤ) * r⁻¹) := by group
              _ = u * r⁻¹ := by rw [show r ^ (4 : ℤ) = r ^ 4 by norm_cast, hr4', one_mul]
          have hconj_vz : r * v * r⁻¹ = u * r⁻¹ := by
            have hur' : r * u = u * r⁻¹ := by
              calc
                r * u = u * (u⁻¹ * r * u) := by group
                _ = u * (u * r * u⁻¹) := by rw [hu_inv]
                _ = u * r⁻¹ := by rw [hur]
            rw [hv_def]
            calc
              r * (u * r) * r⁻¹ = r * u := by group
              _ = u * r⁻¹ := hur'
          have hwv : w = r * v * r⁻¹ := hwr3.trans hconj_vz.symm
          exact Or.inr (Or.inr (isConj_iff.mpr ⟨r, hwv.symm⟩).symm)
    rcases hwu_or with hwz | hwu | hwv
    · have hgz : IsConj g z := hw_conj.trans hwz
      have h8 : 8 ∣ Nat.card (centralizer ({g} : Set G)) := by
        rw [cent_card_eq_of_isConj hgz]
        have hPle : (P : Subgroup G) ≤ centralizer ({z} : Set G) := by
          intro p hp
          rw [mem_centralizer_singleton_iff]
          exact mem_centralizer_iff.mp hz_in_CP p hp
        exact hP ▸ card_dvd_of_le hPle
      rw [hc4] at h8
      omega
    · have hgu : IsConj g u := hw_conj.trans hwu
      have heq := (cent_card_eq_of_isConj hgu).symm.trans hc4
      rw [huc] at heq
      omega
    · have hgv : IsConj g v := hw_conj.trans hwv
      exact hv_not4 ((cent_card_eq_of_isConj hgv).symm.trans hc4)
  have hne6 : Nat.card (centralizer ({g} : Set G)) ≠ 6 := by
    intro hc6
    have hconj := isConj_of_cent_eq h (hc6.trans hyc.symm)
    exact hy_not_S (hS_conj_mem g hg y hconj)
  have hne12 : Nat.card (centralizer ({g} : Set G)) ≠ 12 := by
    intro hc12
    have hconj := isConj_of_cent_eq h (hc12.trans huc.symm)
    exact hu_not_S (hS_conj_mem g hg u hconj)
  have hCG : Nat.card (centralizer ({g} : Set G)) ∣ 8 * 3^b * 5^c :=
    hn ▸ (centralizer ({g} : Set G)).card_subgroup_dvd_card
  obtain ⟨m, hm⟩ := h2_cent
  rw [hm] at hCG h5_ndvd h8_ndvd hne2 hne4 hne6 hne12
  have hm_dvd : m ∣ 4 * 3^b * 5^c := by
    have : 2 * m ∣ 2 * (4 * 3^b * 5^c) := by
      calc
        2 * m ∣ 8 * 3^b * 5^c := hCG
        _ = 2 * (4 * 3^b * 5^c) := by ring
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
  have hm_cop5 : Nat.Coprime m (5^c) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (fun hd =>
      h5_ndvd (dvd_mul_of_dvd_right hd 2))).symm
  have hm_dvd23 : m ∣ 4 * 3^b := hm_cop5.dvd_of_dvd_mul_right hm_dvd
  have hm_n4 : ¬ (4 ∣ m) := by
    intro h4
    apply h8_ndvd
    obtain ⟨t, rfl⟩ := h4
    exact ⟨t, by ring⟩
  by_cases h2m : 2 ∣ m
  · obtain ⟨k, hk⟩ := h2m
    rw [hk] at hm_dvd23 hm_n4 hne4 hne12
    have hk_n2 : ¬ (2 ∣ k) := by
      intro h2k
      apply hm_n4
      obtain ⟨t, rfl⟩ := h2k
      exact ⟨t, by ring⟩
    have hk_cop4 : Nat.Coprime k 4 := by
      have : Nat.Coprime k 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk_n2).symm
      simpa using this.pow_right 2
    have hk_dvd3 : k ∣ 3^b := by
      have h2k_dvd : 2 * k ∣ 2 * (2 * 3^b) := by
        calc
          2 * k ∣ 4 * 3^b := hm_dvd23
          _ = 2 * (2 * 3^b) := by ring
      have hk_dvd := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2k_dvd
      rw [mul_comm] at hk_dvd
      exact hk_cop4.dvd_of_dvd_mul_left (hk_dvd.trans (by
        rw [mul_comm]
        exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) (3^b)))
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hk_dvd3
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt
      interval_cases j
      · rw [hj_eq, pow_zero] at hne4; exact hne4 rfl
      · rw [hj_eq, pow_one] at hne12; exact hne12 rfl
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj_ge2, hj_le⟩, Or.inr ?_⟩
    rw [hm, hk, hj_eq]; ring
  · have hm_cop4 : Nat.Coprime m 4 := by
      have : Nat.Coprime m 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2m).symm
      simpa using this.pow_right 2
    have hm_dvd3 : m ∣ 3^b := hm_cop4.dvd_of_dvd_mul_left hm_dvd23
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hm_dvd3
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt
      interval_cases j
      · rw [hj_eq, pow_zero] at hne2; exact hne2 rfl
      · rw [hj_eq, pow_one] at hne6; exact hne6 rfl
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj_ge2, hj_le⟩, Or.inl ?_⟩
    rw [hm, hj_eq]

lemma no_normal_two_complement {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hb : 2 ≤ b) (hc : 0 < c) (hn : Nat.card G = 8 * 3^b * 5^c)
    (h : HasDistinctConjClassSizes G)
    (hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))))
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z : G) (hzP : z ∈ (P : Subgroup G)) (hz2 : orderOf z = 2)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (h8z : ∀ g : G, g ≠ 1 → 8 ∣ Nat.card (centralizer ({g} : Set G)) → IsConj g z)
    {x y u r : G}
    (hx : Nat.card (centralizer ({x} : Set G)) = 4)
    (hyo : orderOf y = 6) (hyc : Nat.card (centralizer ({y} : Set G)) = 6)
    (hu_def : u = y^3) (huc : Nat.card (centralizer ({u} : Set G)) = 12)
    (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hrz : r^2 = z) (hur : u * r * u⁻¹ = r⁻¹) (huz : ¬ IsConj u z)
    (K : Subgroup G) (hKN : K.Normal) (hKcard : Nat.card K = 3^b * 5^c) :
    False := by
  let v := u * r
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]))
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2]))
  have hv_sq : v ^ 2 = 1 := by
    dsimp [v]
    rw [sq]
    calc
      (u * r) * (u * r) = (u * r * u⁻¹) * r := by rw [hu_inv]; group
      _ = r⁻¹ * r := by rw [hur]
      _ = 1 := inv_mul_cancel r
  have hv_inv : v⁻¹ = v := inv_eq_of_mul_eq_one_left (by rw [← sq, hv_sq])
  have hv_ne1 : v ≠ 1 := by
    intro h1
    have : u = r⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [this, orderOf_inv, hr4] at hu2
    omega
  have hvo : orderOf v = 2 := by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hv_sq
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf v ≠ 1 := mt orderOf_eq_one_iff.mp hv_ne1
    have hpos := orderOf_pos v
    omega
  have hvP : v ∈ (P : Subgroup G) := P.mul_mem huP hrP
  have hz_in_CP : z ∈ centralizer ((P : Subgroup G) : Set G) := by
    rw [hCP]
    exact mem_zpowers z
  have hvz_comm : v * z = z * v := mem_centralizer_iff.mp hz_in_CP v hvP
  have hv_ne_z : v ≠ z := by
    intro h1
    have h2 : u * r = r ^ 2 := h1.trans hrz.symm
    have h3 : u = r := by
      calc
        u = u * r * r⁻¹ := by group
        _ = r ^ 2 * r⁻¹ := by rw [h2]
        _ = r := by rw [sq]; group
    rw [h3, hr4] at hu2
    omega
  have hvz_ne1 : v * z ≠ 1 := by
    intro h1
    apply hv_ne_z
    calc
      v = (v * z) * z⁻¹ := by group
      _ = 1 * z := by rw [h1, hz_inv]
      _ = z := one_mul z
  have hvz_sq : (v * z) ^ 2 = 1 := by
    rw [sq]
    calc
      (v * z) * (v * z) = v * (z * v) * z := by group
      _ = v * (v * z) * z := by rw [← hvz_comm]
      _ = v ^ 2 * z ^ 2 := by rw [sq, sq]; group
      _ = 1 := by rw [hv_sq, orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2]), one_mul]
  have hvzo : orderOf (v * z) = 2 := by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hvz_sq
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf (v * z) ≠ 1 := mt orderOf_eq_one_iff.mp hvz_ne1
    have hpos := orderOf_pos (v * z)
    omega
  have hv_not4 : Nat.card (centralizer ({v} : Set G)) ≠ 4 :=
    cent_v_ne_four hc hodd5 z hz2 hv_sq hvzo K hKN hKcard
  -- Step 2: Subgroup H = K ⊔ zpowers z
  let H : Subgroup G := K ⊔ zpowers z
  have hPK_bot : (P : Subgroup G) ⊓ K = ⊥ := by
    let PK : Subgroup G := (P : Subgroup G) ⊓ K
    apply Subgroup.eq_bot_of_card_eq PK
    have hd1 : Nat.card ↥PK ∣ 8 := hP ▸ card_dvd_of_le (inf_le_left : PK ≤ P)
    have hd2 : Nat.card ↥PK ∣ 3^b * 5^c := hKcard ▸ card_dvd_of_le (inf_le_right : PK ≤ K)
    have hcop : Nat.Coprime 8 (3^b * 5^c) :=
      ((show Nat.Coprime 8 3 by decide).pow_right b).mul_right
        ((show Nat.Coprime 8 5 by decide).pow_right c)
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hd2)
  have hGK_card : Nat.card (G ⧸ K) = 8 := by
    have h1 := K.index_mul_card
    change Nat.card (G ⧸ K) * Nat.card K = Nat.card G at h1
    rw [hKcard, hn] at h1
    have hmul : 8 * 3^b * 5^c = 8 * (3^b * 5^c) := by ring
    rw [hmul] at h1
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^b * 5^c) h1
  have hP_surj_K : Function.Surjective (fun p : P => QuotientGroup.mk' K p.1) := by
    have hmap : (P : Subgroup G).map (QuotientGroup.mk' K) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hker : (QuotientGroup.mk' K).ker = K := QuotientGroup.ker_mk' K
      have hcard_map : Nat.card ((P : Subgroup G).map (QuotientGroup.mk' K)) = 8 := by
        let f : P →* G ⧸ K := (QuotientGroup.mk' K).comp (P : Subgroup G).subtype
        have hfker : f.ker = ((P : Subgroup G) ⊓ K).subgroupOf P := by
          ext p
          rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
          rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
          exact ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩
        have hfker_bot : f.ker = ⊥ := by
          rw [hfker, hPK_bot]
          ext p; simp
        have hfinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hfker_bot
        have hmap_eq : (P : Subgroup G).map (QuotientGroup.mk' K) = f.range := by
          ext q; simp [f]
        rw [hmap_eq]
        have e : P ≃ f.range := Equiv.ofInjective f hfinj
        rw [← Nat.card_congr e, hP]
      exact hcard_map.trans hGK_card.symm
    intro q
    have hq : q ∈ (P : Subgroup G).map (QuotientGroup.mk' K) := hmap ▸ mem_top q
    obtain ⟨p, hpP, hpe⟩ := Subgroup.mem_map.mp hq
    exact ⟨⟨p, hpP⟩, hpe⟩
  let qz : G ⧸ K := QuotientGroup.mk' K z
  have hqz_Z : qz ∈ Subgroup.center (G ⧸ K) := by
    rw [Subgroup.mem_center_iff (G := G ⧸ K)]
    intro q
    obtain ⟨p, rfl⟩ := hP_surj_K q
    change QuotientGroup.mk' K p.1 * QuotientGroup.mk' K z =
      QuotientGroup.mk' K z * QuotientGroup.mk' K p.1
    rw [← map_mul, ← map_mul]
    congr 1
    exact mem_centralizer_iff.mp hz_in_CP p.1 p.2
  have hH_eq_comap : H = (zpowers qz).comap (QuotientGroup.mk' K) := by
    ext g
    constructor
    · intro hg
      have hle : H ≤ (zpowers qz).comap (QuotientGroup.mk' K) := by
        rw [sup_le_iff]
        constructor
        · intro k hk
          rw [mem_comap, QuotientGroup.coe_mk', (QuotientGroup.eq_one_iff _).mpr hk]
          exact one_mem _
        · intro t ht
          obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ht
          rw [mem_comap, map_zpow]
          exact mem_zpowers_iff.mpr ⟨n, rfl⟩
      exact hle hg
    · intro hg
      rw [mem_comap] at hg
      obtain ⟨n, hn_eq⟩ := mem_zpowers_iff.mp hg
      have hmemK : g * (z ^ n)⁻¹ ∈ K := by
        rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
        change QuotientGroup.mk' K g * (qz ^ n)⁻¹ = 1
        rw [← hn_eq]
        group
      have hg_eq : g = (g * (z ^ n)⁻¹) * z ^ n := by group
      rw [hg_eq]
      exact H.mul_mem ((le_sup_left : K ≤ H) hmemK)
        ((le_sup_right : zpowers z ≤ H) (mem_zpowers_iff.mpr ⟨n, rfl⟩))
  have hHnorm : H.Normal := by
    rw [hH_eq_comap]
    have hZnorm : (zpowers qz).Normal := by
      constructor
      intro a ha b'
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha
      have hcomm : b' * qz = qz * b' := Subgroup.mem_center_iff.mp hqz_Z b'
      rw [zpow_comm_of_comm hcomm n, mul_inv_cancel_right]
      exact mem_zpowers_iff.mpr ⟨n, rfl⟩
    exact Subgroup.Normal.comap hZnorm (QuotientGroup.mk' K)
  have hqz_ord : orderOf qz = 2 := by
    have hqz2 : qz ^ 2 = 1 := by
      change (QuotientGroup.mk' K z) ^ 2 = 1
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2]), map_one]
    have hqz1 : qz ≠ 1 := by
      intro h1
      change QuotientGroup.mk' K z = 1 at h1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      have hz_bot : z ∈ (P : Subgroup G) ⊓ K := ⟨hzP, h1⟩
      rw [hPK_bot, mem_bot] at hz_bot
      rw [hz_bot, orderOf_one] at hz2
      omega
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hqz2
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 := mt orderOf_eq_one_iff.mp hqz1
    have hpos := orderOf_pos qz
    omega
  have hHcard : Nat.card H = 2 * (3^b * 5^c) := by
    let fH : H →* zpowers qz :=
      ((QuotientGroup.mk' K).comp H.subtype).codRestrict (zpowers qz) (fun ⟨g, hg⟩ => by
        rw [hH_eq_comap, mem_comap] at hg
        exact hg)
    have hfH_surj : Function.Surjective fH := by
      rintro ⟨q, hq⟩
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hq
      refine ⟨⟨z ^ n, (le_sup_right : zpowers z ≤ H) (mem_zpowers_iff.mpr ⟨n, rfl⟩)⟩, ?_⟩
      apply Subtype.ext
      change QuotientGroup.mk' K (z ^ n) = qz ^ n
      rw [map_zpow]
    have hfH_ker : fH.ker = K.subgroupOf H := by
      ext ⟨g, hg⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      change QuotientGroup.mk' K g = (1 : zpowers qz).1 ↔ g ∈ K
      rw [OneMemClass.coe_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have hfH_ker_card : Nat.card fH.ker = 3^b * 5^c := by
      rw [hfH_ker]
      rw [Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : K ≤ H)).toEquiv, hKcard]
    have h1 := fH.ker.card_mul_index
    have hrange : fH.range = ⊤ := MonoidHom.range_eq_top.mpr hfH_surj
    rw [index_ker, hrange, card_top, hfH_ker_card, Nat.card_zpowers, hqz_ord] at h1
    rw [← h1, mul_comm]
  have hHidx : H.index = 4 := by
    have h1 := H.card_mul_index
    rw [hHcard, hn] at h1
    have hmul : 8 * 3^b * 5^c = (2 * (3^b * 5^c)) * 4 := by ring
    rw [hmul] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * (3^b * 5^c)) h1
  have hqH_sq : ∀ q : G ⧸ H, q ^ 2 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨p, hp⟩ := hP_surj_K (QuotientGroup.mk' K g)
    have hgp_K : g * p.1⁻¹ ∈ K := by
      rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv]
      change QuotientGroup.mk' K g * (QuotientGroup.mk' K p.1)⁻¹ = 1
      change QuotientGroup.mk' K p.1 = QuotientGroup.mk' K g at hp
      rw [hp]
      group
    have hgp_H : g * p.1⁻¹ ∈ H := (le_sup_left : K ≤ H) hgp_K
    have hmk_eq : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk p.1 := by
      rw [QuotientGroup.eq]
      have hconj : g⁻¹ * p.1 = g⁻¹ * (g * p.1⁻¹)⁻¹ * (g⁻¹)⁻¹ := by group
      rw [hconj]
      exact hHnorm.conj_mem _ (H.inv_mem hgp_H) g⁻¹
    rw [hmk_eq]
    have hp2_z : p.1 ^ 2 ∈ zpowers z := by
      let R := zpowers (⟨r, hrP⟩ : P)
      have hRcard : Nat.card R = 4 :=
        (Nat.card_zpowers (⟨r, hrP⟩ : P)).trans ((Subgroup.orderOf_coe ⟨r, hrP⟩).symm.trans hr4)
      have hRidx : R.index = 2 := by
        have h1 := R.card_mul_index
        rw [hRcard, show Nat.card ↥P = 8 from hP] at h1
        omega
      by_cases hpR : p ∈ R
      · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hpR
        have hp_eq : p.1 = r ^ k := congrArg Subtype.val hk.symm
        rw [hp_eq]
        have : (r ^ k) ^ 2 = z ^ k := by
          calc
            (r ^ k) ^ 2 = (r ^ (2 : ℤ)) ^ k := by group
            _ = z ^ k := by rw [← hrz]; norm_cast
        rw [this]
        exact mem_zpowers_iff.mpr ⟨k, rfl⟩
      · have hu_not_R : (⟨u, huP⟩ : P) ∉ R := by
          intro huR
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp huR
          have hu_eq : u = r ^ k := congrArg Subtype.val hk.symm
          have hr4' : r ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hr4])
          rw [zpow_mod_four hr4' k] at hu_eq
          have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          rcases hm with h0 | h1 | h2 | h3
          · rw [h0, zpow_zero] at hu_eq; rw [hu_eq, orderOf_one] at hu2; omega
          · rw [h1, zpow_one] at hu_eq; rw [hu_eq, hr4] at hu2; omega
          · rw [h2] at hu_eq
            have huz_eq : u = z := by rw [hu_eq, ← hrz]; norm_cast
            exact huz (huz_eq ▸ IsConj.refl z)
          · rw [h3] at hu_eq
            have hu_inv' : u = r⁻¹ := by
              rw [hu_eq]
              calc
                r ^ (3 : ℤ) = r ^ (4 : ℤ) * r⁻¹ := by group
                _ = r⁻¹ := by rw [show r ^ (4 : ℤ) = r ^ 4 by norm_cast, hr4', one_mul]
            rw [hu_inv', orderOf_inv, hr4] at hu2
            omega
        have hRnorm : R.Normal := Subgroup.normal_of_index_eq_two hRidx
        have hcos : QuotientGroup.mk' R p = QuotientGroup.mk' R ⟨u, huP⟩ := by
          have huQ : QuotientGroup.mk' R (⟨u, huP⟩ : P) ≠ 1 := by
            rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hu_not_R
          have hpQ : QuotientGroup.mk' R p ≠ 1 := by
            rw [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hpR
          exact ((Nat.card_eq_two_iff' (1 : P ⧸ R)).mp hRidx).unique hpQ huQ
        have hmem : (⟨u, huP⟩ : P)⁻¹ * p ∈ R := by
          rw [← QuotientGroup.ker_mk' R, MonoidHom.mem_ker, map_mul, map_inv, hcos]
          group
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
        have hp_eq : p.1 = u * r ^ k := by
          have hval : u⁻¹ * p.1 = r ^ k := congrArg Subtype.val hk.symm
          calc
            p.1 = u * (u⁻¹ * p.1) := by group
            _ = u * r ^ k := by rw [hval]
        have hconj_rk : u * r ^ k * u⁻¹ = r ^ (-k) := by
          have he1 : u * r ^ k * u⁻¹ = (MulAut.conj u) (r ^ k) := by rw [MulAut.conj_apply]
          rw [he1, map_zpow]
          have he2 : (MulAut.conj u) r = r⁻¹ := by simpa [MulAut.conj_apply] using hur
          rw [he2]
          group
        have hu2_sq : u ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2])
        rw [hp_eq, sq]
        have hsq1 : (u * r ^ k) * (u * r ^ k) = 1 := by
          calc
            (u * r ^ k) * (u * r ^ k) = (u * r ^ k * u⁻¹) * (u * u) * r ^ k := by group
            _ = r ^ (-k) * (u ^ 2) * r ^ k := by rw [hconj_rk, sq]
            _ = 1 := by rw [hu2_sq]; group
        rw [hsq1]
        exact one_mem _
    change QuotientGroup.mk (p.1 ^ 2) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (le_sup_right : zpowers z ≤ H) hp2_z
  have hGH_comm : ∀ a b : G ⧸ H, a * b = b * a := by
    intro a b
    have hi : ∀ x : G ⧸ H, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_left (by rw [← sq, hqH_sq])
    calc
      a * b = (a * b)⁻¹ := (hi _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hi a, hi b]
  -- Step 3: Consider coset S = {g | mk' H g = mk' H v}
  let S : Finset G := Finset.univ.filter (fun g : G => QuotientGroup.mk' H g = QuotientGroup.mk' H v)
  have hv_not_H : v ∉ H := by
    intro hvH
    rw [hH_eq_comap, mem_comap] at hvH
    obtain ⟨n, hn_eq⟩ := mem_zpowers_iff.mp hvH
    have hvz_K : v * (z ^ n)⁻¹ ∈ K := by
      rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
      change QuotientGroup.mk' K v * (qz ^ n)⁻¹ = 1
      rw [← hn_eq]
      group
    have hvz_P : v * (z ^ n)⁻¹ ∈ (P : Subgroup G) := P.mul_mem hvP (P.inv_mem (P.zpow_mem hzP n))
    have hbot : v * (z ^ n)⁻¹ ∈ (P : Subgroup G) ⊓ K := ⟨hvz_P, hvz_K⟩
    rw [hPK_bot, mem_bot] at hbot
    have hv_eq : v = z ^ n := eq_of_mul_inv_eq_one hbot
    have hz2' : z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2])
    rw [zpow_mod_two hz2' n] at hv_eq
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h0 | h1
    · rw [h0, zpow_zero] at hv_eq; exact hv_ne1 hv_eq
    · rw [h1, zpow_one] at hv_eq; exact hv_ne_z hv_eq
  have hu_not_S : u ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro huv
    have hrH : r ∈ H := by
      rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker]
      have h1 : QuotientGroup.mk' H u * QuotientGroup.mk' H r = QuotientGroup.mk' H v := (map_mul _ u r).symm
      rw [← huv] at h1
      calc
        QuotientGroup.mk' H r = (QuotientGroup.mk' H u)⁻¹ * (QuotientGroup.mk' H u * QuotientGroup.mk' H r) := by group
        _ = (QuotientGroup.mk' H u)⁻¹ * QuotientGroup.mk' H u := by rw [h1]
        _ = 1 := inv_mul_cancel _
    rw [hH_eq_comap, mem_comap] at hrH
    obtain ⟨n, hn_eq⟩ := mem_zpowers_iff.mp hrH
    have hrz_K : r * (z ^ n)⁻¹ ∈ K := by
      rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
      change QuotientGroup.mk' K r * (qz ^ n)⁻¹ = 1
      rw [← hn_eq]
      group
    have hrz_P : r * (z ^ n)⁻¹ ∈ (P : Subgroup G) := P.mul_mem hrP (P.inv_mem (P.zpow_mem hzP n))
    have hbot : r * (z ^ n)⁻¹ ∈ (P : Subgroup G) ⊓ K := ⟨hrz_P, hrz_K⟩
    rw [hPK_bot, mem_bot] at hbot
    have hr_eq : r = z ^ n := eq_of_mul_inv_eq_one hbot
    have hz2' : z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2])
    have hr2' : r ^ 2 = 1 := by
      rw [hr_eq]
      calc
        (z ^ n) ^ 2 = (z ^ (2 : ℤ)) ^ n := by group
        _ = 1 := by rw [show z ^ (2 : ℤ) = 1 from by exact_mod_cast hz2', one_zpow]
    have := orderOf_dvd_iff_pow_eq_one.mpr hr2'
    rw [hr4] at this
    omega
  have hy_not_S : y ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hyv
    have hy3 : QuotientGroup.mk' H u = QuotientGroup.mk' H y := by
      rw [hu_def, map_pow]
      calc
        (QuotientGroup.mk' H y) ^ 3 = (QuotientGroup.mk' H y) ^ 2 * QuotientGroup.mk' H y := by rw [pow_succ]
        _ = 1 * QuotientGroup.mk' H y := by rw [hqH_sq]
        _ = QuotientGroup.mk' H y := one_mul _
    apply hu_not_S
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy3.trans hyv
  have hS_not_H : ∀ g ∈ S, g ∉ H := by
    intro g hg hgH
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker] at hgH
    rw [hgH] at hg
    exact hv_not_H ((QuotientGroup.ker_mk' H) ▸ hg.symm)
  have hS_card : S.card = 2 * (3^b * 5^c) := by
    let e : S ≃ H :=
      { toFun := fun g => ⟨g.1 * v⁻¹, by
          have hg := (Finset.mem_filter.mp g.2).2
          rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker, map_mul, map_inv, hg]
          group⟩
        invFun := fun k => ⟨k.1 * v, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, map_mul]
          have hk : QuotientGroup.mk' H k.1 = 1 := by
            rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact k.2
          rw [hk, one_mul]⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (by group)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (by group) }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, hHcard]
  have hS_conj_mem : ∀ g ∈ S, ∀ a : G, IsConj g a → a ∈ S := by
    intro g hg a hga
    obtain ⟨c, hca⟩ := isConj_iff.mp hga
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← hca, map_mul, map_mul, map_inv]
    have hcomm : QuotientGroup.mk' H c * QuotientGroup.mk' H g =
        QuotientGroup.mk' H g * QuotientGroup.mk' H c := hGH_comm _ _
    rw [hcomm]
    calc
      QuotientGroup.mk' H g * QuotientGroup.mk' H c * (QuotientGroup.mk' H c)⁻¹ =
        QuotientGroup.mk' H g := by group
      _ = QuotientGroup.mk' H v := hg
  have hS_g2_K : ∀ g ∈ S, g ^ 2 ∈ K := by
    intro g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hgv : g * v⁻¹ ∈ H := by
      rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker, map_mul, map_inv, hg]
      group
    rw [hH_eq_comap, mem_comap] at hgv
    obtain ⟨n, hn_eq⟩ := mem_zpowers_iff.mp hgv
    have hgv_mk : QuotientGroup.mk' K g * (QuotientGroup.mk' K v)⁻¹ = qz ^ n := by
      rw [← map_inv, ← map_mul]
      exact hn_eq.symm
    have hg_mk : QuotientGroup.mk' K g = qz ^ n * QuotientGroup.mk' K v := by
      calc
        QuotientGroup.mk' K g = (QuotientGroup.mk' K g * (QuotientGroup.mk' K v)⁻¹) * QuotientGroup.mk' K v := by group
        _ = qz ^ n * QuotientGroup.mk' K v := by rw [hgv_mk]
    rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_pow, hg_mk]
    have hcomm : Commute (qz ^ n) (QuotientGroup.mk' K v) :=
      (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center (G ⧸ K)) hqz_Z n) _).symm
    rw [hcomm.mul_pow]
    have hqz2 : qz ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hqz_ord])
    have hv2 : (QuotientGroup.mk' K v) ^ 2 = 1 := by
      rw [← map_pow, hv_sq, map_one]
    have hqzn2 : (qz ^ n) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have hmul : n * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * n := mul_comm n ((2 : ℕ) : ℤ)
      rw [hmul, zpow_mul, show qz ^ ((2 : ℕ) : ℤ) = 1 from by exact_mod_cast hqz2, one_zpow]
    rw [hqzn2, hv2, one_mul]
  have hS_cent : ∀ g ∈ S, ∃ j ∈ Finset.Icc 2 b,
      Nat.card (centralizer ({g} : Set G)) = 2 * 3^j ∨
        Nat.card (centralizer ({g} : Set G)) = 4 * 3^j :=
    cent_of_mem_S_helper hn h hodd5 P hP z hz2 hCP h8z hyc huc huP hrP hu2 hr4 hrz hur huz rfl
      hu_inv hz_in_CP hv_not4 K H hKcard hGK_card le_sup_left le_sup_right S hu_not_S hy_not_S
      hS_not_H hS_conj_mem hS_g2_K
  -- Step 4: Counting contradiction on S
  let classes := S.image (ConjClasses.mk : G → ConjClasses G)
  have hS_le_sum : S.card ≤ ∑ cl ∈ classes, conjClassCard cl := by
    have hsub : S ⊆ classes.biUnion (fun cl => cl.carrier.toFinset) := by
      intro g hg
      rw [Finset.mem_biUnion]
      refine ⟨ConjClasses.mk g, Finset.mem_image_of_mem _ hg, ?_⟩
      simp [ConjClasses.mem_carrier_iff_mk_eq]
    calc
      S.card ≤ (classes.biUnion (fun cl => cl.carrier.toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ cl ∈ classes, (cl.carrier.toFinset).card := Finset.card_biUnion_le
      _ = ∑ cl ∈ classes, conjClassCard cl := by
        refine Finset.sum_congr rfl fun cl _ => ?_
        rw [conjClassCard, Nat.card_eq_fintype_card, Set.toFinset_card]
  let D : Finset ℕ := (Finset.Icc 2 b).biUnion (fun j => {2 * 3^j, 4 * 3^j})
  have h_img_sub : classes.image conjClassCard ⊆ D.image (fun k => Nat.card G / k) := by
    intro s hs
    obtain ⟨cl, hcl, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hcl
    obtain ⟨j, hj, hcent⟩ := hS_cent g hg
    rw [Finset.mem_image]
    have hcc : conjClassCard (ConjClasses.mk g) = Nat.card G / Nat.card (centralizer ({g} : Set G)) := by
      rw [← class_mul_cent g, Nat.mul_div_cancel _ Nat.card_pos]
    rcases hcent with h2j | h4j
    · refine ⟨2 * 3^j, Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩, ?_⟩
      rw [hcc, h2j]
    · refine ⟨4 * 3^j, Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩, ?_⟩
      rw [hcc, h4j]
  have hsum_le : ∑ cl ∈ classes, conjClassCard cl ≤ ∑ j ∈ Finset.Icc 2 b, (Nat.card G / (2 * 3^j) + Nat.card G / (4 * 3^j)) := by
    calc
      ∑ cl ∈ classes, conjClassCard cl = ∑ s ∈ classes.image conjClassCard, s := by
        rw [Finset.sum_image (fun _ _ _ _ he => h he)]
      _ ≤ ∑ s ∈ D.image (fun k => Nat.card G / k), s := Finset.sum_le_sum_of_subset h_img_sub
      _ ≤ ∑ k ∈ D, (Nat.card G / k) := sum_image_le_nat D (fun k => Nat.card G / k)
      _ ≤ ∑ j ∈ Finset.Icc 2 b, ∑ k ∈ ({2 * 3^j, 4 * 3^j} : Finset ℕ), (Nat.card G / k) := by
        dsimp only [D]
        exact sum_biUnion_le_nat (Finset.Icc 2 b) (fun j => ({2 * 3^j, 4 * 3^j} : Finset ℕ)) (fun k => Nat.card G / k)
      _ = ∑ j ∈ Finset.Icc 2 b, (Nat.card G / (2 * 3^j) + Nat.card G / (4 * 3^j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos : 0 < 3^j := by positivity
        rw [Finset.sum_pair (by omega)]
  have hcard_le_sum : 2 * (3^b * 5^c) ≤
      ∑ j ∈ Finset.Icc 2 b, (Nat.card G / (2 * 3^j) + Nat.card G / (4 * 3^j)) := by
    rw [← hS_card]
    exact hS_le_sum.trans hsum_le
  have hterm_eq : ∀ j ∈ Finset.Icc 2 b,
      Nat.card G / (2 * 3^j) + Nat.card G / (4 * 3^j) = 2 * 5^c * (3 * 3^(b - j)) := by
    intro j hj
    have hj_le : j ≤ b := (Finset.mem_Icc.mp hj).2
    have hb_eq : 3^b = 3^j * 3^(b - j) := by
      rw [← pow_add]
      congr 1
      omega
    have hd1 : Nat.card G = (2 * 3^j) * (4 * 3^(b - j) * 5^c) := by
      rw [hn, hb_eq]; ring
    have hd2 : Nat.card G = (4 * 3^j) * (2 * 3^(b - j) * 5^c) := by
      rw [hn, hb_eq]; ring
    have hdiv1 : Nat.card G / (2 * 3^j) = 4 * 3^(b - j) * 5^c := by
      rw [hd1, Nat.mul_div_cancel_left _ (by positivity)]
    have hdiv2 : Nat.card G / (4 * 3^j) = 2 * 3^(b - j) * 5^c := by
      rw [hd2, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv1, hdiv2]
    ring

  have hbound : 2 * (3^b * 5^c) ≤ (2 * 5^c) * (3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := by
    calc
      2 * (3^b * 5^c) ≤ ∑ j ∈ Finset.Icc 2 b, (Nat.card G / (2 * 3^j) + Nat.card G / (4 * 3^j)) := hcard_le_sum
      _ = ∑ j ∈ Finset.Icc 2 b, 2 * 5^c * (3 * 3^(b - j)) := Finset.sum_congr rfl hterm_eq
      _ = (2 * 5^c) * (3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hcancel : 3^b ≤ 3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j) := by
    have h1 : (2 * 5^c) * 3^b ≤ (2 * 5^c) * (3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := by
      calc
        (2 * 5^c) * 3^b = 2 * (3^b * 5^c) := by ring
        _ ≤ (2 * 5^c) * (3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := hbound
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h2mul : 2 * 3^b ≤ 3 * (3^(b - 1) - 1) := by
    calc
      2 * 3^b ≤ 2 * (3 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := Nat.mul_le_mul_left 2 hcancel
      _ = 3 * (2 * ∑ j ∈ Finset.Icc 2 b, 3^(b - j)) := by ring
      _ = 3 * (3^(b - 1) - 1) := by rw [sum_geom_three b hb]
  have hb_eq : 3^b = 3 * 3^(b - 1) := by
    have : b = 1 + (b - 1) := by omega
    nth_rw 1 [this]
    rw [pow_add, pow_one]
  rw [hb_eq] at h2mul
  set t := 3^(b - 1)
  have hpow_pos : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  omega

end H1Part2

namespace H1Part3
open Subgroup ConjClasses ConjugacyClassSizes Finset
open scoped Classical

private lemma self_le_cent {G : Type*} [Group G] (x : G) :
    zpowers x ≤ centralizer ({x} : Set G) :=
  zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)

private lemma orderOf_conj' {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  orderOf_eq_orderOf_iff.mpr (fun n => by simp [conj_pow])

private lemma card_lt_of_ssubset {G : Type*} [Group G] [Fintype G] {H K : Subgroup G}
    (hHK : H ≤ K) {x : G} (hxK : x ∈ K) (hxH : x ∉ H) :
    Nat.card H < Nat.card K := by
  apply lt_of_le_of_ne (Subgroup.card_le_of_le hHK)
  intro heq
  exact hxH ((Subgroup.eq_of_le_of_card_ge hHK (le_of_eq heq.symm)) ▸ hxK)

private lemma class_mul_cent {G : Type*} [Group G] [Fintype G] (x : G) :
    conjClassCard (ConjClasses.mk x) * Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer]
  simp only [Nat.card_eq_fintype_card, ConjClasses.card_carrier]
  apply Nat.div_mul_cancel
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (MulAction.stabilizer (ConjAct G) x).card_subgroup_dvd_card

private lemma isConj_of_card_cent_eq {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x y : G}
    (hxy : Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G))) :
    IsConj x y := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  apply h
  have hx := class_mul_cent x
  have hy := class_mul_cent y
  rw [hxy] at hx
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hx.trans hy.symm)

private lemma card_cent_eq_of_isConj {G : Type*} [Group G] [Fintype G] {x y : G}
    (hxy : IsConj x y) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G)) := by
  have hx := class_mul_cent x
  have hy := class_mul_cent y
  have hm : ConjClasses.mk x = ConjClasses.mk y := ConjClasses.mk_eq_mk_iff_isConj.mpr hxy
  rw [hm] at hx
  have hcpos : 0 < conjClassCard (ConjClasses.mk y) := by
    rw [← hy] at *
    exact Nat.pos_of_mul_pos_right (hx.symm ▸ Nat.card_pos (α := G))
  exact Nat.eq_of_mul_eq_mul_left hcpos (hx.trans hy.symm)

private lemma sign_of_involution_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ n : ℕ, ∀ f : Equiv.Perm α, (∀ x, f (f x) = x) → #f.support ≤ n →
      Even #f.support ∧ Equiv.Perm.sign f = (-1) ^ (#f.support / 2) := by
  intro n
  induction n with
  | zero =>
    intro f hf hle
    have h0 : #f.support = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]
    have hf1 : f = 1 := by
      ext x
      have hx : x ∉ f.support := by
        rw [Finset.card_eq_zero.mp h0]
        simp
      simpa [Equiv.Perm.mem_support] using hx
    subst hf1
    simp
  | succ n ih =>
    intro f hf hle
    by_cases h0 : #f.support = 0
    · rw [h0]
      have hf1 : f = 1 := by
        ext x
        have hx : x ∉ f.support := by
          rw [Finset.card_eq_zero.mp h0]
          simp
        simpa [Equiv.Perm.mem_support] using hx
      subst hf1
      simp
    · have hne : f.support.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨x, hx⟩ := hne
      have hfx : f x ≠ x := (Equiv.Perm.mem_support).mp hx
      let s := Equiv.swap x (f x)
      let g := s * f
      have hg_inv : ∀ y, g (g y) = y := by
        intro y
        change s (f (s (f y))) = y
        by_cases hy1 : y = x
        · subst hy1
          simp [s, Equiv.swap_apply_right]
        · by_cases hy2 : y = f x
          · subst hy2
            simp [s, hf, Equiv.swap_apply_left]
          · have hfy1 : f y ≠ x := by
              intro he
              apply hy2
              calc y = f (f y) := (hf y).symm
                _ = f x := by rw [he]
            have hfy2 : f y ≠ f x := fun he => hy1 (f.injective he)
            have hs1 : s (f y) = f y := Equiv.swap_apply_of_ne_of_ne hfy1 hfy2
            rw [hs1, hf y]
            exact Equiv.swap_apply_of_ne_of_ne hy1 hy2
      have hgx : g x = x := by
        change s (f x) = x
        simp [s]
      have hgfx : g (f x) = f x := by
        change s (f (f x)) = f x
        rw [hf x]
        simp [s]
      have hgsup : g.support = (f.support.erase x).erase (f x) := by
        ext y
        simp only [Equiv.Perm.mem_support, Finset.mem_erase, ne_eq]
        constructor
        · intro hy
          have hyfx : y ≠ f x := fun he => hy (he ▸ hgfx)
          have hyx : y ≠ x := fun he => hy (he ▸ hgx)
          refine ⟨hyfx, hyx, ?_⟩
          intro he
          apply hy
          change s (f y) = y
          rw [he]
          exact Equiv.swap_apply_of_ne_of_ne hyx hyfx
        · rintro ⟨hyfx, hyx, hyf⟩
          change s (f y) ≠ y
          have hfy1 : f y ≠ x := by
            intro he
            apply hyfx
            calc y = f (f y) := (hf y).symm
              _ = f x := by rw [he]
          have hfy2 : f y ≠ f x := fun he => hyx (f.injective he)
          rw [Equiv.swap_apply_of_ne_of_ne hfy1 hfy2]
          exact hyf
      have hfx_mem : f x ∈ f.support.erase x := by
        rw [Finset.mem_erase, Equiv.Perm.mem_support]
        exact ⟨hfx, fun he => hfx (f.injective he)⟩
      have hcard_g : #g.support + 2 = #f.support := by
        rw [hgsup, Finset.card_erase_of_mem hfx_mem, Finset.card_erase_of_mem hx]
        have h2 : 2 ≤ #f.support := by
          have hsub : ({x, f x} : Finset α) ⊆ f.support := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hx
            · exact (Finset.mem_erase.mp hfx_mem).2
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hfx.symm] at this
          exact this
        omega
      obtain ⟨heven, hsign⟩ := ih g hg_inv (by omega)
      refine ⟨?_, ?_⟩
      · rw [← hcard_g]
        exact heven.add (by decide)
      · have hfg : f = s * g := by
          ext y
          simp [g, s]
        have hdiv : #f.support / 2 = #g.support / 2 + 1 := by omega
        rw [hdiv, pow_succ', hfg, map_mul, Equiv.Perm.sign_swap hfx.symm, hsign, mul_comm]

private lemma sign_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (hf : ∀ x, f (f x) = x) :
    Even #f.support ∧ Equiv.Perm.sign f = (-1) ^ (#f.support / 2) :=
  sign_of_involution_aux #f.support f hf le_rfl

private lemma normal_index_two_ker_sign {H : Type*} [Group H] [Fintype H]
    (φ : H →* ℤˣ) (hφ : ∃ x : H, φ x = -1) :
    φ.ker.Normal ∧ Nat.card φ.ker * 2 = Nat.card H := by
  refine ⟨φ.normal_ker, ?_⟩
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact hφ
  have heq : H ⧸ φ.ker ≃* ℤˣ := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
    decide
  rw [← hidx]
  exact φ.ker.card_mul_index

private lemma odd_order_mem_normal_index_two {H : Type*} [Group H] [Fintype H]
    {K : Subgroup H} (hK : Nat.card K * 2 = Nat.card H) [K.Normal]
    {x : H} (hx : Odd (orderOf x)) : x ∈ K := by
  have hidx : K.index = 2 := by
    have hmul := K.card_mul_index
    have hpos : 0 < Nat.card K := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hK.symm)
  have hcardQ : Nat.card (H ⧸ K) = 2 := hidx
  let q : H ⧸ K := QuotientGroup.mk x
  have hq2 : q ^ 2 = 1 := by
    rw [← hcardQ, Nat.card_eq_fintype_card, pow_card_eq_one]
  have hqx : q ^ orderOf x = 1 := by
    change QuotientGroup.mk (x ^ orderOf x) = 1
    rw [pow_orderOf_eq_one, QuotientGroup.mk_one]
  have hcop : Nat.Coprime 2 (orderOf x) := Nat.coprime_two_left.mpr hx
  have hq1 : q = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one] at hq2 hqx
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd hqx hq2))
  exact (QuotientGroup.eq_one_iff x).mp hq1

private lemma normal_of_index_two {H : Type*} [Group H] [Fintype H]
    {K : Subgroup H} (hK : K.index = 2) : K.Normal := by
  refine ⟨fun n hn g => ?_⟩
  by_cases hg : g ∈ K
  · exact K.mul_mem (K.mul_mem hg hn) (K.inv_mem hg)
  · have hg1 : (QuotientGroup.mk g : H ⧸ K) ≠ QuotientGroup.mk 1 := by
      intro he
      exact hg (by simpa using QuotientGroup.eq.mp he.symm)
    by_contra hnot
    have hconj1 : (QuotientGroup.mk (g * n * g⁻¹) : H ⧸ K) ≠ QuotientGroup.mk 1 := by
      intro he
      exact hnot (by simpa using QuotientGroup.eq.mp he.symm)
    have huniq := (Nat.card_eq_two_iff' (QuotientGroup.mk (1 : H) : H ⧸ K)).mp hK
    have heq : (QuotientGroup.mk (g * n * g⁻¹) : H ⧸ K) = QuotientGroup.mk g :=
      huniq.unique hconj1 hg1
    have hmem : g⁻¹ * (g * n * g⁻¹) ∈ K := QuotientGroup.eq.mp heq.symm
    have hginv : n * g⁻¹ ∈ K := by simpa [mul_assoc] using hmem
    have : g⁻¹ ∈ K := by simpa using K.mul_mem (K.inv_mem hn) hginv
    exact hg (inv_inv g ▸ K.inv_mem this)

private lemma normal_odd_of_normal_index_two {G : Type*} [Group G] [Fintype G]
    {M : Subgroup G} [M.Normal] {m : ℕ} (hm_odd : Odd m) (hM : Nat.card M = 2 * m)
    {t : G} (htM : t ∈ M) (ht2 : t ^ 2 = 1) (ht1 : t ≠ 1) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = m := by
  let ψ : M →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom M M)
  have hψ_t : ψ ⟨t, htM⟩ = -1 := by
    let σ := MulAction.toPermHom M M ⟨t, htM⟩
    have hσ2 : ∀ x : M, σ (σ x) = x := by
      intro x
      change ⟨t, htM⟩ * (⟨t, htM⟩ * x) = x
      ext
      simp [← mul_assoc, ← sq, ht2]
    have hσ_nofix : ∀ x : M, σ x ≠ x := by
      intro x hx
      have he : t * (x : G) = (x : G) := congrArg Subtype.val hx
      exact ht1 (mul_right_cancel (b := (x : G)) (by simpa using he))
    have hsup : σ.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, hσ_nofix x]
    have hcard_sup : #σ.support = 2 * m := by
      rw [hsup, Finset.card_univ, ← Nat.card_eq_fintype_card, hM]
    change Equiv.Perm.sign σ = -1
    rw [(sign_of_involution σ hσ2).2, hcard_sup, show 2 * m / 2 = m by omega]
    exact hm_odd.neg_one_pow
  obtain ⟨_, hcard_K_sub⟩ := normal_index_two_ker_sign ψ ⟨⟨t, htM⟩, hψ_t⟩
  have hcard_ker : Nat.card ψ.ker = m := by
    rw [hM] at hcard_K_sub
    omega
  let K : Subgroup G := ψ.ker.map M.subtype
  have hcard_K : Nat.card K = m := by
    rw [← hcard_ker]
    exact Nat.card_congr (Subgroup.equivMapOfInjective ψ.ker M.subtype M.subtype_injective).symm.toEquiv
  have hK_norm : K.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hx
    have hx₁_odd : Odd (orderOf (x₁ : G)) := by
      have ho_sub : orderOf (⟨x₁, hx₁⟩ : ψ.ker) ∣ m := by
        rw [← hcard_ker, Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      have ho_eq : orderOf (x₁ : G) = orderOf (⟨x₁, hx₁⟩ : ψ.ker) := by simp
      rw [ho_eq]
      exact hm_odd.of_dvd_nat ho_sub
    have hconj_M : g * (x₁ : G) * g⁻¹ ∈ M := ‹M.Normal›.conj_mem _ x₁.2 g
    have hconj_odd : Odd (orderOf (⟨g * (x₁ : G) * g⁻¹, hconj_M⟩ : M)) := by
      have hcoe : orderOf (⟨g * (x₁ : G) * g⁻¹, hconj_M⟩ : M) = orderOf (g * (x₁ : G) * g⁻¹) :=
        (Subgroup.orderOf_coe _).symm
      rw [hcoe, orderOf_conj']
      exact hx₁_odd
    have hψ_conj : ψ ⟨g * (x₁ : G) * g⁻¹, hconj_M⟩ = 1 := by
      have h1 : (ψ ⟨g * (x₁ : G) * g⁻¹, hconj_M⟩) ^ orderOf (⟨g * (x₁ : G) * g⁻¹, hconj_M⟩ : M) = 1 := by
        rw [← map_pow, pow_orderOf_eq_one, map_one]
      rcases Int.units_eq_one_or (ψ ⟨g * (x₁ : G) * g⁻¹, hconj_M⟩) with hu | hu
      · exact hu
      · rw [hu, hconj_odd.neg_one_pow] at h1
        exact absurd h1 (by decide)
    exact ⟨⟨g * (x₁ : G) * g⁻¹, hconj_M⟩, hψ_conj, rfl⟩
  exact ⟨K, hK_norm, hcard_K⟩

private lemma conj_inv_of_fixed_point_free_involution {K : Type*} [Group K] [Fintype K]
    (σ : K →* K) (hσ2 : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x → x = 1) :
    (∀ x, σ x = x⁻¹) ∧ (∀ x y : K, x * y = y * x) := by
  let f : K → K := fun x => x⁻¹ * σ x
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : x⁻¹ * σ x = y⁻¹ * σ y := hxy
    have h2 : y * x⁻¹ = σ y * (σ x)⁻¹ := by
      calc y * x⁻¹ = y * (x⁻¹ * σ x) * (σ x)⁻¹ := by group
        _ = y * (y⁻¹ * σ y) * (σ x)⁻¹ := by rw [h1]
        _ = σ y * (σ x)⁻¹ := by group
    have h3 : σ (y * x⁻¹) = y * x⁻¹ := by
      rw [map_mul, map_inv, h2]
    have h4 := hfix (y * x⁻¹) h3
    exact (mul_inv_eq_one.mp h4).symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  have hinv : ∀ y : K, σ y = y⁻¹ := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change σ (x⁻¹ * σ x) = (x⁻¹ * σ x)⁻¹
    rw [map_mul, map_inv, hσ2 x, mul_inv_rev, inv_inv]
  refine ⟨hinv, ?_⟩
  intro x y
  have h1 : (x⁻¹ * y⁻¹)⁻¹ = x⁻¹⁻¹ * y⁻¹⁻¹ := by
    rw [← hinv (x⁻¹ * y⁻¹), map_mul, hinv x⁻¹, hinv y⁻¹]
  have h2 : (x⁻¹ * y⁻¹)⁻¹ = y * x := by group
  rw [h2, inv_inv, inv_inv] at h1
  exact h1.symm

private lemma klein4_subgroup {M : Type*} [Group M] [Fintype M] (a b : M)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) :
    ∃ V : Subgroup M, Nat.card V = 4 ∧ a ∈ V ∧ b ∈ V ∧
      (∀ x y : M, x ∈ V → y ∈ V → x * y = y * x) ∧
      (∀ x ∈ V, x = 1 ∨ x = a ∨ x = b ∨ x = a * b) := by
  let V : Subgroup M := {
    carrier := ({1, a, b, a * b} : Finset M)
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy ⊢
      rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
        rw [hx, hy]
      · simp
      · simp
      · simp
      · simp
      · simp
      · left; exact ha2
      · simp
      · right; right; left; rw [← mul_assoc, ha2, one_mul]
      · simp
      · right; right; right; exact hab.symm
      · left; exact hb2
      · right; left; rw [← mul_assoc, ← hab, mul_assoc, hb2, mul_one]
      · simp
      · right; right; left; rw [mul_assoc, ← hab, ← mul_assoc, ha2, one_mul]
      · right; left; rw [mul_assoc, hb2, mul_one]
      · left
        calc (a * b) * (a * b) = a * (b * a) * b := by group
          _ = a * (a * b) * b := by rw [hab]
          _ = (a * a) * (b * b) := by group
          _ = 1 := by rw [ha2, hb2, mul_one]
    inv_mem' := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
      have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · simp
      · simp [hainv]
      · simp [hbinv]
      · right; right; right; rw [mul_inv_rev, hainv, hbinv, hab]
  }
  have hcardV : Nat.card V = 4 := by
    have heq : Nat.card V = Nat.card ↥({1, a, b, a * b} : Finset M) :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun x => Iff.rfl))
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hab1 : a * b ≠ 1 := by
      intro he
      have : a = b⁻¹ := eq_inv_of_mul_eq_one_left he
      exact hne (this.trans (inv_eq_of_mul_eq_one_right hb2))
    have haba : a * b ≠ a := fun he => hb1 (mul_left_cancel (a := a) (by simpa using he))
    have habb : a * b ≠ b := fun he => ha1 (mul_right_cancel (b := b) (by simpa using he))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals simp [ha1.symm, hb1.symm, hab1.symm, hne, haba.symm, habb.symm]
  have h_aba : a * (a * b) = (a * b) * a := by
    calc a * (a * b) = (a * a) * b := by group
      _ = b := by rw [ha2, one_mul]
      _ = b * (a * a) := by rw [ha2, mul_one]
      _ = (b * a) * a := by group
      _ = (a * b) * a := by rw [hab]
  have h_bab : b * (a * b) = (a * b) * b := by
    calc b * (a * b) = b * (b * a) := by rw [hab]
      _ = (b * b) * a := by group
      _ = a := by rw [hb2, one_mul]
      _ = a * (b * b) := by rw [hb2, mul_one]
      _ = (a * b) * b := by group
  refine ⟨V, hcardV, by simp [V], by simp [V], ?_, ?_⟩
  · intro x y hx hy
    simp only [V, Subgroup.mem_mk, Finset.coe_insert, Finset.coe_singleton] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      rw [hx, hy]
    all_goals first
      | rfl
      | exact (one_mul _).trans (mul_one _).symm
      | exact (mul_one _).trans (one_mul _).symm
      | exact hab
      | exact hab.symm
      | exact h_aba
      | exact h_aba.symm
      | exact h_bab
      | exact h_bab.symm
  · intro x hx
    simpa [V] using hx

private lemma card_cent_z_inf_cent_u
    {G : Type} [Group G] [Fintype G]
    (z u r w : G)
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hcu : Nat.card (centralizer ({u} : Set G)) = 12)
    (hw3 : orderOf w = 3) (hwu : w ∈ centralizer ({u} : Set G))
    (hcuw : centralizer ({u} : Set G) ⊓ centralizer ({w} : Set G) = zpowers (u * w))
    (huz : u * z = z * u) (hrz : r * z = z * r) :
    u ≠ z ∧ Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) = 4 := by
  have hz1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
  have hu1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
  have hu_ne_z : u ≠ z := by
    intro he
    have hur' : z * r * z⁻¹ = r⁻¹ := by rwa [he] at hur
    have h1 : r⁻¹ = r := by
      calc r⁻¹ = z * r * z⁻¹ := hur'.symm
        _ = r * z * z⁻¹ := by rw [hrz]
        _ = r := by group
    have h2 : r ^ 2 = 1 := by
      rw [sq]
      calc r * r = r * r⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel r
    rw [hr2] at h2
    exact hz1 h2
  refine ⟨hu_ne_z, ?_⟩
  have huu : u * u = 1 := by rw [← sq, ← hu2, pow_orderOf_eq_one]
  have hzz : z * z = 1 := by rw [← sq, ← hz2, pow_orderOf_eq_one]
  obtain ⟨U, hcardU, huU, hzU, _, hU_el⟩ := klein4_subgroup u z huu hzz huz hu1 hz1 hu_ne_z
  have hzL : z ∈ centralizer ({z} : Set G) := self_le_cent z (mem_zpowers z)
  have huL : u ∈ centralizer ({z} : Set G) := mem_centralizer_singleton_iff.mpr huz
  have hUL : U ≤ centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G) := by
    intro x hx
    rcases hU_el x hx with hx1 | hxu | hxz | hxuz
    · rw [hx1]; exact Subgroup.one_mem _
    · rw [hxu]; exact ⟨huL, self_le_cent u (mem_zpowers u)⟩
    · rw [hxz]; exact ⟨hzL, mem_centralizer_singleton_iff.mpr huz.symm⟩
    · rw [hxuz]; exact Subgroup.mul_mem _ ⟨huL, self_le_cent u (mem_zpowers u)⟩
        ⟨hzL, mem_centralizer_singleton_iff.mpr huz.symm⟩
  have h4dvd : 4 ∣ Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) := by
    rw [← hcardU]
    exact Subgroup.card_dvd_of_le hUL
  have hdvd12 : Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) ∣ 12 := by
    rw [← hcu]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hw_not_L : w ∉ centralizer ({z} : Set G) := by
    intro hwL
    have hzw : z ∈ centralizer ({w} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp hwL).symm
    have hzuw : z ∈ zpowers (u * w) := by
      rw [← hcuw]
      exact ⟨mem_centralizer_singleton_iff.mpr huz.symm, hzw⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzuw
    have huw_comm : Commute u w := (mem_centralizer_singleton_iff.mp hwu).symm
    have ho_uw : orderOf (u * w) = 6 := by
      have hcop : Nat.Coprime (orderOf u) (orderOf w) := by rw [hu2, hw3]; decide
      rw [huw_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hu2, hw3]
    have h2k : (u * w) ^ (2 * k) = 1 := by
      have hz2z : z ^ (2 : ℤ) = 1 := by
        exact_mod_cast (by rw [← hz2, pow_orderOf_eq_one] : z ^ 2 = 1)
      calc (u * w) ^ (2 * k) = ((u * w) ^ k) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
        _ = z ^ (2 : ℤ) := by rw [hk]
        _ = 1 := hz2z
    have h6dvd : (6 : ℤ) ∣ 2 * k := by
      have hd : (orderOf (u * w) : ℤ) ∣ 2 * k := orderOf_dvd_iff_zpow_eq_one.mpr h2k
      rwa [ho_uw] at hd
    have h3dvd : (3 : ℤ) ∣ k := by omega
    obtain ⟨m, rfl⟩ := h3dvd
    have hpow3 : (u * w) ^ (3 : ℤ) = u := by
      have hw3n : w ^ 3 = 1 := by rw [← hw3, pow_orderOf_eq_one]
      have hu2n : u ^ 2 = 1 := by rw [← hu2, pow_orderOf_eq_one]
      have hpow3n : (u * w) ^ (3 : ℕ) = u := by
        rw [huw_comm.mul_pow, hw3n, mul_one, show (3 : ℕ) = 2 + 1 by rfl,
          pow_succ, hu2n, one_mul]
      exact_mod_cast hpow3n
    have hzu : z = u ^ m := by
      rw [← hk, zpow_mul, hpow3]
    have hum : u ^ m = u ∨ u ^ m = 1 := by
      have h2m : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hu_sq : u ^ (2 : ℤ) = 1 := by
        exact_mod_cast (by rw [← hu2, pow_orderOf_eq_one] : u ^ 2 = 1)
      rcases h2m with hm0 | hm1
      · right
        obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
        rw [zpow_mul, hu_sq, one_zpow]
      · left
        have hm2 : m = 2 * (m / 2) + 1 := by omega
        rw [hm2, zpow_add, zpow_mul, hu_sq, one_zpow, one_mul, zpow_one]
    rcases hum with h1 | h1
    · exact hu_ne_z (h1.symm.trans hzu.symm)
    · exact hz1 (hzu.trans h1)
  have hlt12 : Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) < 12 := by
    rw [← hcu]
    exact card_lt_of_ssubset inf_le_right hwu (fun hw_mem => hw_not_L hw_mem.1)
  rcases h4dvd with ⟨t, ht⟩
  rw [ht] at hdvd12 hlt12
  have ht1 : t = 1 := by
    have hd3 : t ∣ 3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdvd12
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      exact absurd ht Nat.card_pos.ne'
    have := Nat.le_of_dvd (by decide) hd3
    interval_cases t <;> omega
  rw [ht, ht1, mul_one]

private lemma card_cent_uH_eq_four
    {G : Type} [Group G] [Fintype G]
    (z u r : G)
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hzL : z ∈ centralizer ({z} : Set G)) (huL : u ∈ centralizer ({z} : Set G))
    (hrL : r ∈ centralizer ({z} : Set G))
    (hcard_Cuz : Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) = 4) :
    let L := centralizer ({z} : Set G)
    let zL : L := ⟨z, hzL⟩
    let uL : L := ⟨u, huL⟩
    let Z : Subgroup L := zpowers zL
    have : Z.Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have hzL_c : zL ∈ Subgroup.center L := by
        rw [Subgroup.mem_center_iff]; intro x; ext; exact mem_centralizer_singleton_iff.mp x.2
      have hcomm : Commute g zL := Subgroup.mem_center_iff.mp hzL_c g
      have : g * zL ^ k * g⁻¹ = zL ^ k := by rw [hcomm.zpow_right k]; group
      rw [this]; exact Subgroup.zpow_mem Z (mem_zpowers zL) k
    Nat.card ↥(centralizer ({QuotientGroup.mk' Z uL} : Set (L ⧸ Z))) = 4 := by
  intro L zL uL Z hZ_norm
  let H := L ⧸ Z
  let q : L →* H := QuotientGroup.mk' Z
  let rL : L := ⟨r, hrL⟩
  let uH : H := q uL
  let rH : H := q rL
  have hz_ne_1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
  have ho_zL : orderOf zL = 2 := (Subgroup.orderOf_coe zL).symm.trans hz2
  have hcardZ : Nat.card Z = 2 := (Nat.card_zpowers zL).trans ho_zL
  let Mu : Subgroup L := (centralizer ({uH} : Set H)).comap q
  have hr_u_conj : r * u * r⁻¹ = u * z := by
    have hur1 : u * r * u = r⁻¹ := by
      have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hu2, pow_orderOf_eq_one])
      simpa [huinv] using hur
    have hru_r : r * u * r = u := by
      have h1 : (r * u * r) * u = 1 := by
        calc (r * u * r) * u = r * (u * r * u) := by group
          _ = r * r⁻¹ := by rw [hur1]
          _ = 1 := mul_inv_cancel r
      have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hu2, pow_orderOf_eq_one])
      exact (eq_inv_of_mul_eq_one_left h1).trans huinv
    have hrinv : r⁻¹ = r * (r ^ 2)⁻¹ := by group
    calc r * u * r⁻¹ = r * u * (r * (r ^ 2)⁻¹) := by rw [hrinv]
      _ = (r * u * r) * z⁻¹ := by rw [hr2]; group
      _ = u * z := by
        rw [hru_r, inv_eq_of_mul_eq_one_right (by rw [← sq, ← hz2, pow_orderOf_eq_one])]
  have hrL_Mu : rL ∈ Mu := by
    change q rL ∈ centralizer ({uH} : Set H)
    rw [mem_centralizer_singleton_iff]
    change rH * uH = uH * rH
    have h1 : q (rL * uL * rL⁻¹) = q uL := by
      have hruz : rL * uL * rL⁻¹ = uL * zL := by ext; exact hr_u_conj
      rw [hruz, map_mul]
      have hz1 : q zL = 1 := (QuotientGroup.eq_one_iff zL).mpr (mem_zpowers zL)
      rw [hz1, mul_one]
    have h2 : q (rL * uL * rL⁻¹) = rH * uH * rH⁻¹ := by simp [q, rH, uH, map_mul, map_inv]
    rw [h2] at h1
    calc rH * uH = (rH * uH * rH⁻¹) * rH := by group
      _ = uH * rH := by rw [h1]
  have hcard_Mu : Nat.card Mu = 8 := by
    have h_orb_le : ∀ g : Mu, (g : L) * uL * (g : L)⁻¹ = uL ∨ (g : L) * uL * (g : L)⁻¹ = uL * zL := by
      intro g
      have hg : q (g : L) ∈ centralizer ({uH} : Set H) := g.2
      have hq_conj : q ((g : L) * uL * (g : L)⁻¹) = q uL := by
        rw [map_mul, map_mul, map_inv]
        have hcomm := mem_centralizer_singleton_iff.mp hg
        change q (g : L) * uH = uH * q (g : L) at hcomm
        calc q (g : L) * uH * (q (g : L))⁻¹ = uH * q (g : L) * (q (g : L))⁻¹ := by rw [hcomm]
          _ = uH := by group
      have hq_inv : q (((g : L) * uL * (g : L)⁻¹)⁻¹ * uL) = 1 := by
        rw [map_mul, map_inv, hq_conj, inv_mul_cancel]
      have hmemZ : ((g : L) * uL * (g : L)⁻¹)⁻¹ * uL ∈ Z := (QuotientGroup.eq_one_iff _).mp hq_inv
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmemZ
      have hzL_sq : zL ^ (2 : ℤ) = 1 := by
        exact_mod_cast (by rw [← ho_zL, pow_orderOf_eq_one] : zL ^ 2 = 1)
      have h2m : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h2m with hm0 | hm1
      · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
        rw [zpow_mul, hzL_sq, one_zpow] at hk
        left
        calc (g : L) * uL * (g : L)⁻¹ = ((g : L) * uL * (g : L)⁻¹) * 1 := by group
          _ = ((g : L) * uL * (g : L)⁻¹) * (((g : L) * uL * (g : L)⁻¹)⁻¹ * uL) := by rw [← hk]
          _ = uL := by group
      · have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, zpow_add, zpow_mul, hzL_sq, one_zpow, one_mul, zpow_one] at hk
        right
        have h1 : ((g : L) * uL * (g : L)⁻¹)⁻¹ * uL = zL := hk.symm
        have hzL_inv : zL⁻¹ = zL := inv_eq_of_mul_eq_one_right (by rw [← sq, ← ho_zL, pow_orderOf_eq_one])
        have h2 : uL⁻¹ * ((g : L) * uL * (g : L)⁻¹) = zL⁻¹ := by
          have := congrArg Inv.inv h1
          simpa [mul_inv_rev, inv_inv] using this
        calc (g : L) * uL * (g : L)⁻¹ = uL * (uL⁻¹ * ((g : L) * uL * (g : L)⁻¹)) := by group
          _ = uL * zL⁻¹ := by rw [h2]
          _ = uL * zL := by rw [hzL_inv]
    let f_conj : Mu → ({uL, uL * zL} : Finset L) := fun g =>
      ⟨(g : L) * uL * (g : L)⁻¹, by
        rcases h_orb_le g with h1 | h1 <;> simp [h1]⟩
    let S_u : Subgroup Mu := (centralizer ({uL} : Set L)).subgroupOf Mu
    have hS_u_card : Nat.card S_u = 4 := by
      let e1 : S_u ≃* ↥(L ⊓ centralizer ({u} : Set G)) := {
        toFun := fun x => ⟨((x : Mu) : L).1, ⟨((x : Mu) : L).2, by
          have hx := mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp x.2)
          change ((x : Mu) : L).1 ∈ centralizer ({u} : Set G)
          rw [mem_centralizer_singleton_iff]
          exact congrArg Subtype.val hx⟩⟩
        invFun := fun y => ⟨⟨⟨y.1, y.2.1⟩, by
          change q ⟨y.1, y.2.1⟩ ∈ centralizer ({uH} : Set H)
          rw [mem_centralizer_singleton_iff]
          have hyu := mem_centralizer_singleton_iff.mp y.2.2
          have hyuL : ⟨y.1, y.2.1⟩ * uL = uL * ⟨y.1, y.2.1⟩ := by ext; exact hyu
          simpa [q, uH, ← map_mul] using congrArg q hyuL⟩, by
          rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
          ext; exact mem_centralizer_singleton_iff.mp y.2.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        map_mul' := fun _ _ => rfl
      }
      rw [Nat.card_congr e1.toEquiv, hcard_Cuz]
    have h_fib : ∀ g₁ g₂ : Mu, f_conj g₁ = f_conj g₂ ↔ g₁⁻¹ * g₂ ∈ S_u := by
      intro g₁ g₂
      rw [Subtype.ext_iff]
      change (g₁ : L) * uL * (g₁ : L)⁻¹ = (g₂ : L) * uL * (g₂ : L)⁻¹ ↔
        ((g₁⁻¹ * g₂ : Mu) : L) ∈ centralizer ({uL} : Set L)
      rw [mem_centralizer_singleton_iff]
      change (g₁ : L) * uL * (g₁ : L)⁻¹ = (g₂ : L) * uL * (g₂ : L)⁻¹ ↔
        ((g₁ : L)⁻¹ * (g₂ : L)) * uL = uL * ((g₁ : L)⁻¹ * (g₂ : L))
      constructor
      · intro he
        calc ((g₁ : L)⁻¹ * (g₂ : L)) * uL
            = (g₁ : L)⁻¹ * ((g₂ : L) * uL * (g₂ : L)⁻¹) * (g₂ : L) := by group
          _ = (g₁ : L)⁻¹ * ((g₁ : L) * uL * (g₁ : L)⁻¹) * (g₂ : L) := by rw [he]
          _ = uL * ((g₁ : L)⁻¹ * (g₂ : L)) := by group
      · intro he
        calc (g₁ : L) * uL * (g₁ : L)⁻¹
            = (g₁ : L) * (uL * ((g₁ : L)⁻¹ * (g₂ : L))) * (g₂ : L)⁻¹ := by group
          _ = (g₁ : L) * (((g₁ : L)⁻¹ * (g₂ : L)) * uL) * (g₂ : L)⁻¹ := by rw [he]
          _ = (g₂ : L) * uL * (g₂ : L)⁻¹ := by group
    have hf_surj : Function.Surjective f_conj := by
      rintro ⟨y, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · refine ⟨1, by ext; simp [f_conj, hy]⟩
      · refine ⟨⟨rL, hrL_Mu⟩, by ext; exact hr_u_conj.trans (congrArg Subtype.val hy).symm⟩
    let e2 : Mu ⧸ S_u ≃ ({uL, uL * zL} : Finset L) :=
      Equiv.ofBijective (Quotient.lift f_conj (fun g₁ g₂ hrel => by
        apply (h_fib g₁ g₂).mpr
        simpa [QuotientGroup.leftRel_apply] using hrel))
        ⟨fun a b hab => by
          obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
          obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
          apply Quotient.sound
          simpa [QuotientGroup.leftRel_apply] using (h_fib g₁ g₂).mp hab,
         fun y => by
          obtain ⟨g, rfl⟩ := hf_surj y
          exact ⟨Quotient.mk _ g, rfl⟩⟩
    have hcard_pair : Fintype.card ({uL, uL * zL} : Finset L) = 2 := by
      rw [Fintype.card_coe]
      apply Finset.card_pair
      intro he
      have : zL = 1 := mul_left_cancel (a := uL) (by simpa using he.symm)
      exact hz_ne_1 (congrArg Subtype.val this)
    have hmul := S_u.card_mul_index
    change Nat.card S_u * Nat.card (Mu ⧸ S_u) = Nat.card Mu at hmul
    rw [hS_u_card, Nat.card_congr e2, Nat.card_eq_fintype_card, hcard_pair] at hmul
    exact hmul.symm
  have h_Z_le_Mu : Z ≤ Mu := by
    intro x hx
    change q x ∈ centralizer ({uH} : Set H)
    have : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [this]
    exact Subgroup.one_mem _
  let φ_Mu : Mu →* centralizer ({uH} : Set H) := {
    toFun := fun g => ⟨q g.1, g.2⟩
    map_one' := by ext; simp
    map_mul' := fun a b => by ext; simp
  }
  have hφ_surj : Function.Surjective φ_Mu := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z y
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change q x ∈ centralizer ({uH} : Set H); rwa [hx]
    · ext; exact hx
  have hker : φ_Mu.ker = Z.subgroupOf Mu := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [Subtype.ext_iff, Subgroup.coe_one]
    exact QuotientGroup.eq_one_iff (g : L)
  have heq := QuotientGroup.quotientKerEquivOfSurjective φ_Mu hφ_surj
  have hidx_eq : (Z.subgroupOf Mu).index = φ_Mu.ker.index := by rw [hker]
  have hcard_quot : Nat.card (Mu ⧸ Z.subgroupOf Mu) = Nat.card (centralizer ({uH} : Set H)) := by
    change (Z.subgroupOf Mu).index = Nat.card (centralizer ({uH} : Set H))
    rw [hidx_eq]
    exact Nat.card_congr heq.toEquiv
  have hcard_ker : Nat.card (Z.subgroupOf Mu) = 2 := by
    rw [← hcardZ]
    exact Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩) ⟨
      by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab; have h_eq : a = b := Subtype.mk.inj hab; subst h_eq; rfl,
      fun y => ⟨⟨⟨y.1, h_Z_le_Mu y.2⟩, y.2⟩, rfl⟩⟩)
  have hmul := (Z.subgroupOf Mu).card_mul_index
  change Nat.card (Z.subgroupOf Mu) * Nat.card (Mu ⧸ Z.subgroupOf Mu) = Nat.card Mu at hmul
  rw [hcard_ker, hcard_quot, hcard_Mu] at hmul
  change Nat.card ↥(centralizer ({uH} : Set H)) = 4
  omega

private lemma exists_normal_odd_subgroup_of_cent_z
    {G : Type} [Group G] [Fintype G] {e : ℕ}
    (z u r : G)
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hzL : z ∈ centralizer ({z} : Set G))
    (huL : u ∈ centralizer ({z} : Set G))
    (hrL : r ∈ centralizer ({z} : Set G))
    (hu_ne_z : u ≠ z)
    (hcardL : Nat.card ↥(centralizer ({z} : Set G)) = 8 * 3 ^ e)
    (hcard_Cuz : Nat.card ↥(centralizer ({z} : Set G) ⊓ centralizer ({u} : Set G)) = 4) :
    ∃ KL : Subgroup ↥(centralizer ({z} : Set G)), KL.Normal ∧ Nat.card KL = 3 ^ e := by
  let L : Subgroup G := centralizer ({z} : Set G)
  have hz_ne_1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
  have hu_ne_1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
  let zL : L := ⟨z, hzL⟩
  let uL : L := ⟨u, huL⟩
  let rL : L := ⟨r, hrL⟩
  have hzL_center : zL ∈ Subgroup.center L := by
    rw [Subgroup.mem_center_iff]
    intro g; ext; exact mem_centralizer_singleton_iff.mp g.2
  let Z : Subgroup L := zpowers zL
  have hZ_norm : Z.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hcomm : Commute g zL := Subgroup.mem_center_iff.mp hzL_center g
    have : g * zL ^ k * g⁻¹ = zL ^ k := by rw [hcomm.zpow_right k]; group
    rw [this]
    exact Subgroup.zpow_mem Z (mem_zpowers zL) k
  have ho_zL : orderOf zL = 2 := (Subgroup.orderOf_coe zL).symm.trans hz2
  have ho_uL : orderOf uL = 2 := (Subgroup.orderOf_coe uL).symm.trans hu2
  have ho_rL : orderOf rL = 4 := (Subgroup.orderOf_coe rL).symm.trans hr4
  have hcardZ : Nat.card Z = 2 := (Nat.card_zpowers zL).trans ho_zL
  let H := L ⧸ Z
  let q : L →* H := QuotientGroup.mk' Z
  have hcardH : Nat.card H = 4 * 3 ^ e := by
    have hmul := Z.card_mul_index
    change Nat.card Z * Nat.card H = Nat.card L at hmul
    rw [hcardZ, hcardL] at hmul
    omega
  let rH : H := q rL
  let uH : H := q uL
  have hrL_sq : rL ^ 2 = zL := by ext; exact hr2
  have huL_sq : uL ^ 2 = 1 := by ext; rw [Subgroup.coe_pow, Subgroup.coe_one, ← hu2, pow_orderOf_eq_one]
  have hrH_sq : rH ^ 2 = 1 := by
    rw [← map_pow, hrL_sq]
    exact (QuotientGroup.eq_one_iff zL).mpr (mem_zpowers zL)
  have huH_sq : uH ^ 2 = 1 := by rw [← map_pow, huL_sq, map_one]
  have hrH_ne_1 : rH ≠ 1 := by
    intro he
    have hrZ : rL ∈ Z := (QuotientGroup.eq_one_iff rL).mp he
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hrZ
    have hzL_sq : zL ^ (2 : ℤ) = 1 := by
      exact_mod_cast (by rw [← ho_zL, pow_orderOf_eq_one] : zL ^ 2 = 1)
    have hrz1 : rL ^ (2 : ℤ) = 1 := by
      rw [← hk, ← zpow_mul, mul_comm, zpow_mul, hzL_sq, one_zpow]
    have hrz1n : rL ^ 2 = 1 := by exact_mod_cast hrz1
    rw [hrL_sq] at hrz1n
    exact hz_ne_1 (congrArg Subtype.val hrz1n)
  have huH_ne_1 : uH ≠ 1 := by
    intro he
    have huZ : uL ∈ Z := (QuotientGroup.eq_one_iff uL).mp he
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp huZ
    have hzL_sq : zL ^ (2 : ℤ) = 1 := by
      exact_mod_cast (by rw [← ho_zL, pow_orderOf_eq_one] : zL ^ 2 = 1)
    have h2m : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h2m with hm0 | hm1
    · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
      rw [zpow_mul, hzL_sq, one_zpow] at hk
      exact hu_ne_1 (congrArg Subtype.val hk.symm)
    · have hk2 : k = 2 * (k / 2) + 1 := by omega
      rw [hk2, zpow_add, zpow_mul, hzL_sq, one_zpow, one_mul, zpow_one] at hk
      exact hu_ne_z (congrArg Subtype.val hk.symm)
  have h_not_conj_rH_uH : ¬ IsConj rH uH := by
    intro hconj
    obtain ⟨gH, hgH⟩ := isConj_iff.mp hconj
    obtain ⟨gL, hgL⟩ := QuotientGroup.mk'_surjective Z gH
    have hq_eq : q (gL * rL * gL⁻¹) = q uL := by
      rw [map_mul, map_mul, map_inv]
      change q gL * rH * (q gL)⁻¹ = uH
      rw [hgL]
      exact hgH
    have hq_mem : q (gL * rL * gL⁻¹ * uL⁻¹) = 1 := by
      rw [map_mul, map_inv, hq_eq, mul_inv_cancel]
    have hmemZ : gL * rL * gL⁻¹ * uL⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp hq_mem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmemZ
    have h_gr_sq : (gL * rL * gL⁻¹) ^ 2 = 1 := by
      have heq : gL * rL * gL⁻¹ = zL ^ k * uL := by
        calc gL * rL * gL⁻¹ = (gL * rL * gL⁻¹ * uL⁻¹) * uL := by group
          _ = zL ^ k * uL := by rw [hk]
      rw [heq]
      have hcomm : Commute (zL ^ k) uL :=
        Commute.zpow_left (Subgroup.mem_center_iff.mp hzL_center uL).symm k
      rw [hcomm.mul_pow, huL_sq, mul_one]
      have hzL_sq : zL ^ (2 : ℤ) = 1 := by
        exact_mod_cast (by rw [← ho_zL, pow_orderOf_eq_one] : zL ^ 2 = 1)
      have hzLk : (zL ^ k) ^ (2 : ℤ) = 1 := by
        rw [← zpow_mul, mul_comm, zpow_mul, hzL_sq, one_zpow]
      exact_mod_cast hzLk
    have ho_gr : orderOf (gL * rL * gL⁻¹) = 4 := by rw [orderOf_conj', ho_rL]
    have : 4 ∣ 2 := ho_gr ▸ orderOf_dvd_of_pow_eq_one h_gr_sq
    omega
  let X := H ⧸ zpowers uH
  have ho_uH : orderOf uH = 2 := orderOf_eq_prime huH_sq huH_ne_1
  have hcard_zpuH : Nat.card (zpowers uH) = 2 := (Nat.card_zpowers uH).trans ho_uH
  have hcardX : Nat.card X = 2 * 3 ^ e := by
    have hmul := (zpowers uH).card_mul_index
    change Nat.card (zpowers uH) * Nat.card X = Nat.card H at hmul
    rw [hcard_zpuH, hcardH] at hmul
    omega
  let φ : H →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom H X)
  have hφ_r : φ rH = -1 := by
    let σr := MulAction.toPermHom H X rH
    have hσr2 : ∀ x : X, σr (σr x) = x := by
      intro x
      change rH • (rH • x) = x
      rw [← mul_smul, ← sq, hrH_sq, one_smul]
    have hσr_nofix : ∀ x : X, σr x ≠ x := by
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hsmul : QuotientGroup.mk (rH * g) = (QuotientGroup.mk g : X) := hx
      have hmem : g⁻¹ * rH * g ∈ zpowers uH := by
        have := QuotientGroup.eq.mp hsmul.symm
        simpa [mul_assoc] using this
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have h2m : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have huH_sqz : uH ^ (2 : ℤ) = 1 := by exact_mod_cast huH_sq
      rcases h2m with hm0 | hm1
      · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
        rw [zpow_mul, huH_sqz, one_zpow] at hk
        have : rH = 1 := by
          calc rH = g * (g⁻¹ * rH * g) * g⁻¹ := by group
            _ = g * 1 * g⁻¹ := by rw [hk]
            _ = 1 := by group
        exact hrH_ne_1 this
      · have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, zpow_add, zpow_mul, huH_sqz, one_zpow, one_mul, zpow_one] at hk
        exact h_not_conj_rH_uH (isConj_iff.mpr ⟨g⁻¹, by
          calc g⁻¹ * rH * (g⁻¹)⁻¹ = g⁻¹ * rH * g := by group
            _ = uH := hk.symm⟩)
    have hsup : σr.support = Finset.univ := by
      ext x; simp [Equiv.Perm.mem_support, hσr_nofix x]
    have hcard_sup : #σr.support = 2 * 3 ^ e := by
      rw [hsup, Finset.card_univ, ← Nat.card_eq_fintype_card, hcardX]
    have hsign := (sign_of_involution σr hσr2).2
    change Equiv.Perm.sign σr = -1
    rw [hsign, hcard_sup, show 2 * 3 ^ e / 2 = 3 ^ e by omega]
    exact ((by decide : Odd 3).pow).neg_one_pow
  have hcard_CuH : Nat.card (centralizer ({uH} : Set H)) = 4 :=
    card_cent_uH_eq_four z u r hz2 hu2 hr2 hur hzL huL hrL hcard_Cuz
  have hφ_u : φ uH = 1 := by
    let σu := MulAction.toPermHom H X uH
    have hσu2 : ∀ x : X, σu (σu x) = x := by
      intro x
      change uH • (uH • x) = x
      rw [← mul_smul, ← sq, huH_sq, one_smul]
    have hfix_card : #(Finset.univ.filter (fun x : X => σu x = x)) = 2 := by
      have hmem_fix : ∀ g : H, σu (QuotientGroup.mk g) = QuotientGroup.mk g ↔ g ∈ centralizer ({uH} : Set H) := by
        intro g
        change QuotientGroup.mk (uH * g) = (QuotientGroup.mk g : X) ↔ g ∈ centralizer ({uH} : Set H)
        rw [QuotientGroup.eq, mem_centralizer_singleton_iff]
        constructor
        · intro hmem
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
          have huH_sqz : uH ^ (2 : ℤ) = 1 := by exact_mod_cast huH_sq
          have h2m : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases h2m with hm0 | hm1
          · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
            rw [zpow_mul, huH_sqz, one_zpow] at hk
            have h1 : (uH * g)⁻¹ * g = 1 := hk.symm
            have h2 : uH * g = g := eq_of_inv_mul_eq_one h1
            exact (huH_ne_1 (mul_right_cancel (b := g) (by simpa using h2))).elim
          · have hk2 : k = 2 * (k / 2) + 1 := by omega
            rw [hk2, zpow_add, zpow_mul, huH_sqz, one_zpow, one_mul, zpow_one] at hk
            calc g * uH = (uH * g) * ((uH * g)⁻¹ * g) * uH := by group
              _ = (uH * g) * uH * uH := by rw [← hk]
              _ = uH * g * (uH * uH) := by group
              _ = uH * g := by rw [← sq, huH_sq, mul_one]
        · intro hcomm
          have h1 : (uH * g)⁻¹ * g = uH⁻¹ := by
            calc (uH * g)⁻¹ * g = (g * uH)⁻¹ * g := by rw [hcomm]
              _ = uH⁻¹ * g⁻¹ * g := by rw [mul_inv_rev]
              _ = uH⁻¹ := by group
          rw [h1]
          exact Subgroup.inv_mem _ (mem_zpowers uH)
      let K_u := centralizer ({uH} : Set H)
      let Z_u : Subgroup K_u := (zpowers uH).subgroupOf K_u
      have hZ_u_card : Nat.card Z_u = 2 := by
        rw [← hcard_zpuH]
        have huH_Ku : zpowers uH ≤ K_u := zpowers_le.mpr (self_le_cent uH (mem_zpowers uH))
        exact Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩) ⟨
          by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab; have h_eq : a = b := Subtype.mk.inj hab; subst h_eq; rfl,
          fun y => ⟨⟨⟨y.1, huH_Ku y.2⟩, y.2⟩, rfl⟩⟩)
      let e_fix : K_u ⧸ Z_u ≃ (Finset.univ.filter (fun x : X => σu x = x)) :=
        Equiv.ofBijective (Quotient.lift (fun g : K_u => ⟨QuotientGroup.mk (g : H), by
          simp [(hmem_fix (g : H)).mpr g.2]⟩) (fun g₁ g₂ hrel => by
          ext
          change (QuotientGroup.mk (g₁ : H) : X) = QuotientGroup.mk (g₂ : H)
          rw [QuotientGroup.eq]
          exact Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)))
          ⟨fun a b hab => by
            obtain ⟨g₁, rfl⟩ := Quotient.exists_rep a
            obtain ⟨g₂, rfl⟩ := Quotient.exists_rep b
            apply Quotient.sound
            have h1 : (QuotientGroup.mk (g₁ : H) : X) = QuotientGroup.mk (g₂ : H) :=
              congrArg Subtype.val hab
            rw [QuotientGroup.eq] at h1
            exact QuotientGroup.leftRel_apply.mpr h1,
           fun ⟨x, hx⟩ => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
            have hg : g ∈ K_u := (hmem_fix g).mp (by simpa using hx)
            exact ⟨Quotient.mk _ ⟨g, hg⟩, rfl⟩⟩
      have hmul := Z_u.card_mul_index
      change Nat.card Z_u * Nat.card (K_u ⧸ Z_u) = Nat.card K_u at hmul
      rw [hZ_u_card, hcard_CuH, Nat.card_congr e_fix, Nat.card_eq_fintype_card, Fintype.card_coe] at hmul
      omega
    have hsup_card : #σu.support = 2 * (3 ^ e - 1) := by
      have hcomp : σu.support = Finset.univ \ Finset.univ.filter (fun x : X => σu x = x) := by
        ext x; simp [Equiv.Perm.mem_support]
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcardX, hfix_card]
      have h3e : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
      omega
    have hsign := (sign_of_involution σu hσu2).2
    change Equiv.Perm.sign σu = 1
    rw [hsign, hsup_card, show 2 * (3 ^ e - 1) / 2 = 3 ^ e - 1 by omega]
    have hodd3e : Odd (3 ^ e) := (by decide : Odd 3).pow
    have heven : Even (3 ^ e - 1) := by
      obtain ⟨k, hk⟩ := hodd3e
      exact ⟨k, by omega⟩
    exact heven.neg_one_pow
  obtain ⟨hH1_norm, hcard_H1⟩ := normal_index_two_ker_sign φ ⟨rH, hφ_r⟩
  let H₁ := φ.ker
  have hu_H1 : uH ∈ H₁ := hφ_u
  have hcard_H1_eq : Nat.card H₁ = 2 * 3 ^ e := by
    change Nat.card H₁ * 2 = Nat.card H at hcard_H1
    rw [hcardH] at hcard_H1
    omega
  have hodd3e : Odd (3 ^ e) := (by decide : Odd 3).pow
  obtain ⟨KH, hKH_norm, hcard_KH⟩ :=
    normal_odd_of_normal_index_two hodd3e hcard_H1_eq hu_H1 huH_sq huH_ne_1
  let M : Subgroup L := KH.comap q
  have hM_norm : M.Normal := hKH_norm.comap q
  have hZ_le_M : Z ≤ M := by
    intro x hx
    change q x ∈ KH
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hqx]
    exact Subgroup.one_mem _
  have hcard_M : Nat.card M = 2 * 3 ^ e := by
    let φ_M : M →* KH := {
      toFun := fun g => ⟨q g.1, g.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
    }
    have hφ_surj : Function.Surjective φ_M := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z y
      refine ⟨⟨x, ?_⟩, ?_⟩
      · change q x ∈ KH; rwa [hx]
      · ext; exact hx
    have hker : φ_M.ker = Z.subgroupOf M := by
      ext g
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      rw [Subtype.ext_iff, Subgroup.coe_one]
      exact QuotientGroup.eq_one_iff (g : L)
    have heq := QuotientGroup.quotientKerEquivOfSurjective φ_M hφ_surj
    have hidx_eq : (Z.subgroupOf M).index = φ_M.ker.index := by rw [hker]
    have hcard_quot : Nat.card (M ⧸ Z.subgroupOf M) = Nat.card KH := by
      change (Z.subgroupOf M).index = Nat.card KH
      rw [hidx_eq]
      exact Nat.card_congr heq.toEquiv
    have hcard_ker : Nat.card (Z.subgroupOf M) = 2 := by
      rw [← hcardZ]
      exact Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩) ⟨
        by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab; have h_eq : a = b := Subtype.mk.inj hab; subst h_eq; rfl,
        fun y => ⟨⟨⟨y.1, hZ_le_M y.2⟩, y.2⟩, rfl⟩⟩)
    have hmul := (Z.subgroupOf M).card_mul_index
    change Nat.card (Z.subgroupOf M) * Nat.card (M ⧸ Z.subgroupOf M) = Nat.card M at hmul
    rw [hcard_ker, hcard_quot, hcard_KH] at hmul
    exact hmul.symm
  have hzM : zL ∈ M := hZ_le_M (mem_zpowers zL)
  have hzL_sq : zL ^ 2 = 1 := by rw [← ho_zL, pow_orderOf_eq_one]
  have hzL_ne_1 : zL ≠ 1 := fun he => hz_ne_1 (congrArg Subtype.val he)
  exact normal_odd_of_normal_index_two hodd3e hcard_M hzM hzL_sq hzL_ne_1

theorem card_cent_z_eq_eight
    {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G)
    (hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))))
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z u r w : G) (hzP : z ∈ (P : Subgroup G)) (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (hcr : Nat.card (centralizer ({r} : Set G)) = 4)
    (hcu : Nat.card (centralizer ({u} : Set G)) = 12)
    (hw3 : orderOf w = 3) (hwu : w ∈ centralizer ({u} : Set G))
    (hcuw : centralizer ({u} : Set G) ⊓ centralizer ({w} : Set G) = zpowers (u * w))
    (N : Subgroup G) [N.Normal] (hNidx : N.index = 2) (huN : u ∉ N) (hzN : z ∈ N) :
    Nat.card (centralizer ({z} : Set G)) = 8 := by
  let L : Subgroup G := centralizer ({z} : Set G)
  have hzCP : z ∈ centralizer ((P : Subgroup G) : Set G) := hCP ▸ mem_zpowers z
  have hPL : (P : Subgroup G) ≤ L := by
    intro p hp
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hzCP p hp)
  have hzL : z ∈ L := hPL hzP
  have huL : u ∈ L := hPL huP
  have hrL : r ∈ L := hPL hrP
  have hz_ne_1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
  have hu_ne_1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
  have huz_comm : u * z = z * u := mem_centralizer_singleton_iff.mp huL
  have hrz_comm : r * z = z * r := mem_centralizer_singleton_iff.mp hrL
  have h5_not_dvd_L : ¬ (5 ∣ Nat.card L) := by
    intro h5
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨g, hg5⟩ := exists_prime_orderOf_dvd_card' (G := L) 5 h5
    have hg5' : orderOf (g : G) = 5 := by simpa [Subgroup.orderOf_coe] using hg5
    have hzg : z ∈ centralizer ({(g : G)} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp g.2).symm
    have h2dvd : 2 ∣ Nat.card (centralizer ({(g : G)} : Set G)) := by
      rw [← hz2, ← Nat.card_zpowers z]
      exact Subgroup.card_dvd_of_le (zpowers_le.mpr hzg)
    exact hodd5 (g : G) hg5' h2dvd
  have h8_dvd_L : 8 ∣ Nat.card L := by
    rw [← hP]
    exact Subgroup.card_dvd_of_le hPL
  obtain ⟨m, hm⟩ := h8_dvd_L
  have hm_dvd : m ∣ 3 ^ b * 5 ^ c := by
    have hLdvd := L.card_subgroup_dvd_card
    rw [hm, hn, mul_assoc] at hLdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hLdvd
  have hm_cop5 : Nat.Coprime m (5 ^ c) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    intro h5m
    exact h5_not_dvd_L (hm ▸ dvd_mul_of_dvd_right h5m 8)
  have hm_dvd3 : m ∣ 3 ^ b := hm_cop5.dvd_of_dvd_mul_right hm_dvd
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hm_dvd3
  have hcardL : Nat.card L = 8 * 3 ^ e := by rw [hm, he]
  by_cases he0 : e = 0
  · rw [he0, pow_zero, mul_one] at hcardL
    exact hcardL
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
  obtain ⟨hu_ne_z, hcard_Cuz⟩ :=
    card_cent_z_inf_cent_u z u r w hz2 hu2 hr2 hur hcu hw3 hwu hcuw huz_comm hrz_comm
  obtain ⟨KL, hKL_norm, hcard_KL⟩ :=
    exists_normal_odd_subgroup_of_cent_z z u r hz2 hu2 hr4 hr2 hur hzL huL hrL hu_ne_z hcardL hcard_Cuz
  let zL : L := ⟨z, hzL⟩
  let uL : L := ⟨u, huL⟩
  let rL : L := ⟨r, hrL⟩
  have hzL_center : zL ∈ Subgroup.center L := by
    rw [Subgroup.mem_center_iff]
    intro g; ext; exact mem_centralizer_singleton_iff.mp g.2
  have ho_zL : orderOf zL = 2 := (Subgroup.orderOf_coe zL).symm.trans hz2
  have hrL_sq : rL ^ 2 = zL := by ext; exact hr2
  have huL_sq : uL ^ 2 = 1 := by ext; rw [Subgroup.coe_pow, Subgroup.coe_one, ← hu2, pow_orderOf_eq_one]
  let conj_r : KL →* KL := {
    toFun := fun t => ⟨rL * t.1 * rL⁻¹, hKL_norm.conj_mem _ t.2 rL⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := fun a b => by
      apply Subtype.ext
      change rL * (a.1 * b.1) * rL⁻¹ = (rL * a.1 * rL⁻¹) * (rL * b.1 * rL⁻¹)
      group
  }
  have hcr2 : ∀ t : KL, conj_r (conj_r t) = t := by
    intro t
    apply Subtype.ext
    change rL * (rL * t.1 * rL⁻¹) * rL⁻¹ = t.1
    have h1 : rL * (rL * t.1 * rL⁻¹) * rL⁻¹ = zL * t.1 * zL⁻¹ := by
      rw [← hrL_sq, sq, mul_inv_rev]; group
    rw [h1]
    have hcomm := Subgroup.mem_center_iff.mp hzL_center t.1
    rw [← hcomm]; group
  have hcr_fix : ∀ t : KL, conj_r t = t → t = 1 := by
    intro t ht
    have ht_comm : (t.1 : G) ∈ centralizer ({r} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      have he : rL * t.1 * rL⁻¹ = t.1 := congrArg Subtype.val ht
      have he' : r * (t.1 : G) * r⁻¹ = (t.1 : G) := congrArg Subtype.val he
      calc (t.1 : G) * r = (r * (t.1 : G) * r⁻¹) * r := by rw [he']
        _ = r * (t.1 : G) := by group
    have ho4 : orderOf t ∣ 4 := by
      rw [← hcr, Nat.card_eq_fintype_card]
      have ho_eq : orderOf t = orderOf (⟨(t.1 : G), ht_comm⟩ : centralizer ({r} : Set G)) := by
        simp
      rw [ho_eq]
      exact orderOf_dvd_card
    have ho3 : orderOf t ∣ 3 ^ e := by
      rw [← hcard_KL, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hcop : Nat.Coprime 4 (3 ^ e) := (by decide : Nat.Coprime 4 3).pow_right e
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd ho4 ho3))
  obtain ⟨hr_inv, hKL_comm⟩ := conj_inv_of_fixed_point_free_involution conj_r hcr2 hcr_fix
  let conj_u : KL →* KL := {
    toFun := fun t => ⟨uL * t.1 * uL⁻¹, hKL_norm.conj_mem _ t.2 uL⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := fun a b => by
      apply Subtype.ext
      change uL * (a.1 * b.1) * uL⁻¹ = (uL * a.1 * uL⁻¹) * (uL * b.1 * uL⁻¹)
      group
  }
  have hcu2 : ∀ t : KL, conj_u (conj_u t) = t := by
    intro t
    apply Subtype.ext
    change uL * (uL * t.1 * uL⁻¹) * uL⁻¹ = t.1
    have h1 : uL * (uL * t.1 * uL⁻¹) * uL⁻¹ = (uL ^ 2) * t.1 * (uL ^ 2)⁻¹ := by
      rw [sq, mul_inv_rev]; group
    rw [h1, huL_sq]; group
  have hcu_fix : ∀ t : KL, conj_u t = t → t = 1 := by
    intro t ht
    have ht_comm : (t.1 : G) ∈ L ⊓ centralizer ({u} : Set G) := by
      refine ⟨t.1.2, ?_⟩
      change (t.1 : G) ∈ centralizer ({u} : Set G)
      rw [mem_centralizer_singleton_iff]
      have he : uL * t.1 * uL⁻¹ = t.1 := congrArg Subtype.val ht
      have he' : u * (t.1 : G) * u⁻¹ = (t.1 : G) := congrArg Subtype.val he
      calc (t.1 : G) * u = (u * (t.1 : G) * u⁻¹) * u := by rw [he']
        _ = u * (t.1 : G) := by group
    have ho4 : orderOf t ∣ 4 := by
      rw [← hcard_Cuz, Nat.card_eq_fintype_card]
      have ho_eq : orderOf t = orderOf (⟨(t.1 : G), ht_comm⟩ : ↥(L ⊓ centralizer ({u} : Set G))) := by
        simp
      rw [ho_eq]
      exact orderOf_dvd_card
    have ho3 : orderOf t ∣ 3 ^ e := by
      rw [← hcard_KL, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hcop : Nat.Coprime 4 (3 ^ e) := (by decide : Nat.Coprime 4 3).pow_right e
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd ho4 ho3))
  obtain ⟨hu_inv, _⟩ := conj_inv_of_fixed_point_free_involution conj_u hcu2 hcu_fix
  let vL : L := uL * rL
  have hv_cent_KL : ∀ t : KL, vL * t.1 = t.1 * vL := by
    intro t
    have h1 : rL * t.1 * rL⁻¹ = t.1⁻¹ := congrArg Subtype.val (hr_inv t)
    have h2 : uL * t.1⁻¹ * uL⁻¹ = (t.1⁻¹)⁻¹ := congrArg Subtype.val (hu_inv t⁻¹)
    have h3 : vL * t.1 * vL⁻¹ = t.1 := by
      calc vL * t.1 * vL⁻¹ = uL * (rL * t.1 * rL⁻¹) * uL⁻¹ := by simp [vL]; group
        _ = uL * t.1⁻¹ * uL⁻¹ := by rw [h1]
        _ = (t.1⁻¹)⁻¹ := h2
        _ = t.1 := inv_inv _
    calc vL * t.1 = (vL * t.1 * vL⁻¹) * vL := by group
      _ = t.1 * vL := by rw [h3]
  have hvL_vv : vL * vL = 1 := by
    ext
    have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hu2, pow_orderOf_eq_one])
    have hur1 : u * r * u = r⁻¹ := by simpa [huinv] using hur
    change (u * r) * (u * r) = 1
    calc (u * r) * (u * r) = (u * r * u) * r := by group
      _ = r⁻¹ * r := by rw [hur1]
      _ = 1 := inv_mul_cancel r
  have hzL_zz : zL * zL = 1 := by
    rw [← sq, ← ho_zL, pow_orderOf_eq_one]
  have hvz_comm : vL * zL = zL * vL := Subgroup.mem_center_iff.mp hzL_center vL
  have hv_ne_1 : vL ≠ 1 := by
    intro he
    have he' : u * r = 1 := congrArg Subtype.val he
    have : r = u⁻¹ := eq_inv_of_mul_eq_one_right he'
    have ho : orderOf r = orderOf u := by rw [this, orderOf_inv]
    rw [hr4, hu2] at ho
    omega
  have hzL_ne_1 : zL ≠ 1 := fun he => hz_ne_1 (congrArg Subtype.val he)
  have hv_ne_z : vL ≠ zL := by
    intro he
    have he' : u * r = z := congrArg Subtype.val he
    rw [← hr2, sq] at he'
    have : u = r := mul_right_cancel he'
    have ho : orderOf u = orderOf r := by rw [this]
    rw [hu2, hr4] at ho
    omega
  obtain ⟨V, hcard_V, hvV, hzV, hV_comm, hV_el⟩ :=
    klein4_subgroup vL zL hvL_vv hzL_zz hvz_comm hv_ne_1 hzL_ne_1 hv_ne_z
  have h_KL_V_comm : ∀ x ∈ KL, ∀ y ∈ V, x * y = y * x := by
    intro x hx y hy
    have hxz : x * zL = zL * x := Subgroup.mem_center_iff.mp hzL_center x
    have hxv : x * vL = vL * x := (hv_cent_KL ⟨x, hx⟩).symm
    rcases hV_el y hy with rfl | rfl | rfl | rfl
    · simp
    · exact hxv
    · exact hxz
    · calc x * (vL * zL) = (x * vL) * zL := by group
        _ = (vL * x) * zL := by rw [hxv]
        _ = vL * (x * zL) := by group
        _ = vL * (zL * x) := by rw [hxz]
        _ = (vL * zL) * x := by group
  let A : Subgroup L := {
    carrier := {x : L | ∃ k ∈ KL, ∃ y ∈ V, x = k * y}
    one_mem' := ⟨1, KL.one_mem, 1, V.one_mem, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨k₁, hk₁, y₁, hy₁, rfl⟩ ⟨k₂, hk₂, y₂, hy₂, rfl⟩
      refine ⟨k₁ * k₂, KL.mul_mem hk₁ hk₂, y₁ * y₂, V.mul_mem hy₁ hy₂, ?_⟩
      calc (k₁ * y₁) * (k₂ * y₂) = k₁ * (y₁ * k₂) * y₂ := by group
        _ = k₁ * (k₂ * y₁) * y₂ := by rw [h_KL_V_comm k₂ hk₂ y₁ hy₁]
        _ = (k₁ * k₂) * (y₁ * y₂) := by group
    inv_mem' := by
      rintro _ ⟨k, hk, y, hy, rfl⟩
      refine ⟨k⁻¹, KL.inv_mem hk, y⁻¹, V.inv_mem hy, ?_⟩
      rw [mul_inv_rev, h_KL_V_comm k⁻¹ (KL.inv_mem hk) y⁻¹ (V.inv_mem hy)]
  }
  have hKL_inf_V : KL ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxK, hxV⟩
    have ho3 : orderOf x ∣ 3 ^ e := by
      rw [← hcard_KL, Nat.card_eq_fintype_card]
      have : orderOf x = orderOf (⟨x, hxK⟩ : KL) := by simp
      rw [this]
      exact orderOf_dvd_card
    have ho4 : orderOf x ∣ 4 := by
      rw [← hcard_V, Nat.card_eq_fintype_card]
      have : orderOf x = orderOf (⟨x, hxV⟩ : V) := by simp
      rw [this]
      exact orderOf_dvd_card
    have hcop : Nat.Coprime 4 (3 ^ e) := (by decide : Nat.Coprime 4 3).pow_right e
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd ho4 ho3))
  have hcard_A : Nat.card A = 4 * 3 ^ e := by
    let e_A : KL × V ≃ A := Equiv.ofBijective (fun p => ⟨p.1.1 * p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩) ⟨
      fun ⟨⟨k₁, hk₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨y₂, hy₂⟩⟩ he => by
        have he' : k₁ * y₁ = k₂ * y₂ := congrArg Subtype.val he
        have hkv : k₂⁻¹ * k₁ = y₂ * y₁⁻¹ := by
          calc k₂⁻¹ * k₁ = k₂⁻¹ * (k₁ * y₁) * y₁⁻¹ := by group
            _ = k₂⁻¹ * (k₂ * y₂) * y₁⁻¹ := by rw [he']
            _ = y₂ * y₁⁻¹ := by group
        have hmem : k₂⁻¹ * k₁ ∈ KL ⊓ V := ⟨KL.mul_mem (KL.inv_mem hk₂) hk₁, hkv ▸ V.mul_mem hy₂ (V.inv_mem hy₁)⟩
        rw [hKL_inf_V, mem_bot] at hmem
        have hk : k₁ = k₂ := (eq_of_inv_mul_eq_one hmem).symm
        have hy_eq : y₂ * y₁⁻¹ = 1 := hkv.symm.trans hmem
        have hy : y₁ = y₂ := (eq_of_mul_inv_eq_one hy_eq).symm
        subst hk; subst hy; rfl,
      fun z_el => by
        rcases z_el with ⟨x, k, hk, y, hy, hx⟩
        exact ⟨⟨⟨k, hk⟩, ⟨y, hy⟩⟩, Subtype.ext hx.symm⟩⟩
    rw [Nat.card_congr e_A.symm, Nat.card_prod, hcard_KL, hcard_V, mul_comm]
  have hA_comm : ∀ x y : L, x ∈ A → y ∈ A → x * y = y * x := by
    rintro _ _ ⟨k₁, hk₁, y₁, hy₁, rfl⟩ ⟨k₂, hk₂, y₂, hy₂, rfl⟩
    have hkk : k₁ * k₂ = k₂ * k₁ := congrArg Subtype.val (hKL_comm ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)
    have hyy : y₁ * y₂ = y₂ * y₁ := hV_comm y₁ y₂ hy₁ hy₂
    calc (k₁ * y₁) * (k₂ * y₂) = k₁ * (y₁ * k₂) * y₂ := by group
      _ = k₁ * (k₂ * y₁) * y₂ := by rw [h_KL_V_comm k₂ hk₂ y₁ hy₁]
      _ = (k₁ * k₂) * (y₁ * y₂) := by group
      _ = (k₂ * k₁) * (y₂ * y₁) := by rw [hkk, hyy]
      _ = k₂ * (k₁ * y₂) * y₁ := by group
      _ = k₂ * (y₂ * k₁) * y₁ := by rw [h_KL_V_comm k₁ hk₁ y₂ hy₂]
      _ = (k₂ * y₂) * (k₁ * y₁) := by group
  have huL_not_A : uL ∉ A := by
    intro huA
    have : ∃ t : KL, t ≠ 1 := by
      have h1lt : 1 < Fintype.card KL := by
        rw [← Nat.card_eq_fintype_card, hcard_KL]
        have : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he1
        omega
      exact Fintype.exists_ne_of_one_lt_card h1lt 1
    obtain ⟨t, ht⟩ := this
    have htA : t.1 ∈ A := ⟨t.1, t.2, 1, V.one_mem, by simp⟩
    have hcomm := hA_comm uL t.1 huA htA
    have hconj : conj_u t = t := by
      apply Subtype.ext
      change uL * t.1 * uL⁻¹ = t.1
      rw [hcomm]; group
    exact ht (hcu_fix t hconj)
  have hcard_cent_tz : ∀ t : KL, t ≠ 1 → Nat.card (centralizer ({(t.1 : G) * z} : Set G)) = 4 * 3 ^ e := by
    intro t ht
    have htz_eq : centralizer ({(t.1 : G) * z} : Set G) = (A.map L.subtype) := by
      have hle_L : centralizer ({(t.1 : G) * z} : Set G) ≤ L := by
        intro g hg
        rw [mem_centralizer_singleton_iff] at hg ⊢
        have hcomm_tz : Commute (t.1 : G) z := mem_centralizer_singleton_iff.mp t.1.2
        have hpow_z : ((t.1 : G) * z) ^ (3 ^ e) = z := by
          rw [hcomm_tz.mul_pow]
          have ht3e : (t.1 : G) ^ (3 ^ e) = 1 := by
            have h3e : t ^ (3 ^ e) = 1 := by
              rw [← hcard_KL, Nat.card_eq_fintype_card, pow_card_eq_one]
            exact congrArg Subtype.val (congrArg Subtype.val h3e)
          have hodd3e : Odd (3 ^ e) := (by decide : Odd 3).pow
          have hz_pow : z ^ (3 ^ e) = z := by
            obtain ⟨k, hk⟩ := hodd3e
            rw [hk, pow_add, pow_mul, ← hz2, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
          rw [ht3e, one_mul, hz_pow]
        have hg_comm : Commute g ((t.1 : G) * z) := hg
        rw [← hpow_z]
        exact (hg_comm.pow_right (3 ^ e)).eq
      have hsub_A : (A.map L.subtype) ≤ centralizer ({(t.1 : G) * z} : Set G) := by
        rintro _ ⟨x, hxA, rfl⟩
        rw [mem_centralizer_singleton_iff]
        have htA : t.1 ∈ A := ⟨t.1, t.2, 1, V.one_mem, by simp⟩
        have hxt : x * t.1 = t.1 * x := hA_comm x t.1 hxA htA
        have hxz : x * zL = zL * x := Subgroup.mem_center_iff.mp hzL_center x
        have hxtG : (x : G) * (t.1 : G) = (t.1 : G) * (x : G) := congrArg Subtype.val hxt
        have hxzG : (x : G) * z = z * (x : G) := congrArg Subtype.val hxz
        calc (x : G) * ((t.1 : G) * z) = ((x : G) * (t.1 : G)) * z := by group
          _ = ((t.1 : G) * (x : G)) * z := by rw [hxtG]
          _ = (t.1 : G) * ((x : G) * z) := by group
          _ = (t.1 : G) * (z * (x : G)) := by rw [hxzG]
          _ = ((t.1 : G) * z) * (x : G) := by group
      have hcard_mapA : Nat.card (A.map L.subtype) = 4 * 3 ^ e := by
        rw [← hcard_A]
        exact (Nat.card_congr (Subgroup.equivMapOfInjective A L.subtype L.subtype_injective).toEquiv).symm
      have hu_not_mem : u ∉ centralizer ({(t.1 : G) * z} : Set G) := by
        intro hu_mem
        rw [mem_centralizer_singleton_iff] at hu_mem
        have hcomm_ut : u * (t.1 : G) = (t.1 : G) * u := by
          calc u * (t.1 : G) = (u * ((t.1 : G) * z)) * z⁻¹ := by group
            _ = (((t.1 : G) * z) * u) * z⁻¹ := by rw [hu_mem]
            _ = (t.1 : G) * (z * u) * z⁻¹ := by group
            _ = (t.1 : G) * (u * z) * z⁻¹ := by rw [← huz_comm]
            _ = (t.1 : G) * u := by group
        have hconj : conj_u t = t := by
          apply Subtype.ext
          apply Subtype.ext
          change u * (t.1 : G) * u⁻¹ = (t.1 : G)
          rw [hcomm_ut]; group
        exact ht (hcu_fix t hconj)
      have hlt_L : Nat.card (centralizer ({(t.1 : G) * z} : Set G)) < Nat.card L :=
        card_lt_of_ssubset hle_L huL hu_not_mem
      have hdvd1 : 4 * 3 ^ e ∣ Nat.card (centralizer ({(t.1 : G) * z} : Set G)) := by
        rw [← hcard_mapA]
        exact Subgroup.card_dvd_of_le hsub_A
      have hdvd2 : Nat.card (centralizer ({(t.1 : G) * z} : Set G)) ∣ 8 * 3 ^ e := by
        rw [← hcardL]
        exact Subgroup.card_dvd_of_le hle_L
      rw [hcardL] at hlt_L
      have hcard_eq : Nat.card (centralizer ({(t.1 : G) * z} : Set G)) = 4 * 3 ^ e := by
        rcases hdvd1 with ⟨k, hk⟩
        rw [hk] at hdvd2 hlt_L
        have hk2 : k ∣ 2 := by
          have hpos : 0 < 4 * 3 ^ e := by positivity
          have hd : 4 * 3 ^ e * k ∣ 4 * 3 ^ e * 2 := by
            calc 4 * 3 ^ e * k ∣ 8 * 3 ^ e := hdvd2
              _ = 4 * 3 ^ e * 2 := by ring
          exact Nat.dvd_of_mul_dvd_mul_left hpos hd
        have hklt : k < 2 := by
          have : 4 * 3 ^ e * k < 4 * 3 ^ e * 2 := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          exact absurd hk Nat.card_pos.ne'
        have hk1 : k = 1 := by omega
        rw [hk, hk1, mul_one]
      have hsub_eq : (A.map L.subtype) = centralizer ({(t.1 : G) * z} : Set G) :=
        Subgroup.eq_of_le_of_card_ge hsub_A (by rw [hcard_mapA, hcard_eq])
      exact hsub_eq.symm
    rw [htz_eq, ← hcard_A]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective A L.subtype L.subtype_injective).toEquiv).symm
  by_cases he1_eq : e = 1
  · have hcard_KL3 : Nat.card KL = 3 := by rw [hcard_KL, he1_eq, pow_one]
    have h1lt : 1 < Fintype.card KL := by rw [← Nat.card_eq_fintype_card, hcard_KL3]; omega
    obtain ⟨t, ht⟩ := Fintype.exists_ne_of_one_lt_card h1lt 1
    have hctz : Nat.card (centralizer ({(t.1 : G) * z} : Set G)) = 12 := by
      rw [hcard_cent_tz t ht, he1_eq, pow_one]
    have hconj : IsConj ((t.1 : G) * z) u := isConj_of_card_cent_eq h (hctz.trans hcu.symm)
    have htN : (t.1 : G) ∈ N := by
      have hodd_t : Odd (orderOf (t.1 : G)) := by
        have ho3 : orderOf t ∣ 3 := by rw [← hcard_KL3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        have ho_eq : orderOf (t.1 : G) = orderOf t := by simp
        rw [ho_eq]
        exact (by decide : Odd 3).of_dvd_nat ho3
      exact odd_order_mem_normal_index_two (by rw [← hNidx]; exact N.card_mul_index) hodd_t
    have htzN : (t.1 : G) * z ∈ N := N.mul_mem htN hzN
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    have hu_in_N : u ∈ N := hg ▸ ‹N.Normal›.conj_mem _ htzN g
    exact absurd hu_in_N huN
  · have he2 : 2 ≤ e := by omega
    have h9le : 9 ≤ Nat.card KL := by
      rw [hcard_KL]
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he2
    obtain ⟨t₁, ht₁⟩ := Fintype.exists_ne_of_one_lt_card (by rw [← Nat.card_eq_fintype_card]; omega) (1 : KL)
    have h_two_choices : ∀ t : KL, t ≠ 1 → t = t₁ ∨ t = t₁⁻¹ := by
      intro t ht
      have hceq : Nat.card (centralizer ({(t₁.1 : G) * z} : Set G)) =
          Nat.card (centralizer ({(t.1 : G) * z} : Set G)) := by
        rw [hcard_cent_tz t₁ ht₁, hcard_cent_tz t ht]
      obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_card_cent_eq h hceq)
      have hpow_z : ∀ s : KL, ((s.1 : G) * z) ^ (3 ^ e) = z := by
        intro s
        have hcs : Commute (s.1 : G) z := mem_centralizer_singleton_iff.mp s.1.2
        rw [hcs.mul_pow]
        have hs3e : (s.1 : G) ^ (3 ^ e) = 1 := by
          have h3e : s ^ (3 ^ e) = 1 := by
            rw [← hcard_KL, Nat.card_eq_fintype_card, pow_card_eq_one]
          exact congrArg Subtype.val (congrArg Subtype.val h3e)
        have hodd3e : Odd (3 ^ e) := (by decide : Odd 3).pow
        have hz_pow : z ^ (3 ^ e) = z := by
          obtain ⟨k, hk⟩ := hodd3e
          rw [hk, pow_add, pow_mul, ← hz2, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
        rw [hs3e, one_mul, hz_pow]
      have hg_z : g * z * g⁻¹ = z := by
        calc g * z * g⁻¹ = g * (((t₁.1 : G) * z) ^ (3 ^ e)) * g⁻¹ := by rw [hpow_z t₁]
          _ = (g * ((t₁.1 : G) * z) * g⁻¹) ^ (3 ^ e) := by rw [conj_pow]
          _ = ((t.1 : G) * z) ^ (3 ^ e) := by rw [hg]
          _ = z := hpow_z t
      have hgL : g ∈ L := by
        rw [mem_centralizer_singleton_iff]
        calc g * z = (g * z * g⁻¹) * g := by group
          _ = z * g := by rw [hg_z]
      have hg_t : ⟨g, hgL⟩ * t₁.1 * ⟨g, hgL⟩⁻¹ = t.1 := by
        ext
        have : g * (t₁.1 : G) * g⁻¹ * z = (t.1 : G) * z := by
          calc g * (t₁.1 : G) * g⁻¹ * z = g * (t₁.1 : G) * g⁻¹ * (g * z * g⁻¹) := by rw [hg_z]
            _ = g * ((t₁.1 : G) * z) * g⁻¹ := by group
            _ = (t.1 : G) * z := hg
        exact mul_right_cancel this
      have hgL_cases : ⟨g, hgL⟩ ∈ A ∨ uL⁻¹ * ⟨g, hgL⟩ ∈ A := by
        by_cases hga : ⟨g, hgL⟩ ∈ A
        · exact Or.inl hga
        · right
          have hidxA : A.index = 2 := by
            have hmul := A.card_mul_index
            rw [hcard_A, hcardL] at hmul
            have h2mul : 4 * 3 ^ e * A.index = 4 * 3 ^ e * 2 := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4 * 3 ^ e) h2mul
          have hcardQ : Nat.card (L ⧸ A) = 2 := hidxA
          let qA : L → L ⧸ A := QuotientGroup.mk
          have hu_ne_1 : qA uL ≠ qA 1 := by
            intro he
            have : 1⁻¹ * uL ∈ A := QuotientGroup.eq.mp he.symm
            exact huL_not_A (by simpa using this)
          have hg_ne_1 : qA ⟨g, hgL⟩ ≠ qA 1 := by
            intro he
            have : 1⁻¹ * ⟨g, hgL⟩ ∈ A := QuotientGroup.eq.mp he.symm
            exact hga (by simpa using this)
          have hu_eq_g : qA uL = qA ⟨g, hgL⟩ := by
            have huniq := (Nat.card_eq_two_iff' (qA 1)).mp hcardQ
            exact huniq.unique hu_ne_1 hg_ne_1
          exact QuotientGroup.eq.mp hu_eq_g
      have ht₁A : t₁.1 ∈ A := ⟨t₁.1, t₁.2, 1, V.one_mem, by simp⟩
      rcases hgL_cases with hga | huga
      · left
        apply Subtype.ext
        have hcomm := hA_comm ⟨g, hgL⟩ t₁.1 hga ht₁A
        have : ⟨g, hgL⟩ * t₁.1 * ⟨g, hgL⟩⁻¹ = t₁.1 := by
          rw [hcomm]; group
        rw [← hg_t, this]
      · right
        have ha : uL⁻¹ * ⟨g, hgL⟩ ∈ A := huga
        have hcomm := hA_comm (uL⁻¹ * ⟨g, hgL⟩) t₁.1 ha ht₁A
        have h_ug : ⟨g, hgL⟩ * t₁.1 * ⟨g, hgL⟩⁻¹ = uL * t₁.1 * uL⁻¹ := by
          calc ⟨g, hgL⟩ * t₁.1 * ⟨g, hgL⟩⁻¹
              = uL * ((uL⁻¹ * ⟨g, hgL⟩) * t₁.1) * (uL⁻¹ * ⟨g, hgL⟩)⁻¹ * uL⁻¹ := by group
            _ = uL * (t₁.1 * (uL⁻¹ * ⟨g, hgL⟩)) * (uL⁻¹ * ⟨g, hgL⟩)⁻¹ * uL⁻¹ := by rw [hcomm]
            _ = uL * t₁.1 * uL⁻¹ := by group
        have h_ut : uL * t₁.1 * uL⁻¹ = t₁.1⁻¹ := congrArg Subtype.val (hu_inv t₁)
        apply Subtype.ext
        exact hg_t.symm.trans (h_ug.trans h_ut)
    have hsub : (Finset.univ : Finset KL) ⊆ {1, t₁, t₁⁻¹} := by
      intro t _
      by_cases ht : t = 1
      · simp [ht]
      · rcases h_two_choices t ht with rfl | rfl <;> simp
    have hcard_le : Fintype.card KL ≤ 3 := by
      calc Fintype.card KL = (Finset.univ : Finset KL).card := Finset.card_univ.symm
        _ ≤ ({1, t₁, t₁⁻¹} : Finset KL).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          apply le_trans (Finset.card_insert_le _ _)
          apply Nat.succ_le_succ
          apply le_trans (Finset.card_insert_le _ _)
          simp
    rw [← Nat.card_eq_fintype_card] at hcard_le
    omega

private lemma involutions_in_N
    {G : Type} [Group G] [Fintype G] {b c : ℕ}
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (P : Sylow 2 G)
    (z u r : G) (hzP : z ∈ (P : Subgroup G)) (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (N : Subgroup G) [N.Normal] (hNidx : N.index = 2) (huN : u ∉ N)
    (hvN : u * r ∈ N) (hzN : z ∈ N)
    (hvzN : IsConj (⟨u * r, hvN⟩ : N) (⟨z, hzN⟩ : N))
    (hcz : Nat.card (centralizer ({z} : Set G)) = 8) :
    let I : Finset N := Finset.univ.filter (fun a : N => orderOf a = 2)
    Nat.card N = 4 * 3 ^ b * 5 ^ c ∧
    I.card = 3 ^ b * 5 ^ c ∧
    (∀ a ∈ I, IsConj a (⟨z, hzN⟩ : N)) ∧
    (∀ a ∈ I, Nat.card (centralizer ({a} : Set N)) = 4) ∧
    (∀ a ∈ I, ∀ x ∈ centralizer ({a} : Set N), x = 1 ∨ x ∈ I) ∧
    (∀ g : N, g ≠ 1 → g ∉ I → Odd (orderOf g)) := by
  intro I
  let _ := hzP
  have hcardN : Nat.card N = 4 * 3 ^ b * 5 ^ c := by
    have hmul := N.card_mul_index
    rw [hNidx, hn] at hmul
    have h2 : Nat.card N * 2 = (4 * 3 ^ b * 5 ^ c) * 2 := by
      rw [hmul]; ring
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h2
  let vN : N := ⟨u * r, hvN⟩
  let zN : N := ⟨z, hzN⟩
  have hzCP : z ∈ centralizer ((P : Subgroup G) : Set G) := hCP ▸ mem_zpowers z
  have hz_ne_1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
  have hzN_ne_1 : zN ≠ 1 := fun he => hz_ne_1 (congrArg Subtype.val he)
  have hu_ne_1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
  have hr_cent_z : r ∈ centralizer ({z} : Set G) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hzCP r hrP)
  have hr_not_N : r ∉ N := by
    intro hrN
    have : u ∈ N := by
      have : (u * r) * r⁻¹ ∈ N := N.mul_mem hvN (N.inv_mem hrN)
      simpa using this
    exact huN this
  have hv_vv : vN * vN = 1 := by
    ext
    have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hu2, pow_orderOf_eq_one])
    have hur1 : u * r * u = r⁻¹ := by simpa [huinv] using hur
    change (u * r) * (u * r) = 1
    calc (u * r) * (u * r) = (u * r * u) * r := by group
      _ = r⁻¹ * r := by rw [hur1]
      _ = 1 := inv_mul_cancel r
  have hz_zz : zN * zN = 1 := by
    ext; change z * z = 1; rw [← sq, ← hz2, pow_orderOf_eq_one]
  have hvz_comm : vN * zN = zN * vN := by
    ext
    change (u * r) * z = z * (u * r)
    exact mem_centralizer_iff.mp hzCP (u * r) (Subgroup.mul_mem _ huP hrP)
  have hvN_ne_1 : vN ≠ 1 := by
    intro he
    have he' : u * r = 1 := congrArg Subtype.val he
    have : r = u⁻¹ := eq_inv_of_mul_eq_one_right he'
    have ho : orderOf r = orderOf u := by rw [this, orderOf_inv]
    rw [hr4, hu2] at ho
    omega
  have hv_ne_z : vN ≠ zN := by
    intro he
    have he' : u * r = z := congrArg Subtype.val he
    rw [← hr2, sq] at he'
    have : u = r := mul_right_cancel he'
    have ho : orderOf u = orderOf r := by rw [this]
    rw [hu2, hr4] at ho
    omega
  obtain ⟨QN, hcard_QN, hv_QN, hz_QN, hQN_comm, hQN_el⟩ :=
    klein4_subgroup vN zN hv_vv hz_zz hvz_comm hvN_ne_1 hzN_ne_1 hv_ne_z
  have hQN_eq_CzN : QN = centralizer ({zN} : Set N) := by
    have hle : QN ≤ centralizer ({zN} : Set N) := by
      intro x hx
      rw [mem_centralizer_singleton_iff]
      exact hQN_comm x zN hx hz_QN
    have hmap_le : (centralizer ({zN} : Set N)).map N.subtype ≤ centralizer ({z} : Set G) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_centralizer_singleton_iff]
      exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp hx)
    have hr_not_map : r ∉ (centralizer ({zN} : Set N)).map N.subtype := by
      rintro ⟨x, _, hx⟩
      exact hr_not_N (hx ▸ x.2)
    have hlt8 : Nat.card (centralizer ({zN} : Set N)) < 8 := by
      rw [← hcz]
      have hcard_map : Nat.card ((centralizer ({zN} : Set N)).map N.subtype) =
          Nat.card (centralizer ({zN} : Set N)) :=
        Nat.card_congr (Subgroup.equivMapOfInjective (centralizer ({zN} : Set N)) N.subtype N.subtype_injective).symm.toEquiv
      rw [← hcard_map]
      exact card_lt_of_ssubset hmap_le hr_cent_z hr_not_map
    have hdvd8 : Nat.card (centralizer ({zN} : Set N)) ∣ 8 := by
      rw [← hcz]
      have hcard_map : Nat.card ((centralizer ({zN} : Set N)).map N.subtype) =
          Nat.card (centralizer ({zN} : Set N)) :=
        Nat.card_congr (Subgroup.equivMapOfInjective (centralizer ({zN} : Set N)) N.subtype N.subtype_injective).symm.toEquiv
      rw [← hcard_map]
      exact Subgroup.card_dvd_of_le hmap_le
    have h4dvd : 4 ∣ Nat.card (centralizer ({zN} : Set N)) := by
      rw [← hcard_QN]
      exact Subgroup.card_dvd_of_le hle
    have hcard_CzN : Nat.card (centralizer ({zN} : Set N)) = 4 := by
      rcases h4dvd with ⟨k, hk⟩
      rw [hk] at hdvd8 hlt8
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        exact absurd hk Nat.card_pos.ne'
      have : k < 2 := by omega
      have : k = 1 := by omega
      rw [hk, this, mul_one]
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_QN, hcard_CzN])
  have hcard_CzN : Nat.card (centralizer ({zN} : Set N)) = 4 := by
    rw [← hQN_eq_CzN, hcard_QN]
  have hQN_eq_CvN : QN = centralizer ({vN} : Set N) := by
    have hle : QN ≤ centralizer ({vN} : Set N) := by
      intro x hx
      rw [mem_centralizer_singleton_iff]
      exact hQN_comm x vN hx hv_QN
    have hcard_CvN : Nat.card (centralizer ({vN} : Set N)) = 4 :=
      (card_cent_eq_of_isConj hvzN).trans hcard_CzN
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_QN, hcard_CvN])
  have hvz_conj_zN : IsConj (vN * zN) zN := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hvzN.symm
    change g * zN * g⁻¹ = vN at hg
    let NQ := normalizer (QN : Set N)
    have hg_NQ : g ∈ NQ := by
      rw [Subgroup.mem_normalizer_iff]
      intro x
      change x ∈ QN ↔ g * x * g⁻¹ ∈ QN
      constructor
      · intro hx
        rw [hQN_eq_CzN, mem_centralizer_singleton_iff] at hx
        rw [hQN_eq_CvN, mem_centralizer_singleton_iff]
        calc (g * x * g⁻¹) * vN = (g * x * g⁻¹) * (g * zN * g⁻¹) := by rw [hg]
          _ = g * (x * zN) * g⁻¹ := by group
          _ = g * (zN * x) * g⁻¹ := by rw [hx]
          _ = (g * zN * g⁻¹) * (g * x * g⁻¹) := by group
          _ = vN * (g * x * g⁻¹) := by rw [hg]
      · intro hx
        rw [hQN_eq_CvN, mem_centralizer_singleton_iff] at hx
        rw [hQN_eq_CzN, mem_centralizer_singleton_iff]
        have : g * (x * zN) * g⁻¹ = g * (zN * x) * g⁻¹ := by
          calc g * (x * zN) * g⁻¹ = (g * x * g⁻¹) * (g * zN * g⁻¹) := by group
            _ = (g * x * g⁻¹) * vN := by rw [hg]
            _ = vN * (g * x * g⁻¹) := hx
            _ = (g * zN * g⁻¹) * (g * x * g⁻¹) := by rw [← hg]
            _ = g * (zN * x) * g⁻¹ := by group
        exact mul_left_cancel (mul_right_cancel this)
    have hQN_le_NQ : QN ≤ NQ := Subgroup.le_normalizer
    let Q_sub : Subgroup NQ := QN.subgroupOf NQ
    have hQ_sub_norm : Q_sub.Normal := by
      refine ⟨fun x hx n => ?_⟩
      change ((n * x * n⁻¹ : NQ) : N) ∈ QN
      have hn : (n : N) ∈ NQ := n.2
      rw [Subgroup.mem_normalizer_iff] at hn
      exact (hn x.1).mp hx
    have hcard_Qsub : Nat.card Q_sub = 4 := by
      rw [← hcard_QN]
      exact Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩) ⟨
        by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab; have h_eq : a = b := Subtype.mk.inj hab; subst h_eq; rfl,
        fun y => ⟨⟨⟨y.1, hQN_le_NQ y.2⟩, y.2⟩, rfl⟩⟩)
    have hodd_idx : Odd Q_sub.index := by
      have hmul := Q_sub.card_mul_index
      have hdvdN : Nat.card NQ ∣ Nat.card N := Subgroup.card_subgroup_dvd_card NQ
      rw [← hmul, hcard_Qsub, hcardN] at hdvdN
      have hdiv35 : Q_sub.index ∣ 3 ^ b * 5 ^ c := by
        have : 4 * Q_sub.index ∣ 4 * (3 ^ b * 5 ^ c) := by simpa [mul_assoc] using hdvdN
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
      exact (((by decide : Odd 3).pow).mul ((by decide : Odd 5).pow)).of_dvd_nat hdiv35
    let g_NQ : NQ := ⟨g, hg_NQ⟩
    let q_g : NQ ⧸ Q_sub := QuotientGroup.mk g_NQ
    let k := orderOf q_g
    have hk_odd : Odd k := by
      have hkdvd : k ∣ Nat.card (NQ ⧸ Q_sub) := by
        rw [Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      exact hodd_idx.of_dvd_nat hkdvd
    have hgk_QN : g ^ k ∈ QN := by
      have hpow : q_g ^ k = 1 := pow_orderOf_eq_one q_g
      have h1 : QuotientGroup.mk (g_NQ ^ k) = (1 : NQ ⧸ Q_sub) := hpow
      have hmem : g_NQ ^ k ∈ Q_sub := (QuotientGroup.eq_one_iff _).mp h1
      rw [Subgroup.mem_subgroupOf] at hmem
      exact hmem
    have hgv_mem : g * vN * g⁻¹ ∈ QN := (Subgroup.mem_normalizer_iff.mp hg_NQ vN).mp hv_QN
    have hgv_ne_1 : g * vN * g⁻¹ ≠ 1 := by
      intro he
      have : vN = 1 := by
        calc vN = g⁻¹ * (g * vN * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [he]
          _ = 1 := by group
      exact hvN_ne_1 this
    have hgv_ne_vN : g * vN * g⁻¹ ≠ vN := by
      intro he
      have h1 : g⁻¹ * vN * g = g⁻¹ * (g * vN * g⁻¹) * g := by rw [he]
      have : zN = vN := by
        calc zN = g⁻¹ * (g * zN * g⁻¹) * g := by group
          _ = g⁻¹ * vN * g := by rw [hg]
          _ = g⁻¹ * (g * vN * g⁻¹) * g := h1
          _ = vN := by group
      exact hv_ne_z this.symm
    have hgv_not_zN : g * vN * g⁻¹ ≠ zN := by
      intro he
      have hg2_z : (g ^ 2) * zN * (g ^ 2)⁻¹ = zN := by
        calc (g ^ 2) * zN * (g ^ 2)⁻¹ = g * (g * zN * g⁻¹) * g⁻¹ := by rw [sq]; group
          _ = g * vN * g⁻¹ := by rw [hg]
          _ = zN := he
      have hg2m_z : ∀ m : ℕ, (g ^ (2 * m)) * zN * (g ^ (2 * m))⁻¹ = zN := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          calc g ^ (2 * (m + 1)) * zN * (g ^ (2 * (m + 1)))⁻¹
              = (g ^ 2) * (g ^ (2 * m) * zN * (g ^ (2 * m))⁻¹) * (g ^ 2)⁻¹ := by
                rw [mul_add, pow_add, mul_assoc]; group
            _ = (g ^ 2) * zN * (g ^ 2)⁻¹ := by rw [ih]
            _ = zN := hg2_z
      obtain ⟨t, ht⟩ := hk_odd
      have hgk_z1 : (g ^ k) * zN * (g ^ k)⁻¹ = vN := by
        rw [ht, pow_add, pow_one]
        calc (g ^ (2 * t) * g) * zN * (g ^ (2 * t) * g)⁻¹
            = g * (g ^ (2 * t) * zN * (g ^ (2 * t))⁻¹) * g⁻¹ := by
              have hcomm_g : g ^ (2 * t) * g = g * g ^ (2 * t) := (Commute.pow_self g (2 * t)).eq
              calc (g ^ (2 * t) * g) * zN * (g ^ (2 * t) * g)⁻¹
                  = (g * g ^ (2 * t)) * zN * (g * g ^ (2 * t))⁻¹ := by rw [hcomm_g]
                _ = g * (g ^ (2 * t) * zN * (g ^ (2 * t))⁻¹) * g⁻¹ := by group
          _ = g * zN * g⁻¹ := by rw [hg2m_z t]
          _ = vN := hg
      have hgk_z2 : (g ^ k) * zN * (g ^ k)⁻¹ = zN := by
        rw [hQN_comm (g ^ k) zN hgk_QN hz_QN]; group
      exact hv_ne_z (hgk_z1.symm.trans hgk_z2)
    have hgv_eq : g * vN * g⁻¹ = vN * zN := by
      rcases hQN_el _ hgv_mem with h1 | h1 | h1 | h1
      · exact absurd h1 hgv_ne_1
      · exact absurd h1 hgv_ne_vN
      · exact absurd h1 hgv_not_zN
      · exact h1
    have hconj_v : IsConj vN (vN * zN) := isConj_iff.mpr ⟨g, hgv_eq⟩
    exact hconj_v.symm.trans hvzN
  have hI_conj : ∀ a ∈ I, IsConj a zN := by
    intro a ha
    have ha2 : orderOf a = 2 := (Finset.mem_filter.mp ha).2
    have ha_pg : IsPGroup 2 (zpowers a) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha2, pow_one])
    obtain ⟨S, hleS⟩ := ha_pg.exists_le_sylow
    have hQN_pg : IsPGroup 2 QN :=
      IsPGroup.of_card (n := 2) (by rw [hcard_QN]; decide)
    obtain ⟨SQ, hleSQ⟩ := hQN_pg.exists_le_sylow
    have hSQ_eq_QN : (SQ : Subgroup N) = QN := by
      refine (Subgroup.eq_of_le_of_card_ge hleSQ ?_).symm
      obtain ⟨k, hk⟩ := (SQ.isPGroup').exists_card_eq
      have hdvd : 2 ^ k ∣ 4 * 3 ^ b * 5 ^ c := by
        rw [← hk, ← hcardN]
        exact Subgroup.card_subgroup_dvd_card (SQ : Subgroup N)
      have hcop : Nat.Coprime (2 ^ k) (3 ^ b * 5 ^ c) :=
        ((by decide : Nat.Coprime 2 3).pow_right b).mul_right ((by decide : Nat.Coprime 2 5).pow_right c) |>.pow_left k
      have hd4 : 2 ^ k ∣ 4 := by
        rw [mul_assoc] at hdvd
        exact hcop.dvd_of_dvd_mul_right hdvd
      rw [hcard_QN, hk]
      exact Nat.le_of_dvd (by decide) hd4
    obtain ⟨xN, hx⟩ := MulAction.exists_smul_eq N S SQ
    have ha_QN : xN * a * xN⁻¹ ∈ QN := by
      rw [← hSQ_eq_QN, ← hx]
      exact ⟨a, hleS (mem_zpowers a), rfl⟩
    have hord2 : orderOf (xN * a * xN⁻¹) = 2 := by rw [orderOf_conj', ha2]
    have ha_ne1 : xN * a * xN⁻¹ ≠ 1 := fun he => by rw [he, orderOf_one] at hord2; omega
    have hconj_xa : IsConj a (xN * a * xN⁻¹) := isConj_iff.mpr ⟨xN, rfl⟩
    rcases hQN_el _ ha_QN with h1 | h1 | h1 | h1
    · exact absurd h1 ha_ne1
    · exact hconj_xa.trans (h1 ▸ hvzN)
    · exact hconj_xa.trans (h1 ▸ IsConj.refl zN)
    · exact hconj_xa.trans (h1 ▸ hvz_conj_zN)
  have hI_card : I.card = 3 ^ b * 5 ^ c := by
    have h_eq : (I : Set N) = (ConjClasses.mk zN).carrier := by
      ext a
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, I]
      constructor
      · intro ha2
        exact hI_conj a (by simpa [I] using ha2)
      · intro hconj
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have ho_eq : orderOf zN = orderOf a := by rw [← hc, orderOf_conj']
        have hoz : orderOf zN = 2 := (Subgroup.orderOf_coe zN).symm.trans hz2
        rw [← ho_eq, hoz]
    have hmul := class_mul_cent zN
    rw [conjClassCard, hcard_CzN, hcardN, Nat.card_eq_fintype_card] at hmul
    have hcard_I_cc : I.card = Fintype.card (ConjClasses.mk zN).carrier := by
      rw [← Fintype.card_coe I]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by
        have := congrArg (fun S : Set N => a ∈ S) h_eq
        simpa using this))
    rw [← hcard_I_cc] at hmul
    have h2 : I.card * 4 = (3 ^ b * 5 ^ c) * 4 := by rw [hmul]; ring
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h2
  have hI_cent : ∀ a ∈ I, Nat.card (centralizer ({a} : Set N)) = 4 := by
    intro a ha
    exact (card_cent_eq_of_isConj (hI_conj a ha)).trans hcard_CzN
  have hI_cent_el : ∀ a ∈ I, ∀ x ∈ centralizer ({a} : Set N), x = 1 ∨ x ∈ I := by
    intro a ha x hx
    obtain ⟨c, hc⟩ := isConj_iff.mp (hI_conj a ha).symm
    have hc_mem : c⁻¹ * x * c ∈ centralizer ({zN} : Set N) := by
      rw [mem_centralizer_singleton_iff] at hx ⊢
      calc (c⁻¹ * x * c) * zN = c⁻¹ * x * (c * zN * c⁻¹) * c := by group
        _ = c⁻¹ * (x * a) * c := by rw [hc]; group
        _ = c⁻¹ * (a * x) * c := by rw [hx]
        _ = c⁻¹ * (c * zN * c⁻¹) * x * c := by rw [← hc]; group
        _ = zN * (c⁻¹ * x * c) := by group
    rw [← hQN_eq_CzN] at hc_mem
    rcases hQN_el _ hc_mem with h1 | h1 | h1 | h1
    · left
      calc x = c * (c⁻¹ * x * c) * c⁻¹ := by group
        _ = c * 1 * c⁻¹ := by rw [h1]
        _ = 1 := by group
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have ho_v : orderOf vN = 2 := orderOf_eq_prime (by rw [sq]; exact hv_vv) hvN_ne_1
      have : orderOf (c⁻¹ * x * c) = orderOf vN := by rw [h1]
      have hco : orderOf (c⁻¹ * x * c) = orderOf x := by simpa using orderOf_conj' c⁻¹ x
      rw [hco, ho_v] at this; exact this
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have ho_z : orderOf zN = 2 := (Subgroup.orderOf_coe zN).symm.trans hz2
      have : orderOf (c⁻¹ * x * c) = orderOf zN := by rw [h1]
      have hco : orderOf (c⁻¹ * x * c) = orderOf x := by simpa using orderOf_conj' c⁻¹ x
      rw [hco, ho_z] at this; exact this
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvz_ne1 : vN * zN ≠ 1 := by
        intro he
        have : vN = zN⁻¹ := eq_inv_of_mul_eq_one_left he
        exact hv_ne_z (this.trans (inv_eq_of_mul_eq_one_right hz_zz))
      have hvz_sq : (vN * zN) ^ 2 = 1 := by
        rw [sq]
        calc (vN * zN) * (vN * zN) = vN * (zN * vN) * zN := by group
          _ = vN * (vN * zN) * zN := by rw [← hvz_comm]
          _ = (vN * vN) * (zN * zN) := by group
          _ = 1 := by rw [hv_vv, hz_zz, mul_one]
      have ho_vz : orderOf (vN * zN) = 2 := orderOf_eq_prime hvz_sq hvz_ne1
      have : orderOf (c⁻¹ * x * c) = orderOf (vN * zN) := by rw [h1]
      have hco : orderOf (c⁻¹ * x * c) = orderOf x := by simpa using orderOf_conj' c⁻¹ x
      rw [hco, ho_vz] at this; exact this
  have h_odd_noninv : ∀ g : N, g ≠ 1 → g ∉ I → Odd (orderOf g) := by
    intro g hg1 hgI
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ orderOf g := Nat.dvd_of_mod_eq_zero (by omega)
    let a : N := g ^ (orderOf g / 2)
    have ha_ord : orderOf a = 2 := by
      have hpos : 0 < orderOf g / 2 := Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) h2dvd) (by decide)
      rw [orderOf_pow_of_dvd hpos.ne' (Nat.div_dvd_of_dvd h2dvd),
        Nat.div_div_self h2dvd (orderOf_pos g).ne']
    have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ord⟩
    have hg_cent : g ∈ centralizer ({a} : Set N) := by
      rw [mem_centralizer_singleton_iff]
      exact (Commute.pow_right (Commute.refl g) (orderOf g / 2)).eq
    rcases hI_cent_el a haI g hg_cent with h1 | h1
    · exact hg1 h1
    · exact hgI h1
  exact ⟨hcardN, hI_card, hI_conj, hI_cent, hI_cent_el, h_odd_noninv⟩

private lemma isConj_w_of_even_cent
    {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G)
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z u r w : G) (hzP : z ∈ (P : Subgroup G)) (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (hcu : Nat.card (centralizer ({u} : Set G)) = 12)
    (hw3 : orderOf w = 3) (hwu : w ∈ centralizer ({u} : Set G))
    (N : Subgroup G) [N.Normal] (hNidx : N.index = 2) (huN : u ∉ N)
    (hvN : u * r ∈ N) (hzN : z ∈ N)
    (I : Finset N)
    (hI_cent_el : ∀ a ∈ I, ∀ x ∈ centralizer ({a} : Set N), x = 1 ∨ x ∈ I)
    (hI_mem : ∀ a : N, a ∈ I ↔ orderOf a = 2)
    (h_odd_noninv : ∀ g : N, g ≠ 1 → g ∉ I → Odd (orderOf g))
    {g : N} (hg1 : g ≠ 1) (hgI : g ∉ I)
    (h2dvd : 2 ∣ Nat.card (centralizer ({(g : G)} : Set G))) :
    IsConj (g : G) w := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t, ht2⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({(g : G)} : Set G)) 2 h2dvd
  have ht2G : orderOf (t : G) = 2 := by simpa [Subgroup.orderOf_coe] using ht2
  have ht_not_N : (t : G) ∉ N := by
    intro htN
    let tN : N := ⟨(t : G), htN⟩
    have htN2 : orderOf tN = 2 := (Subgroup.orderOf_coe tN).symm.trans ht2G
    have htI : tN ∈ I := (hI_mem tN).mpr htN2
    have hg_cent : g ∈ centralizer ({tN} : Set N) := by
      rw [mem_centralizer_singleton_iff]
      ext
      exact (mem_centralizer_singleton_iff.mp t.2).symm
    rcases hI_cent_el tN htI g hg_cent with h1 | h1
    · exact hg1 h1
    · exact hgI h1
  have hconj_tu : IsConj (t : G) u := by
    have ht_pg : IsPGroup 2 (zpowers (t : G)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht2G, pow_one])
    obtain ⟨S, hleS⟩ := ht_pg.exists_le_sylow
    obtain ⟨sG, hs⟩ := MulAction.exists_smul_eq G S P
    let t' : G := sG * (t : G) * sG⁻¹
    have ht'P : t' ∈ (P : Subgroup G) := by
      rw [← hs]
      exact ⟨(t : G), hleS (mem_zpowers (t : G)), rfl⟩
    have ht'2 : orderOf t' = 2 := by rw [orderOf_conj', ht2G]
    have ht'_not_N : t' ∉ N := by
      intro ht'N
      have : (t : G) ∈ N := by
        have := ‹N.Normal›.conj_mem _ ht'N sG⁻¹
        simpa [t', mul_assoc] using this
      exact ht_not_N this
    have hzCP : z ∈ centralizer ((P : Subgroup G) : Set G) := hCP ▸ mem_zpowers z
    have hz_ne_1 : z ≠ 1 := fun he => by rw [he, orderOf_one] at hz2; omega
    have hu_ne_1 : u ≠ 1 := fun he => by rw [he, orderOf_one] at hu2; omega
    let v := u * r
    have hvv : v * v = 1 := by
      have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hu2, pow_orderOf_eq_one])
      have hur1 : u * r * u = r⁻¹ := by simpa [huinv] using hur
      calc (u * r) * (u * r) = (u * r * u) * r := by group
        _ = r⁻¹ * r := by rw [hur1]
        _ = 1 := inv_mul_cancel r
    have hzz : z * z = 1 := by rw [← sq, ← hz2, pow_orderOf_eq_one]
    have hvz : v * z = z * v := mem_centralizer_iff.mp hzCP v (Subgroup.mul_mem _ huP hrP)
    have hv1 : v ≠ 1 := by
      intro he
      have : r = u⁻¹ := eq_inv_of_mul_eq_one_right he
      have ho : orderOf r = orderOf u := by rw [this, orderOf_inv]
      rw [hr4, hu2] at ho
      omega
    have hv_ne_z : v ≠ z := by
      intro he
      have : u * r = r ^ 2 := he.trans hr2.symm
      rw [sq] at this
      have : u = r := mul_right_cancel this
      have ho : orderOf u = orderOf r := by rw [this]
      rw [hu2, hr4] at ho
      omega
    obtain ⟨QG, hcard_QG, hv_QG, hz_QG, _, hQG_el⟩ :=
      klein4_subgroup v z hvv hzz hvz hv1 hz_ne_1 hv_ne_z
    have hQG_le_P : QG ≤ (P : Subgroup G) := by
      intro x hx
      rcases hQG_el x hx with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mul_mem _ huP hrP
      · exact hzP
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ huP hrP) hzP
    have hQG_le_N : QG ≤ N := by
      intro x hx
      rcases hQG_el x hx with rfl | rfl | rfl | rfl
      · exact N.one_mem
      · exact hvN
      · exact hzN
      · exact N.mul_mem hvN hzN
    have hu_not_QG : u ∉ QG := fun huQG => huN (hQG_le_N huQG)
    have ht'_not_QG : t' ∉ QG := fun ht'QG => ht'_not_N (hQG_le_N ht'QG)
    let Q_P : Subgroup ↥(P : Subgroup G) := QG.subgroupOf (P : Subgroup G)
    have hcard_QP : Nat.card Q_P = 4 := by
      rw [← hcard_QG]
      exact Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩) ⟨
        by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab; have h_eq : a = b := Subtype.mk.inj hab; subst h_eq; rfl,
        fun y => ⟨⟨⟨y.1, hQG_le_P y.2⟩, y.2⟩, rfl⟩⟩)
    have hP_card : Nat.card (P : Subgroup G) = 8 := hP
    have hidx_QP : Q_P.index = 2 := by
      have hmul := Q_P.card_mul_index
      rw [hcard_QP, hP_card] at hmul
      omega
    let qP : ↥(P : Subgroup G) → ↥(P : Subgroup G) ⧸ Q_P := QuotientGroup.mk
    have huP_ne_1 : qP ⟨u, huP⟩ ≠ qP 1 := by
      intro he
      exact hu_not_QG (by simpa [Q_P, Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp he.symm)
    have ht'P_ne_1 : qP ⟨t', ht'P⟩ ≠ qP 1 := by
      intro he
      exact ht'_not_QG (by simpa [Q_P, Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp he.symm)
    have hq_eq : qP ⟨u, huP⟩ = qP ⟨t', ht'P⟩ := by
      have huniq := (Nat.card_eq_two_iff' (qP 1)).mp hidx_QP
      exact huniq.unique huP_ne_1 ht'P_ne_1
    have hmem_QP : u⁻¹ * t' ∈ QG := by
      have := QuotientGroup.eq.mp hq_eq
      simpa [Q_P, Subgroup.mem_subgroupOf] using this
    have hconj_t'_t : IsConj (t : G) t' := isConj_iff.mpr ⟨sG, rfl⟩
    have hu_sq : u * u = 1 := by rw [← sq, ← hu2, pow_orderOf_eq_one]
    have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu_sq
    rcases hQG_el (u⁻¹ * t') hmem_QP with h1 | h1 | h1 | h1
    · have : t' = u := by
        calc t' = u * (u⁻¹ * t') := by group
          _ = u * 1 := by rw [h1]
          _ = u := by group
      exact hconj_t'_t.trans (this ▸ IsConj.refl u)
    · have ht'r : t' = r := by
        calc t' = u * (u⁻¹ * t') := by group
          _ = u * (u * r) := by rw [h1]
          _ = (u * u) * r := by group
          _ = r := by rw [hu_sq, one_mul]
      rw [ht'r, hr4] at ht'2
      omega
    · have ht'uz : t' = u * z := by
        calc t' = u * (u⁻¹ * t') := by group
          _ = u * z := by rw [h1]
      have hruz : r * u * r⁻¹ = u * z := by
        have hur1 : u * r * u = r⁻¹ := by simpa [hu_inv] using hur
        have hru_r : r * u * r = u := by
          have h1 : (r * u * r) * u = 1 := by
            calc (r * u * r) * u = r * (u * r * u) := by group
              _ = r * r⁻¹ := by rw [hur1]
              _ = 1 := mul_inv_cancel r
          exact (eq_inv_of_mul_eq_one_left h1).trans hu_inv
        have hrinv : r⁻¹ = r * (r ^ 2)⁻¹ := by group
        calc r * u * r⁻¹ = r * u * (r * (r ^ 2)⁻¹) := by rw [hrinv]
          _ = (r * u * r) * z⁻¹ := by rw [hr2]; group
          _ = u * z := by rw [hru_r, inv_eq_of_mul_eq_one_right hzz]
      have hconj_uz : IsConj t' u := isConj_iff.mpr ⟨r⁻¹, by
        calc r⁻¹ * t' * (r⁻¹)⁻¹ = r⁻¹ * (u * z) * r := by rw [ht'uz]; group
          _ = r⁻¹ * (r * u * r⁻¹) * r := by rw [hruz]
          _ = u := by group⟩
      exact hconj_t'_t.trans hconj_uz
    · have ht'rz : t' = r * z := by
        calc t' = u * (u⁻¹ * t') := by group
          _ = u * (u * r * z) := by rw [h1]
          _ = (u * u) * r * z := by group
          _ = r * z := by rw [hu_sq, one_mul]
      have hrz_inv : r * z = r⁻¹ := by
        rw [← hr2]
        have hr4_1 : r ^ 4 = 1 := by rw [← hr4, pow_orderOf_eq_one]
        calc r * r ^ 2 = r ^ 3 := by group
          _ = r ^ 4 * r⁻¹ := by group
          _ = r⁻¹ := by rw [hr4_1, one_mul]
      rw [ht'rz, hrz_inv, orderOf_inv, hr4] at ht'2
      omega
  obtain ⟨k, hk⟩ := isConj_iff.mp hconj_tu
  let g' : G := k * (g : G) * k⁻¹
  have hg'N : g' ∈ N := ‹N.Normal›.conj_mem _ g.2 k
  have hg'1 : g' ≠ 1 := by
    intro he
    apply hg1
    ext
    calc (g : G) = k⁻¹ * (k * (g : G) * k⁻¹) * k := by group
      _ = k⁻¹ * g' * k := rfl
      _ = k⁻¹ * 1 * k := by rw [he]
      _ = 1 := by group
  have hg'_odd : Odd (orderOf g') := by
    have : orderOf g' = orderOf (g : G) := orderOf_conj' k (g : G)
    rw [this, Subgroup.orderOf_coe]
    exact h_odd_noninv g hg1 hgI
  have hg'_Cu : g' ∈ centralizer ({u} : Set G) := by
    rw [mem_centralizer_singleton_iff]
    have htg := mem_centralizer_singleton_iff.mp t.2
    calc g' * u = (k * (g : G) * k⁻¹) * (k * (t : G) * k⁻¹) := by rw [hk]
      _ = k * ((g : G) * (t : G)) * k⁻¹ := by group
      _ = k * ((t : G) * (g : G)) * k⁻¹ := by rw [← htg]
      _ = (k * (t : G) * k⁻¹) * (k * (g : G) * k⁻¹) := by group
      _ = u * g' := by rw [hk]
  let K : Subgroup (centralizer ({u} : Set G)) := N.subgroupOf (centralizer ({u} : Set G))
  have hK_idx : K.index = 2 := by
    let φ_K : centralizer ({u} : Set G) ⧸ K → G ⧸ N :=
      Quotient.lift (fun y : centralizer ({u} : Set G) => (QuotientGroup.mk (y : G) : G ⧸ N))
        (fun _ _ hrel => QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)))
    have hinj : Function.Injective φ_K := by
      intro a b hab
      obtain ⟨y₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y₂, rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      change (QuotientGroup.mk (y₁ : G) : G ⧸ N) = QuotientGroup.mk (y₂ : G) at hab
      exact QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp hab))
    have hcard_le : Fintype.card (centralizer ({u} : Set G) ⧸ K) ≤ Fintype.card (G ⧸ N) :=
      Fintype.card_le_of_injective _ hinj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcard_le
    change K.index ≤ N.index at hcard_le
    rw [hNidx] at hcard_le
    have hK_pos : 0 < K.index := Nat.card_pos
    have hne1 : K.index ≠ 1 := by
      intro he1
      have htop : K = ⊤ := Subgroup.index_eq_one.mp he1
      have huK : (⟨u, self_le_cent u (mem_zpowers u)⟩ : centralizer ({u} : Set G)) ∈ K :=
        htop ▸ Subgroup.mem_top _
      exact huN huK
    omega
  have hcardK : Nat.card K = 6 := by
    have hmul := K.card_mul_index
    rw [hK_idx, hcu] at hmul
    omega
  have hw_odd : Odd (orderOf w) := by rw [hw3]; decide
  have hwN : w ∈ N := odd_order_mem_normal_index_two (by rw [← hNidx]; exact N.card_mul_index) hw_odd
  let wK : K := ⟨⟨w, hwu⟩, hwN⟩
  have ho_wK : orderOf wK = 3 := by
    have : orderOf wK = orderOf w := (Subgroup.orderOf_coe wK).symm.trans (Subgroup.orderOf_coe (wK : centralizer ({u} : Set G))).symm
    rw [this, hw3]
  have hcard_zpw : Nat.card (zpowers wK) = 3 := (Nat.card_zpowers wK).trans ho_wK
  have hidx_w : (zpowers wK).index = 2 := by
    have hmul := (zpowers wK).card_mul_index
    rw [hcard_zpw, hcardK] at hmul
    omega
  have hnorm_w : (zpowers wK).Normal := normal_of_index_two hidx_w
  let g'K : K := ⟨⟨g', hg'_Cu⟩, hg'N⟩
  have ho_g'K_odd : Odd (orderOf g'K) := by
    have : orderOf g'K = orderOf g' := (Subgroup.orderOf_coe g'K).symm.trans (Subgroup.orderOf_coe (g'K : centralizer ({u} : Set G))).symm
    rwa [this]
  have hg'_zpw : g'K ∈ zpowers wK :=
    odd_order_mem_normal_index_two (by rw [← hidx_w]; exact (zpowers wK).card_mul_index) ho_g'K_odd
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg'_zpw
  have hwK3 : wK ^ (3 : ℤ) = 1 := by
    exact_mod_cast (by rw [← ho_wK, pow_orderOf_eq_one] : wK ^ 3 = 1)
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hg'_cases : g' = w ∨ g' = w⁻¹ := by
    rcases hm3 with h0 | h1 | h2
    · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      rw [zpow_mul, hwK3, one_zpow] at hm
      exact absurd (congrArg (fun x : K => (x.1 : G)) hm.symm) hg'1
    · have : m = 3 * (m / 3) + 1 := by omega
      rw [this, zpow_add, zpow_mul, hwK3, one_zpow, one_mul, zpow_one] at hm
      left
      exact (congrArg (fun x : K => (x.1 : G)) hm.symm)
    · have : m = 3 * (m / 3) + 2 := by omega
      rw [this, zpow_add, zpow_mul, hwK3, one_zpow, one_mul] at hm
      right
      have h_w2 : wK ^ (2 : ℤ) = wK⁻¹ := by
        calc wK ^ (2 : ℤ) = wK ^ (3 : ℤ) * wK⁻¹ := by group
          _ = wK⁻¹ := by rw [hwK3, one_mul]
      rw [h_w2] at hm
      exact (congrArg (fun x : K => (x.1 : G)) hm.symm)
  have hconj_g_g' : IsConj (g : G) g' := isConj_iff.mpr ⟨k, rfl⟩
  rcases hg'_cases with hgw | hgw
  · rwa [hgw] at hconj_g_g'
  · have hcent_inv : centralizer ({w⁻¹} : Set G) = centralizer ({w} : Set G) := by
      ext x
      simp only [mem_centralizer_singleton_iff]
      constructor
      · intro hx
        calc x * w = w * (w⁻¹ * x) * w := by group
          _ = w * (x * w⁻¹) * w := by rw [← hx]
          _ = w * x := by group
      · intro hx
        calc x * w⁻¹ = w⁻¹ * (w * x) * w⁻¹ := by group
          _ = w⁻¹ * (x * w) * w⁻¹ := by rw [← hx]
          _ = w⁻¹ * x := by group
    have hconj_winv : IsConj w⁻¹ w := isConj_of_card_cent_eq h (by rw [hcent_inv])
    rw [hgw] at hconj_g_g'
    exact hconj_g_g'.trans hconj_winv

private lemma brauer_fowler_arith (b c : ℕ) (hb : 2 ≤ b) (hc : 0 < c) :
    8 * (b + 1) * (c + 1) ≤ 3 ^ b * 5 ^ c + 4 := by
  have hbase : ∀ b' : ℕ, 2 ≤ b' → 8 * (b' + 1) * 2 ≤ 3 ^ b' * 5 ^ 1 + 4 := by
    intro b' hb'
    induction b' with
    | zero => omega
    | succ b' ih =>
      by_cases hb2 : b' = 1
      · subst hb2; norm_num
      · have ih' := ih (by omega)
        have h3pow : 9 ≤ 3 ^ b' := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ b' := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at ⊢
        nlinarith
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc1 : c = 0
    · subst hc1
      exact hbase b hb
    · have ih' := ih (by omega)
      have h35 : 45 ≤ 3 ^ b * 5 ^ c := by
        have h3 : 9 ≤ 3 ^ b := calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
        have h5 : 5 ≤ 5 ^ c := calc 5 = 5 ^ 1 := by decide
          _ ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      rw [pow_succ]
      nlinarith

theorem brauer_fowler_contradiction
    {G : Type} [Group G] [Fintype G] [Nontrivial G] {b c : ℕ}
    (hb : 2 ≤ b) (hc : 0 < c)
    (hn : Nat.card G = 8 * 3 ^ b * 5 ^ c)
    (h : HasDistinctConjClassSizes G)
    (hno3 : ∀ g : G, Nat.card (centralizer ({g} : Set G)) ≠ 3)
    (P : Sylow 2 G) (hP : Nat.card P = 8)
    (z u r w : G) (hzP : z ∈ (P : Subgroup G)) (huP : u ∈ (P : Subgroup G)) (hrP : r ∈ (P : Subgroup G))
    (hz2 : orderOf z = 2) (hu2 : orderOf u = 2) (hr4 : orderOf r = 4)
    (hr2 : r ^ 2 = z) (hur : u * r * u⁻¹ = r⁻¹)
    (hCP : centralizer ((P : Subgroup G) : Set G) = zpowers z)
    (hcu : Nat.card (centralizer ({u} : Set G)) = 12)
    (hw3 : orderOf w = 3) (hwu : w ∈ centralizer ({u} : Set G))
    (hcuw : centralizer ({u} : Set G) ⊓ centralizer ({w} : Set G) = zpowers (u * w))
    (N : Subgroup G) [N.Normal] (hNidx : N.index = 2) (huN : u ∉ N)
    (hvN : u * r ∈ N) (hzN : z ∈ N)
    (hvzN : IsConj (⟨u * r, hvN⟩ : N) (⟨z, hzN⟩ : N))
    (hcz : Nat.card (centralizer ({z} : Set G)) = 8) :
    False := by
  let _ := hcuw
  let I : Finset N := Finset.univ.filter (fun a : N => orderOf a = 2)
  have hI_mem : ∀ a : N, a ∈ I ↔ orderOf a = 2 := fun a => by simp [I]
  obtain ⟨hcardN, hI_card, hI_conj, hI_cent, hI_cent_el, h_odd_noninv⟩ :=
    involutions_in_N hn P z u r hzP huP hrP hz2 hu2 hr4 hr2 hur hCP N hNidx huN hvN hzN hvzN hcz
  let T : Finset N := Finset.univ.filter (fun g : N => g ≠ 1 ∧ g ∉ I)
  let C : Finset (ConjClasses G) := T.image (fun g : N => ConjClasses.mk (g : G))
  let centCard : ConjClasses G → ℕ := fun cc => Nat.card G / conjClassCard cc
  have hcentCard_mk : ∀ x : G, centCard (ConjClasses.mk x) = Nat.card (centralizer ({x} : Set G)) := by
    intro x
    have hmul := class_mul_cent x
    have hpos : 0 < conjClassCard (ConjClasses.mk x) := by
      by_contra h0
      have : conjClassCard (ConjClasses.mk x) = 0 := by omega
      rw [this, zero_mul] at hmul
      exact Nat.card_pos.ne' hmul.symm
    exact Nat.div_eq_of_eq_mul_right hpos hmul.symm
  have hcentCard_inj : Function.Injective centCard := by
    intro c₁ c₂ heq
    obtain ⟨x₁, hx₁⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨x₂, hx₂⟩ := ConjClasses.mk_surjective c₂
    subst hx₁; subst hx₂
    rw [hcentCard_mk, hcentCard_mk] at heq
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_of_card_cent_eq h heq)
  let D : Finset ℕ := ((3 ^ b * 5 ^ c).divisors.erase 1).erase 3
  have hD_card : D.card ≤ (b + 1) * (c + 1) - 2 := by
    have h35_pos : 0 < 3 ^ b * 5 ^ c := by positivity
    have h1_mem : 1 ∈ (3 ^ b * 5 ^ c).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, h35_pos.ne'⟩
    have h3_mem : 3 ∈ (3 ^ b * 5 ^ c).divisors := by
      apply Nat.mem_divisors.mpr ⟨_, h35_pos.ne'⟩
      have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      exact dvd_mul_of_dvd_left h3b (5 ^ c)
    have h3_erase : 3 ∈ (3 ^ b * 5 ^ c).divisors.erase 1 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
    have hD_eq : D.card + 2 = (3 ^ b * 5 ^ c).divisors.card := by
      dsimp [D]
      rw [Finset.card_erase_of_mem h3_erase, Finset.card_erase_of_mem h1_mem]
      have h2le : 2 ≤ (3 ^ b * 5 ^ c).divisors.card := by
        have hsub : ({1, 3} : Finset ℕ) ⊆ (3 ^ b * 5 ^ c).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (by decide)] at this
        exact this
      omega
    have hdiv_sub : (3 ^ b * 5 ^ c).divisors ⊆
        (Finset.Iic b ×ˢ Finset.Iic c).image (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd.1
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd₁
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd₂
      rw [Finset.mem_image]
      exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hi, Finset.mem_Iic.mpr hj⟩, rfl⟩
    have hdiv_le : (3 ^ b * 5 ^ c).divisors.card ≤ (b + 1) * (c + 1) := by
      calc (3 ^ b * 5 ^ c).divisors.card
          ≤ ((Finset.Iic b ×ˢ Finset.Iic c).image (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2)).card :=
            Finset.card_le_card hdiv_sub
        _ ≤ (Finset.Iic b ×ˢ Finset.Iic c).card := Finset.card_image_le
        _ = (b + 1) * (c + 1) := by simp [Finset.card_product, Nat.card_Iic]
    omega
  have hC_card : C.card ≤ (b + 1) * (c + 1) - 1 := by
    have hmap_sub : (C.erase (ConjClasses.mk w)).image centCard ⊆ D := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨cc, hcc, rfl⟩ := hk
      obtain ⟨hcc_ne_w, hccC⟩ := Finset.mem_erase.mp hcc
      obtain ⟨g, hgT, rfl⟩ := Finset.mem_image.mp hccC
      obtain ⟨hg1, hgI⟩ := (Finset.mem_filter.mp hgT).2
      rw [hcentCard_mk]
      have hnot2 : ¬ (2 ∣ Nat.card (centralizer ({(g : G)} : Set G))) := by
        intro h2
        apply hcc_ne_w
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_w_of_even_cent h P hP z u r w hzP huP hrP hz2 hu2 hr4 hr2 hur hCP hcu hw3 hwu
            N hNidx huN hvN hzN I hI_cent_el hI_mem h_odd_noninv hg1 hgI h2)
      have hdvdG : Nat.card (centralizer ({(g : G)} : Set G)) ∣ 8 * 3 ^ b * 5 ^ c := by
        rw [← hn]
        exact Subgroup.card_subgroup_dvd_card _
      have hcop8 : Nat.Coprime (Nat.card (centralizer ({(g : G)} : Set G))) 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
      have hdvd35 : Nat.card (centralizer ({(g : G)} : Set G)) ∣ 3 ^ b * 5 ^ c := by
        rw [mul_assoc] at hdvdG
        exact hcop8.dvd_of_dvd_mul_left hdvdG
      have h35_pos : 0 < 3 ^ b * 5 ^ c := by positivity
      have hne1 : Nat.card (centralizer ({(g : G)} : Set G)) ≠ 1 := by
        intro he1
        have hd_ord : orderOf (g : G) ∣ 1 := by
          rw [← he1, Nat.card_eq_fintype_card]
          have : orderOf (g : G) = orderOf (⟨(g : G), self_le_cent (g : G) (mem_zpowers (g : G))⟩ : centralizer ({(g : G)} : Set G)) := by simp
          rw [this]
          exact orderOf_dvd_card
        have hgG1 : (g : G) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd_ord)
        exact hg1 (Subtype.ext hgG1)
      have hne3 : Nat.card (centralizer ({(g : G)} : Set G)) ≠ 3 := hno3 (g : G)
      simp only [D, Finset.mem_erase, Nat.mem_divisors]
      exact ⟨hne3, hne1, hdvd35, h35_pos.ne'⟩
    have herase_le : (C.erase (ConjClasses.mk w)).card ≤ D.card := by
      rw [← Finset.card_image_of_injective (C.erase (ConjClasses.mk w)) hcentCard_inj]
      exact Finset.card_le_card hmap_sub
    have hC_le : C.card ≤ (C.erase (ConjClasses.mk w)).card + 1 := by
      by_cases hmem : ConjClasses.mk w ∈ C
      · rw [Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      · rw [Finset.erase_eq_of_notMem hmem]
        omega
    have hbc6 : 6 ≤ (b + 1) * (c + 1) := by
      have : 3 ≤ b + 1 := by omega
      have : 2 ≤ c + 1 := by omega
      nlinarith
    omega
  let S : Finset (N × N) := (I ×ˢ I).filter (fun p => p.1 * p.2 ∈ T)
  have hS_lower : S.card = (3 ^ b * 5 ^ c) * (3 ^ b * 5 ^ c - 3) := by
    have hpart : S.card = ∑ a ∈ I, (I.filter (fun b => a * b ∈ T)).card := by
      have hS_eq : S = I.biUnion (fun a => (I.filter (fun b => a * b ∈ T)).map
          ⟨fun b => (a, b), fun {_ _} h => (Prod.mk.inj h).2⟩) := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
        · rintro ⟨a', ha', b', ⟨hb', hab'⟩, he⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact ⟨⟨ha', hb'⟩, hab'⟩
      rw [hS_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun a _ => Finset.card_map _)
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ hx hy
        simp only [Finset.mem_map, Finset.mem_filter] at hx hy
        obtain ⟨b₁, _, hb₁⟩ := hx
        obtain ⟨b₂, _, hb₂⟩ := hy
        have h1 : a₁ = x := (Prod.mk.inj hb₁).1
        have h2 : a₂ = x := (Prod.mk.inj hb₂).1
        exact hne (h1.trans h2.symm)
    rw [hpart]
    have hfib : ∀ a ∈ I, (I.filter (fun b => a * b ∈ T)).card = 3 ^ b * 5 ^ c - 3 := by
      intro a ha
      have ha2 : a * a = 1 := by
        rw [← sq, ← (hI_mem a).mp ha, pow_orderOf_eq_one]
      have hiff : ∀ b ∈ I, a * b ∈ T ↔ b ∉ centralizer ({a} : Set N) := by
        intro b hb
        have hb2 : b * b = 1 := by
          rw [← sq, ← (hI_mem b).mp hb, pow_orderOf_eq_one]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hI_mem, ne_eq,
          mem_centralizer_singleton_iff]
        have h_or : a * b = 1 ∨ orderOf (a * b) = 2 ↔ b * a = a * b := by
          constructor
          · rintro (h1 | h2)
            · have : b = a⁻¹ := eq_inv_of_mul_eq_one_right h1
              have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
              rw [this, hainv]
            · have hab2 : (a * b) * (a * b) = 1 := by rw [← sq, ← h2, pow_orderOf_eq_one]
              calc b * a = (b * b) * (b * a) * (a * a) := by rw [hb2, ha2, one_mul, mul_one]
                _ = b * (b * b) * a * a * a := by group
                _ = b * 1 * a * a * a := by rw [hb2]
                _ = b * (a * a) * a := by group
                _ = b * 1 * a := by rw [ha2]
                _ = 1 * (b * a) := by group
                _ = ((a * b) * (a * b)) * (b * a) := by rw [hab2]
                _ = a * b * a * (b * b) * a := by group
                _ = a * b * (a * a) := by rw [hb2, mul_one, mul_assoc]
                _ = a * b := by rw [ha2, mul_one]
          · intro hcomm
            have hab2 : (a * b) ^ 2 = 1 := by
              rw [sq]
              calc (a * b) * (a * b) = a * (b * a) * b := by group
                _ = a * (a * b) * b := by rw [← hcomm]
                _ = (a * a) * (b * b) := by group
                _ = 1 := by rw [ha2, hb2, mul_one]
            by_cases h1 : a * b = 1
            · exact Or.inl h1
            · right; exact orderOf_eq_prime hab2 h1
        tauto
      have hcomp : I.filter (fun b => a * b ∈ T) = I \ I.filter (fun b => b ∈ centralizer ({a} : Set N)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hb, habT⟩
          exact ⟨hb, fun ⟨_, hbc⟩ => (hiff b hb).mp habT hbc⟩
        · rintro ⟨hb, hnot⟩
          exact ⟨hb, (hiff b hb).mpr (fun hbc => hnot ⟨hb, hbc⟩)⟩
      have hcard_cent_I : (I.filter (fun b => b ∈ centralizer ({a} : Set N))).card = 3 := by
        let ca := centralizer ({a} : Set N)
        let e1 : {b : N // b ∈ I.filter (fun b => b ∈ ca)} ≃ {x : ca // x ≠ 1} := {
          toFun := fun b => ⟨⟨b.1, (Finset.mem_filter.mp b.2).2⟩, fun he => by
            have hb1 : b.1 = 1 := congrArg Subtype.val he
            have hbI : b.1 ∈ I := (Finset.mem_filter.mp b.2).1
            rw [hb1, hI_mem, orderOf_one] at hbI
            omega⟩
          invFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr
            ⟨(hI_cent_el a ha x.1.1 x.1.2).resolve_left (fun he => x.2 (Subtype.ext he)), x.1.2⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        }
        have hcard_lhs : (I.filter (fun b => b ∈ ca)).card = Fintype.card {b : N // b ∈ I.filter (fun b => b ∈ ca)} :=
          (Fintype.card_coe _).symm
        have hcard_rhs : Fintype.card {x : ca // x ≠ 1} = Fintype.card ca - 1 := by
          have := Fintype.card_subtype_compl (fun x : ca => x = 1)
          simp only [Fintype.card_unique] at this
          exact this
        rw [hcard_lhs, Fintype.card_congr e1, hcard_rhs, ← Nat.card_eq_fintype_card, hI_cent a ha]
      rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hI_card, hcard_cent_I]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hI_card]
  have hS_upper : S.card ≤ ((b + 1) * (c + 1) - 1) * (8 * 3 ^ b * 5 ^ c) := by
    have hfib_sum : S.card = ∑ g ∈ T, (S.filter (fun p => p.1 * p.2 = g)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : N × N => p.1 * p.2) (t := T)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hfib_le : ∀ g ∈ T, (S.filter (fun p => p.1 * p.2 = g)).card ≤ Nat.card (centralizer ({(g : G)} : Set G)) := by
      intro g _
      let Sg := S.filter (fun p => p.1 * p.2 = g)
      change Sg.card ≤ Nat.card (centralizer ({(g : G)} : Set G))
      by_cases hne : Sg.Nonempty
      · obtain ⟨⟨a₀, b₀⟩, h0⟩ := hne
        have h0_mem := Finset.mem_filter.mp h0
        have ha₀I : a₀ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h0_mem.1).1).1
        have hb₀I : b₀ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp h0_mem.1).1).2
        have ha₀b₀ : a₀ * b₀ = g := h0_mem.2
        have ha₀2 : a₀ * a₀ = 1 := by rw [← sq, ← (hI_mem a₀).mp ha₀I, pow_orderOf_eq_one]
        have hb₀2 : b₀ * b₀ = 1 := by rw [← sq, ← (hI_mem b₀).mp hb₀I, pow_orderOf_eq_one]
        have ha₀inv : a₀⁻¹ = a₀ := inv_eq_of_mul_eq_one_right ha₀2
        have hb₀inv : b₀⁻¹ = b₀ := inv_eq_of_mul_eq_one_right hb₀2
        have h_conj0 : a₀ * g * a₀⁻¹ = g⁻¹ := by
          calc a₀ * g * a₀⁻¹ = a₀ * (a₀ * b₀) * a₀ := by rw [← ha₀b₀, ha₀inv]
            _ = (a₀ * a₀) * b₀ * a₀ := by group
            _ = b₀⁻¹ * a₀⁻¹ := by rw [ha₀2, one_mul, ha₀inv, hb₀inv]
            _ = (a₀ * b₀)⁻¹ := (mul_inv_rev a₀ b₀).symm
            _ = g⁻¹ := by rw [ha₀b₀]
        let f : Sg → centralizer ({(g : G)} : Set G) := fun p =>
          ⟨((a₀⁻¹ * p.1.1 : N) : G), by
            have hp_mem := Finset.mem_filter.mp p.2
            have haI : p.1.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hp_mem.1).1).1
            have hbI : p.1.2 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hp_mem.1).1).2
            have habg : p.1.1 * p.1.2 = g := hp_mem.2
            have ha2 : p.1.1 * p.1.1 = 1 := by rw [← sq, ← (hI_mem p.1.1).mp haI, pow_orderOf_eq_one]
            have hb2 : p.1.2 * p.1.2 = 1 := by rw [← sq, ← (hI_mem p.1.2).mp hbI, pow_orderOf_eq_one]
            have hainv : p.1.1⁻¹ = p.1.1 := inv_eq_of_mul_eq_one_right ha2
            have hbinv : p.1.2⁻¹ = p.1.2 := inv_eq_of_mul_eq_one_right hb2
            have h_conjp : p.1.1 * g * p.1.1⁻¹ = g⁻¹ := by
              calc p.1.1 * g * p.1.1⁻¹ = p.1.1 * (p.1.1 * p.1.2) * p.1.1 := by rw [← habg, hainv]
                _ = (p.1.1 * p.1.1) * p.1.2 * p.1.1 := by group
                _ = p.1.2⁻¹ * p.1.1⁻¹ := by rw [ha2, one_mul, hainv, hbinv]
                _ = (p.1.1 * p.1.2)⁻¹ := (mul_inv_rev p.1.1 p.1.2).symm
                _ = g⁻¹ := by rw [habg]
            have hcommN : (a₀⁻¹ * p.1.1) * g = g * (a₀⁻¹ * p.1.1) := by
              have h1 : (a₀⁻¹ * p.1.1) * g * (a₀⁻¹ * p.1.1)⁻¹ = g := by
                calc (a₀⁻¹ * p.1.1) * g * (a₀⁻¹ * p.1.1)⁻¹
                    = a₀⁻¹ * (p.1.1 * g * p.1.1⁻¹) * a₀ := by group
                  _ = a₀ * g⁻¹ * a₀⁻¹ := by rw [h_conjp, ha₀inv]
                  _ = (a₀ * g * a₀⁻¹)⁻¹ := by group
                  _ = (g⁻¹)⁻¹ := by rw [h_conj0]
                  _ = g := inv_inv g
              calc (a₀⁻¹ * p.1.1) * g = ((a₀⁻¹ * p.1.1) * g * (a₀⁻¹ * p.1.1)⁻¹) * (a₀⁻¹ * p.1.1) := by group
                _ = g * (a₀⁻¹ * p.1.1) := by rw [h1]
            rw [mem_centralizer_singleton_iff]
            exact congrArg Subtype.val hcommN⟩
        have hinj : Function.Injective f := by
          intro p₁ p₂ heq
          have he0 : ((a₀⁻¹ * p₁.1.1 : N) : G) = ((a₀⁻¹ * p₂.1.1 : N) : G) :=
            congrArg (fun x : centralizer ({(g : G)} : Set G) => (x : G)) heq
          have he1 : a₀⁻¹ * p₁.1.1 = a₀⁻¹ * p₂.1.1 := Subtype.ext he0
          have ha_eq : p₁.1.1 = p₂.1.1 := mul_left_cancel he1
          have hg₁ : p₁.1.1 * p₁.1.2 = g := (Finset.mem_filter.mp p₁.2).2
          have hg₂ : p₂.1.1 * p₂.1.2 = g := (Finset.mem_filter.mp p₂.2).2
          have hb_eq : p₁.1.2 = p₂.1.2 := by
            apply mul_left_cancel (a := p₁.1.1)
            rw [hg₁, ha_eq, hg₂]
          exact Subtype.ext (Prod.ext ha_eq hb_eq)
        have hle := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hsum_le : S.card ≤ ∑ g ∈ T, Nat.card (centralizer ({(g : G)} : Set G)) := by
      rw [hfib_sum]
      exact Finset.sum_le_sum hfib_le
    have hgroup_sum : ∑ g ∈ T, Nat.card (centralizer ({(g : G)} : Set G)) =
        ∑ cc ∈ C, ∑ g ∈ T.filter (fun g : N => ConjClasses.mk (g : G) = cc),
          Nat.card (centralizer ({(g : G)} : Set G)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩) _
    have hcc_le : ∀ cc ∈ C,
        ∑ g ∈ T.filter (fun g : N => ConjClasses.mk (g : G) = cc),
          Nat.card (centralizer ({(g : G)} : Set G)) ≤ Nat.card G := by
      intro cc hcc
      obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hcc
      have hconst : ∀ g ∈ T.filter (fun g : N => ConjClasses.mk (g : G) = ConjClasses.mk (g₀ : G)),
          Nat.card (centralizer ({(g : G)} : Set G)) = Nat.card (centralizer ({(g₀ : G)} : Set G)) := by
        intro g hg
        have hm := (Finset.mem_filter.mp hg).2
        exact card_cent_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hm)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hcard_fib : (T.filter (fun g : N => ConjClasses.mk (g : G) = ConjClasses.mk (g₀ : G))).card ≤
          conjClassCard (ConjClasses.mk (g₀ : G)) := by
        let f : {g : N // g ∈ T.filter (fun g : N => ConjClasses.mk (g : G) = ConjClasses.mk (g₀ : G))} →
            (ConjClasses.mk (g₀ : G)).carrier := fun x =>
          ⟨(x.1 : G), ConjClasses.mem_carrier_iff_mk_eq.mpr (Finset.mem_filter.mp x.2).2⟩
        have hinj : Function.Injective f := by
          intro x₁ x₂ heq
          have hx_eq : (x₁.1 : G) = (x₂.1 : G) :=
            congrArg (fun x : (ConjClasses.mk (g₀ : G)).carrier => (x : G)) heq
          exact Subtype.ext (Subtype.ext hx_eq)
        have hle := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle
        exact hle
      calc (T.filter (fun g : N => ConjClasses.mk (g : G) = ConjClasses.mk (g₀ : G))).card *
            Nat.card (centralizer ({(g₀ : G)} : Set G))
          ≤ conjClassCard (ConjClasses.mk (g₀ : G)) * Nat.card (centralizer ({(g₀ : G)} : Set G)) :=
            Nat.mul_le_mul_right _ hcard_fib
        _ = Nat.card G := class_mul_cent (g₀ : G)
    calc S.card ≤ ∑ cc ∈ C, Nat.card G := by
          rw [hgroup_sum] at hsum_le
          exact hsum_le.trans (Finset.sum_le_sum hcc_le)
      _ = C.card * Nat.card G := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((b + 1) * (c + 1) - 1) * (8 * 3 ^ b * 5 ^ c) := by
          rw [hn]
          exact Nat.mul_le_mul_right _ hC_card
  have hle_both : (3 ^ b * 5 ^ c - 3) * (3 ^ b * 5 ^ c) ≤
      (8 * ((b + 1) * (c + 1) - 1)) * (3 ^ b * 5 ^ c) := by
    calc (3 ^ b * 5 ^ c - 3) * (3 ^ b * 5 ^ c)
        = (3 ^ b * 5 ^ c) * (3 ^ b * 5 ^ c - 3) := mul_comm _ _
      _ = S.card := hS_lower.symm
      _ ≤ ((b + 1) * (c + 1) - 1) * (8 * 3 ^ b * 5 ^ c) := hS_upper
      _ = (8 * ((b + 1) * (c + 1) - 1)) * (3 ^ b * 5 ^ c) := by ring
  have h35_pos : 0 < 3 ^ b * 5 ^ c := by positivity
  have hcancel : 3 ^ b * 5 ^ c - 3 ≤ 8 * ((b + 1) * (c + 1) - 1) :=
    Nat.le_of_mul_le_mul_right hle_both h35_pos
  have harith : 8 * ((b + 1) * (c + 1)) ≤ 3 ^ b * 5 ^ c + 4 := by
    rw [← mul_assoc]
    exact brauer_fowler_arith b c hb hc
  have h1le : 1 ≤ (b + 1) * (c + 1) := by
    have : 1 ≤ b + 1 := by omega
    have : 1 ≤ c + 1 := by omega
    nlinarith
  have h8mul : 8 * ((b + 1) * (c + 1) - 1) = 8 * ((b + 1) * (c + 1)) - 8 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [h8mul] at hcancel
  have h45 : 45 ≤ 3 ^ b * 5 ^ c := by
    have h3 : 9 ≤ 3 ^ b := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
    have h5 : 5 ≤ 5 ^ c := calc 5 = 5 ^ 1 := by decide
      _ ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) hc
    nlinarith
  omega

end H1Part3


namespace H1Glue
open Subgroup ConjClasses ConjugacyClassSizes Finset
open scoped Classical

private lemma conj_centralizer_card {G : Type} [Group G] [Fintype G] (g x : G) :
    Nat.card (centralizer ({g * x * g⁻¹} : Set G)) = Nat.card (centralizer ({x} : Set G)) := by
  have heq : centralizer ({g * x * g⁻¹} : Set G) =
      (centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom := by
    ext t
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map]
    constructor
    · intro ht
      refine ⟨g⁻¹ * t * g, Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
      · calc g⁻¹ * t * g * x = g⁻¹ * (t * (g * x * g⁻¹)) * g := by group
          _ = g⁻¹ * (g * x * g⁻¹ * t) * g := by rw [ht]
          _ = x * (g⁻¹ * t * g) := by group
      · change g * (g⁻¹ * t * g) * g⁻¹ = t
        group
    · rintro ⟨s, hs, rfl⟩
      have hs' : s * x = x * s := Subgroup.mem_centralizer_singleton_iff.mp hs
      change g * s * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * s * g⁻¹)
      calc g * s * g⁻¹ * (g * x * g⁻¹) = g * (s * x) * g⁻¹ := by group
        _ = g * (x * s) * g⁻¹ := by rw [hs']
        _ = g * x * g⁻¹ * (g * s * g⁻¹) := by group
  rw [heq]
  exact Nat.card_congr ((MulAut.conj g).subgroupMap (centralizer ({x} : Set G))).symm.toEquiv

private lemma cent_card_eq_of_isConj {G : Type} [Group G] [Fintype G] {x y : G}
    (hc : IsConj x y) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G)) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  exact (conj_centralizer_card g x).symm

private lemma cent_inv {G : Type} [Group G] (x : G) :
    centralizer ({x⁻¹} : Set G) = centralizer ({x} : Set G) := by
  rw [← centralizer_closure ({x⁻¹} : Set G), ← centralizer_closure ({x} : Set G),
    ← zpowers_eq_closure, ← zpowers_eq_closure, zpowers_inv]

private lemma orderOf_six_of_cent_six {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {y : G} (hn : 6 < Nat.card G)
    (hc : Nat.card (centralizer ({y} : Set G)) = 6) : orderOf y = 6 := by
  by_contra hne
  have hself : zpowers y ≤ centralizer ({y} : Set G) :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)
  have od : orderOf y ∣ 6 := by
    have := card_dvd_of_le hself
    rwa [Nat.card_zpowers, hc] at this
  have hn1 : orderOf y ≠ 1 := by
    intro h1
    obtain rfl := orderOf_eq_one_iff.mp h1
    have htop : centralizer ({(1 : G)} : Set G) = ⊤ := by ext; simp [mem_centralizer_singleton_iff]
    rw [htop, card_top] at hc
    omega
  have hp_cop : (6 / orderOf y).Prime ∧ (orderOf y).Coprime (6 / orderOf y) := by
    have hpos : 0 < orderOf y := orderOf_pos y
    have hle : orderOf y ≤ 6 := Nat.le_of_dvd (by decide) od
    interval_cases orderOf y
    · exact absurd rfl hn1
    · decide
    · decide
    · exfalso; exact absurd od (by decide)
    · exfalso; exact absurd od (by decide)
    · exact absurd rfl hne
  obtain ⟨hp, cp⟩ := hp_cop
  let : Fact (6 / orderOf y).Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({y} : Set G))
    (6 / orderOf y) (by rw [hc]; exact Nat.div_dvd_of_dvd od)
  have ho : orderOf (v : G) = 6 / orderOf y := (Subgroup.orderOf_coe v).trans hv
  have comm : Commute y (v : G) := (mem_centralizer_singleton_iff.mp v.property).symm
  let z := y * (v : G)
  have oz : orderOf z = 6 := by
    rw [show z = y * (v : G) from rfl, comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ho]),
      ho, mul_comm, Nat.div_mul_cancel od]
  have hz : zpowers z = centralizer ({y} : Set G) :=
    eq_of_le_of_card_ge
      (zpowers_le.mpr ((centralizer ({y} : Set G)).mul_mem
        (mem_centralizer_singleton_iff.mpr rfl) v.property))
      (by rw [Nat.card_zpowers, oz, hc])
  have hec : centralizer ({z} : Set G) = centralizer ({y} : Set G) := by
    refine le_antisymm ?_ (by rw [← hz]; exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
    rw [← centralizer_closure ({z} : Set G), ← zpowers_eq_closure, hz]
    exact centralizer_le (Set.singleton_subset_iff.mpr (mem_centralizer_singleton_iff.mpr rfl))
  have hmul : ∀ a : G, conjClassCard (ConjClasses.mk a) * Nat.card (centralizer ({a} : Set G)) = Nat.card G := by
    intro a
    rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer]
    simp only [Nat.card_eq_fintype_card, ConjClasses.card_carrier]
    apply Nat.div_mul_cancel
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (MulAction.stabilizer (ConjAct G) a).card_subgroup_dvd_card
  have he : conjClassCard (ConjClasses.mk y) = conjClassCard (ConjClasses.mk z) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer ({y} : Set G)))
    rw [hmul y, ← hec, hmul z]
  obtain ⟨g, hg⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp (h he))
  have hzorder := (MulAut.conj g).orderOf_eq y
  change orderOf (g * y * g⁻¹) = orderOf y at hzorder
  rw [hg, oz] at hzorder
  exact hne hzorder.symm

private lemma cent_ne_three_of_nine_dvd {G : Type} [Group G] [Fintype G]
    (h9 : 3 ^ 2 ∣ Nat.card G) (g : G) :
    Nat.card (centralizer ({g} : Set G)) ≠ 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hc
  have hbig : 9 ≤ Nat.card G := Nat.le_of_dvd (Nat.card_pos (α := G)) h9
  by_cases hg1 : g = 1
  · subst g
    have htop : centralizer ({(1 : G)} : Set G) = ⊤ := by ext; simp [mem_centralizer_singleton_iff]
    rw [htop, card_top] at hc
    omega
  have hd : orderOf g ∣ 3 := by
    have := card_dvd_of_le (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (rfl : g * g = g * g)))
    rwa [Nat.card_zpowers, hc] at this
  have ho : orderOf g = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hg1)
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) h9
    (H := zpowers g) (by rw [Nat.card_zpowers, pow_one, ho])
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK
  have hKle : K ≤ centralizer ({g} : Set G) := by
    intro t ht
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mul_comm' (⟨t, ht⟩ : K) ⟨g, hle (mem_zpowers g)⟩))
  have hle' := card_le_of_le hKle
  rw [hc, hK] at hle'
  omega

private lemma mem_dihedral_cases {G : Type} [Group G] [Fintype G]
    (P : Subgroup G) (hP : Nat.card P = 8)
    {u r z : G} (huP : u ∈ P) (hrP : r ∈ P)
    (hu2 : orderOf u = 2) (hr4 : orderOf r = 4) (hr2 : r ^ 2 = z)
    (huz : u ≠ z) {x : G} (hxP : x ∈ P) :
    x = 1 ∨ x = r ∨ x = z ∨ x = r⁻¹ ∨
    x = u ∨ x = u * r ∨ x = u * z ∨ x = u * r⁻¹ := by
  let R : Subgroup G := zpowers r
  have hRP : R ≤ P := zpowers_le.mpr hrP
  have hRcard : Nat.card R = 4 := (Nat.card_zpowers r).trans hr4
  have hu_ne1 : u ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hu2; omega
  have hu_not_R : u ∉ R := by
    intro huR
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp huR
    have hpow : r ^ (k % 4) = u := by
      have h4 : r ^ (4 : ℤ) = 1 := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, ← hr4, pow_orderOf_eq_one]
      have hdiv : 4 * (k / 4) + k % 4 = k := by omega
      calc r ^ (k % 4) = r ^ (4 * (k / 4)) * r ^ (k % 4) := by rw [zpow_mul, h4, one_zpow, one_mul]
        _ = r ^ (4 * (k / 4) + k % 4) := (zpow_add r _ _).symm
        _ = r ^ k := by rw [hdiv]
        _ = u := hk
    have hm0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hm4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    have hmod_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod_cases with h0 | h1 | h2 | h3
    · rw [h0, zpow_zero] at hpow; exact hu_ne1 hpow.symm
    · rw [h1, zpow_one] at hpow; rw [← hpow] at hu2; omega
    · rw [h2, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hr2] at hpow
      exact huz hpow.symm
    · have ho3 : orderOf (r ^ (3 : ℕ)) = 4 := by
        have := orderOf_pow (n := 3) r
        rw [hr4] at this
        simpa using this
      rw [h3, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast] at hpow
      rw [← hpow] at hu2; omega
  have hR_mem : ∀ t : G, t ∈ R → t = 1 ∨ t = r ∨ t = z ∨ t = r⁻¹ := by
    intro t ht
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp ht
    have h4 : r ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, ← hr4, pow_orderOf_eq_one]
    have hpow : r ^ (k % 4) = t := by
      have hdiv : 4 * (k / 4) + k % 4 = k := by omega
      calc r ^ (k % 4) = r ^ (4 * (k / 4)) * r ^ (k % 4) := by rw [zpow_mul, h4, one_zpow, one_mul]
        _ = r ^ (4 * (k / 4) + k % 4) := (zpow_add r _ _).symm
        _ = r ^ k := by rw [hdiv]
        _ = t := hk
    have hm0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hm4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    have hmod_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod_cases with h0 | h1 | h2 | h3
    · left; rw [h0, zpow_zero] at hpow; exact hpow.symm
    · right; left; rw [h1, zpow_one] at hpow; exact hpow.symm
    · right; right; left
      rw [h2, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hr2] at hpow
      exact hpow.symm
    · right; right; right
      rw [h3, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast] at hpow
      have hr4' : r ^ 4 = 1 := by rw [← hr4]; exact pow_orderOf_eq_one r
      have hr3 : r ^ 3 = r⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hr4'])
      rw [← hpow, hr3]
  -- R has index 2 in P, so every x in P lies in R or u * R
  let R' : Subgroup P := R.subgroupOf P
  have hR'_card : Nat.card R' = 4 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hRP).toEquiv, hRcard]
  have hR'_idx : R'.index = 2 := by
    have hmul := R'.index_mul_card
    rw [hR'_card, hP] at hmul
    omega
  have : R'.Normal := R'.normal_of_index_eq_two hR'_idx
  have hq2 : Nat.card (P ⧸ R') = 2 := hR'_idx
  let xP : P := ⟨x, hxP⟩
  let uP : P := ⟨u, huP⟩
  have huP_not : uP ∉ R' := hu_not_R
  have hcases_q : QuotientGroup.mk (s := R') xP = 1 ∨
      QuotientGroup.mk (s := R') xP = QuotientGroup.mk (s := R') uP := by
    have hu_ne : QuotientGroup.mk (s := R') uP ≠ 1 :=
      fun he => huP_not ((QuotientGroup.eq_one_iff uP).mp he)
    by_contra hneither
    push Not at hneither
    have hcard3 : ({(1 : P ⧸ R'), QuotientGroup.mk uP, QuotientGroup.mk xP} : Finset (P ⧸ R')).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [Ne.symm hneither.2]
      · simp [Ne.symm hu_ne, Ne.symm hneither.1]
    have hle := Finset.card_le_univ ({(1 : P ⧸ R'), QuotientGroup.mk uP, QuotientGroup.mk xP} : Finset (P ⧸ R'))
    rw [hcard3, ← Nat.card_eq_fintype_card, hq2] at hle
    omega
  rcases hcases_q with hxR | hxuR
  · have hxR' : x ∈ R := (QuotientGroup.eq_one_iff xP).mp hxR
    rcases hR_mem x hxR' with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · have hmem : uP⁻¹ * xP ∈ R' := (QuotientGroup.eq).mp hxuR.symm
    have hux : u⁻¹ * x ∈ R := hmem
    have hx_eq : x = u * (u⁻¹ * x) := by group
    rcases hR_mem (u⁻¹ * x) hux with h1 | h2 | h3 | h4
    · rw [h1, mul_one] at hx_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx_eq))))
    · rw [h2] at hx_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx_eq)))))
    · rw [h3] at hx_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx_eq))))))
    · rw [h4] at hx_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx_eq))))))

end H1Glue

open Subgroup ConjClasses ConjugacyClassSizes in
theorem OMA.solution :
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1.H1 := by
  intro G _ _ _ a b c _ hb hc hn h ha3 ⟨x, hx⟩
  classical
  subst ha3
  have hn' : Nat.card G = 8 * 3 ^ b * 5 ^ c := by simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hn
  have hb2 : 2 ≤ b := H1Part1.two_le_b hb hc hn' h hx
  obtain ⟨P, z, hP, hCxP, hzP, hz2, hZP, hCP, h8z, hH4, hPab⟩ := H1Part1.sylow_two_structure hn' hx
  have hodd5 : ∀ g : G, orderOf g = 5 → ¬ (2 ∣ Nat.card (centralizer ({g} : Set G))) :=
    fun g hg => H1Part1.odd_cent_of_order_five hn' h hx hg
  obtain ⟨y₀, hy₀c⟩ := H1Part1.exists_cent_six hb2 hc hn' h hx
  have hGgt6 : 6 < Nat.card G := by
    have h3 : 9 ≤ 3 ^ b := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb2
    have h5 : 5 ≤ 5 ^ c := by
      calc 5 = 5 ^ 1 := by decide
        _ ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) hc
    rw [hn']; nlinarith
  have hy₀o : orderOf y₀ = 6 := H1Glue.orderOf_six_of_cent_six h hGgt6 hy₀c
  -- Conjugate y₀ so that u = y^3 lies in P
  have hu₀o : orderOf (y₀ ^ 3) = 2 := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [hy₀o]; decide), hy₀o]
  have hp2 : IsPGroup 2 (zpowers (y₀ ^ 3)) :=
    isPGroup_iff_card_dvd_pow.mpr ⟨1, by rw [Nat.card_zpowers, hu₀o, pow_one]⟩
  obtain ⟨Q, hQ⟩ := hp2.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
  let y : G := g * y₀ * g⁻¹
  have hyo : orderOf y = 6 := by
    have := (MulAut.conj g).orderOf_eq y₀
    change orderOf (g * y₀ * g⁻¹) = orderOf y₀ at this
    exact this.trans hy₀o
  have hyc : Nat.card (centralizer ({y} : Set G)) = 6 :=
    (H1Glue.conj_centralizer_card g y₀).trans hy₀c
  let u : G := y ^ 3
  let w : G := y ^ 2
  have huP : u ∈ (P : Subgroup G) := by
    have hu_eq : u = g * y₀ ^ 3 * g⁻¹ := by
      dsimp [u, y]; rw [conj_pow]
    rw [hu_eq, ← hg]
    exact ⟨y₀ ^ 3, hQ (mem_zpowers (y₀ ^ 3)), rfl⟩
  obtain ⟨hu2, hw3, hcu, huz, hcuw_y⟩ :=
    H1Part2.cent_u_eq_twelve hb2 hc hn' h hodd5 P hP z hzP hCP hyo hyc
  obtain ⟨⟨r, hrP, hr4, hr2, hur⟩, hNP⟩ :=
    H1Part2.dihedral_sylow_and_self_norm hn' P hP z hzP hz2 hCP huP hu2 huz
  obtain ⟨N, hNN, hNidx, huN, hsplit⟩ :=
    H1Part2.index_two_subgroup_and_split hc hn' P hP z hzP hz2 u r huP hrP hu2 hr4 hr2 hur huz
  rcases hsplit with ⟨K, hKN, hKcard⟩ | ⟨hvN, hzN, hvzN⟩
  · exact H1Part2.no_normal_two_complement hb2 hc hn' h hodd5 P hP z hzP hz2 hCP h8z
      hx hyo hyc rfl hcu huP hrP hu2 hr4 hr2 hur huz K hKN hKcard
  · have : N.Normal := hNN
    have hwu : w ∈ centralizer ({u} : Set G) := by
      rw [mem_centralizer_singleton_iff]
      dsimp [u, w]
      rw [← pow_add, ← pow_add, add_comm]
    have hcuw : centralizer ({u} : Set G) ⊓ centralizer ({w} : Set G) = zpowers (u * w) := by
      rw [hcuw_y]
      have huw : u * w = y⁻¹ := by
        dsimp [u, w]
        rw [← pow_add]
        have hy6 : y ^ 6 = 1 := by rw [← hyo]; exact pow_orderOf_eq_one y
        exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hy6])
      rw [huw, zpowers_inv]
    -- Show |C_G(r)| = 4 by checking all 8 elements of P for x
    have hxP : x ∈ (P : Subgroup G) := hCxP (mem_centralizer_singleton_iff.mpr rfl)
    have huz_ne : u ≠ z := fun he => huz (he ▸ IsConj.refl z)
    have h8_cz : 8 ∣ Nat.card (centralizer ({z} : Set G)) := by
      have hzCP : z ∈ centralizer ((P : Subgroup G) : Set G) := hCP ▸ mem_zpowers z
      have hPL : (P : Subgroup G) ≤ centralizer ({z} : Set G) :=
        fun p hp => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hzCP p hp)
      have hd := card_dvd_of_le hPL
      rwa [hP] at hd
    have hcr : Nat.card (centralizer ({r} : Set G)) = 4 := by
      have hvzG : IsConj (u * r) z := by
        obtain ⟨n, hn_eq⟩ := isConj_iff.mp hvzN
        exact isConj_iff.mpr ⟨(n : G), congrArg Subtype.val hn_eq⟩
      have hru : r * u * r⁻¹ = u * z := by
        have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]))
        have hr4' : r ^ 4 = 1 := by rw [← hr4]; exact pow_orderOf_eq_one r
        have hur' : r * u = u * r⁻¹ := by
          calc r * u = u * (u⁻¹ * r * u) := by group
            _ = u * (u * r * u⁻¹) := by rw [hu_inv]
            _ = u * r⁻¹ := by rw [hur]
        calc r * u * r⁻¹ = u * r⁻¹ * r⁻¹ := by rw [hur']
          _ = u * (r ^ 2)⁻¹ := by group
          _ = u * z⁻¹ := by rw [hr2]
          _ = u * z := by
            have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hz2]))
            rw [hz_inv]
      have hrv : r * (u * r) * r⁻¹ = u * r⁻¹ := by
        have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hu2]))
        calc r * (u * r) * r⁻¹ = r * u := by group
          _ = u * (u⁻¹ * r * u) := by group
          _ = u * (u * r * u⁻¹) := by rw [hu_inv]
          _ = u * r⁻¹ := by rw [hur]
      rcases H1Glue.mem_dihedral_cases (P : Subgroup G) hP huP hrP hu2 hr4 hr2 huz_ne hxP with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have htop : centralizer ({(1 : G)} : Set G) = ⊤ := by ext; simp [mem_centralizer_singleton_iff]
        rw [htop, card_top] at hx
        omega
      · exact hx
      · rw [hx] at h8_cz; omega
      · rwa [H1Glue.cent_inv] at hx
      · rw [hcu] at hx; omega
      · have heq := H1Glue.cent_card_eq_of_isConj hvzG
        rw [hx] at heq
        rw [← heq] at h8_cz
        omega
      · have hconj : IsConj u (u * z) := isConj_iff.mpr ⟨r, hru⟩
        have heq := H1Glue.cent_card_eq_of_isConj hconj
        rw [hcu, hx] at heq
        omega
      · have hconj : IsConj (u * r) (u * r⁻¹) := isConj_iff.mpr ⟨r, hrv⟩
        have heq := H1Glue.cent_card_eq_of_isConj (hconj.symm.trans hvzG)
        rw [hx] at heq
        rw [← heq] at h8_cz
        omega
    have hno3 : ∀ g : G, Nat.card (centralizer ({g} : Set G)) ≠ 3 :=
      H1Glue.cent_ne_three_of_nine_dvd
        (hn' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 hb2) _) _)
    have hcz : Nat.card (centralizer ({z} : Set G)) = 8 :=
      H1Part3.card_cent_z_eq_eight hn' h hodd5 P hP z u r w hzP huP hrP hz2 hu2 hr4 hr2 hur
        hCP hcr hcu hw3 hwu hcuw N hNidx huN hzN
    exact H1Part3.brauer_fowler_contradiction hb2 hc hn' h hno3 P hP z u r w hzP huP hrP
      hz2 hu2 hr4 hr2 hur hCP hcu hw3 hwu hcuw N hNidx huN hvN hzN hvzN hcz
