import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Induction

-- Reduction for Erdős problem 1052. Credit: @MacChan1203.
-- Match each odd prime divisor q of 1 + 3^(2^s) to a distinct prime
-- above three dividing q+1. At minimum cardinality the resulting pairs
-- exhaust the support. A product modulo nine then produces a root
-- q = 8*3^e - 7. The two hypotheses isolate its arithmetic obstruction
-- and the remaining uniform bound with a strict support surplus.
-- The elementary source, collision, and order arguments adapt lemmas of
-- @7fff-zip in sibling reduction R1 (PR 59353).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2

-- A rigid pair of successive primes produces a divisor of this special form.
def H1 : Prop :=
  ∀ (s q e : ℕ), 12 ≤ s → q.Prime → 3 < q → q ∣ 1 + 3 ^ (2 ^ s) →
    q + 7 = 8 * 3 ^ e → False

-- In the remaining configurations a prime is left over after matching one
-- distinct successor to every root. The exponent of two pays for every vertex.
def H2 : Prop :=
  ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 12 ≤ s →
    s ∉ ({15, 19, 21} : Finset ℕ) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p →
    P.card + 1 ≤ u →
    (let Q := P.filter (fun q => q ∣ 1 + 3 ^ (2 ^ s))
     2 * Q.card < P.card ∧ ∃ f : ℕ → ℕ, Set.InjOn f (Q : Set ℕ) ∧
       Disjoint Q (Q.image f) ∧ Q.image f ⊆ P ∧
       ∀ q ∈ Q, 3 < f q ∧ f q ∣ q + 1) → s ≤ B

theorem root_order_data {s q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) :
    2 ^ (s+1) ∣ q-1 ∧ (3 : ZMod q) ^ (2 ^ (s+1)) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (3 : ZMod q) ^ (2 ^ s) = -1 := by linear_combination hz
  have hs : (3 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, hn]
    ring
  have hn1 : (3 : ZMod q) ^ (2 ^ s) ≠ 1 := by
    rw [hn]
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h2))
  have hord : orderOf (3 : ZMod q) = 2 ^ (s+1) := orderOf_eq_prime_pow hn1 hs
  have h30 : (3 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hn
    exact one_ne_zero (neg_eq_zero.mp hn.symm)
  exact ⟨hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h30), hs⟩

theorem no_smooth_root {s q a : ℕ} (hs : 4 ≤ s) (hq : q.Prime)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) (haf : q + 1 = 2 * 3 ^ a) : False := by
  have hq2 : q ≠ 2 := by omega
  obtain ⟨⟨k,hk⟩, horder⟩ := root_order_data hq hq2 hd
  have hqa := hq.two_le
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  have h32 : 32 ≤ (2:ℕ)^(s+1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ s+1 by omega)
  have hlarge : 32 ≤ q-1 := calc
    32 ≤ 2^(s+1) := h32
    _ ≤ 2^(s+1)*k := Nat.le_mul_of_pos_right _ (by omega)
    _ = q-1 := hk.symm
  have hsmooth : 3^a = 1 + 2^s*k := by
    have hx : q-1 = 2*(2^s*k) := by rw [hk, pow_succ]; ring
    omega
  have hao : a ≠ 0 := by intro h; simp [h] at haf; omega
  have hodd : Odd ((3:ℕ)^a) := (by decide : Odd (3:ℕ)).pow
  have hdiv : 2^(s+1) ∣ 3^(2*a)-1 := by
    obtain ⟨t,ht⟩ := hodd
    have hfac : 3^(2*a)-1 = (3^a-1)*(3^a+1) := by
      rw [mul_comm 2 a, pow_mul]
      simpa [mul_comm] using Nat.pow_two_sub_pow_two ((3:ℕ)^a) 1
    rw [hfac, pow_succ]
    apply mul_dvd_mul
    · use k
      omega
    · exact even_iff_two_dvd.mp (by exact ⟨t+1, by omega⟩)
  have hne : (3:ℕ)^(2*a)-1 ≠ 0 := by
    have := Nat.one_lt_pow (show 2*a ≠ 0 by omega) (by decide : 1 < (3:ℕ))
    omega
  have hval := (padicValNat_dvd_iff_le hne).mp hdiv
  have hLTE := padicValNat.pow_two_sub_one (x:=3) (by decide) (by decide)
    (show 2*a≠0 by omega) (show Even (2*a) from ⟨a, by omega⟩)
  have h4a : 2^s ∣ 4*a := by
    apply (padicValNat_dvd_iff_le (show 4*a≠0 by omega)).mpr
    rw [padicValNat.mul (by decide) hao]
    rw [padicValNat.mul (by decide) hao] at hLTE
    have h4 : padicValNat 2 4 = 2 := padicValNat.prime_pow (p:=2) 2
    have h2 : padicValNat 2 2 = 1 := padicValNat_self
    norm_num only [Nat.reduceAdd, Nat.reduceSub, h4, h2] at hLTE ⊢
    omega
  obtain ⟨j,hj⟩ := h4a
  have h8a : 8*a = 2^(s+1)*j := by
    rw [pow_succ]
    nlinarith only [hj]
  have hp : (3:ZMod q)^(8*a)=1 := by rw [h8a,pow_mul,horder,one_pow]
  have hc : (2:ZMod q) * 3^a = 1 := by
    have e : ((q:ℕ):ZMod q)+1 = 2*(3:ZMod q)^a := by
      simpa using congrArg (fun n : ℕ => (n : ZMod q)) haf
    simpa using e.symm
  have hc8 := congrArg (fun z : ZMod q => z^8) hc
  simp only [mul_pow, ← pow_mul, show a*8=8*a by omega, hp, one_pow, mul_one] at hc8
  have h255 : ((255:ℕ):ZMod q)=0 := by norm_num at hc8 ⊢; linear_combination hc8
  have hq255 := (ZMod.natCast_eq_zero_iff 255 q).mp h255
  have hqprod : q ∣ 15*17 := hq255
  rcases hq.dvd_mul.mp hqprod with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 15) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 17) h; omega

theorem required_child {s q : ℕ} (hs : 4 ≤ s) (hq : q.Prime) (hq3 : 3 < q)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) : ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q + 1 := by
  have hfour : 4 ∣ q-1 :=
    (pow_dvd_pow (2 : ℕ) (show 2 ≤ s + 1 by omega)).trans (root_order_data hq (by omega) hd).1
  obtain ⟨k, hk⟩ := hfour
  let m := (q+1)/2
  have hqm : q+1 = 2*m := by dsimp [m]; omega
  have hmOdd : ¬ 2 ∣ m := by dsimp [m]; omega
  obtain ⟨a, t, ht3, ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m)
    (by dsimp [m]; omega) 3 (by decide)
  by_contra hn
  have ht1 : t = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd hne
    have hrm : r ∣ m := ht ▸ hrt.mul_left _
    have hr2 : r ≠ 2 := by rintro rfl; exact hmOdd hrm
    have hr3 : r ≠ 3 := by rintro rfl; exact ht3 hrt
    exact hn ⟨r, hr, by have := hr.two_le; omega, hqm ▸ hrm.mul_left _⟩
  rw [ht1, mul_one] at ht
  exact no_smooth_root hs hq hd (ht ▸ hqm)

theorem mem_of_dvd_lhs {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (F) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc3 : 3 < c)
    (hd : c ∣ (F) * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  have hd' := hd.trans hdiv
  rcases (Nat.Prime.dvd_mul hc).mp hd' with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      omega
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem not_sq_dvd_lhs {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (F) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc3 : 3 < c) :
    ¬ c * c ∣ (F) * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := mem_of_dvd_lhs hP hdiv hc hc3 ((dvd_mul_right c c).trans hd)
  have hd' := hd.trans hdiv
  rw [← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd'
  have h1 : c ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd'
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      omega
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem no_collide {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (F) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {x y r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hx : x ∈ P) (hy : y ∈ P)
    (h1 : r ∣ x + 1) (h2 : r ∣ y + 1) (hne : x ≠ y) : False := by
  apply not_sq_dvd_lhs hP hdiv hr hr3
  have hsub : ({x, y} : Finset ℕ) ⊆ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]; exact hy
  have hp : (x + 1) * (y + 1) ∣ ∏ z ∈ P, (z + 1) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun z => z + 1) hsub
    rwa [Finset.prod_pair hne] at this
  exact ((mul_dvd_mul h1 h2).trans hp).mul_left _

theorem no_root_child {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (F) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {r x : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd1 : r ∣ F)
    (hx : x ∈ P) (hd2 : r ∣ x + 1) : False := by
  apply not_sq_dvd_lhs hP hdiv hr hr3
  exact mul_dvd_mul hd1 (hd2.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hx))



theorem root_prime_packing {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    (hchild : ∀ q ∈ P, q ∣ F → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q + 1) :
    let Q := P.filter (fun q => q ∣ F)
    ∃ f : ℕ → ℕ, Set.InjOn f (Q : Set ℕ) ∧ Disjoint Q (Q.image f) ∧ Q.image f ⊆ P ∧
      (∀ q ∈ Q, 3 < f q ∧ f q ∣ q + 1) ∧ 2 * Q.card ≤ P.card := by
  classical
  let Q := P.filter (fun q => q ∣ F)
  have hs {q : ℕ} (h : q ∈ Q) := (Finset.mem_filter.mp h).1
  have hd {q : ℕ} (h : q ∈ Q) := (Finset.mem_filter.mp h).2
  have hchild' (q : ℕ) (hq : q ∈ Q) := hchild q (hs hq) (hd hq)
  let f (q : ℕ) := if h : q ∈ Q then Classical.choose (hchild' q h) else 0
  have spec {q : ℕ} (hq : q ∈ Q) : (f q).Prime ∧ 3 < f q ∧ f q ∣ q + 1 := by
    simpa only [f, dif_pos hq] using Classical.choose_spec (hchild' q hq)
  have hinj : Set.InjOn f (Q : Set ℕ) := by
    intro q hq t ht heq
    by_contra hne
    exact no_collide hP hdiv (spec hq).1 (spec hq).2.1 (hs hq) (hs ht)
      (spec hq).2.2 (heq ▸ (spec ht).2.2) hne
  have hdisj : Disjoint Q (Q.image f) := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr'
    exact no_root_child hP hdiv (spec hq).1 (spec hq).2.1 (hd hr) (hs hq) (spec hq).2.2
  have hsubset : Q.image f ⊆ P := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact mem_of_dvd_lhs hP hdiv (spec hq).1 (spec hq).2.1
      (((spec hq).2.2.trans (Finset.dvd_prod_of_mem (fun x => x + 1) (hs hq))).mul_left _)
  refine ⟨f, hinj, hdisj, hsubset, fun q hq => (spec hq).2, ?_⟩
  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun q : ℕ => q ∣ F) P) hsubset)
  change (Q ∪ Q.image f).card ≤ P.card at hc
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hc
  change 2 * Q.card ≤ P.card
  omega

theorem rigid_divisors {F u v : ℕ} {P : Finset ℕ} (f : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    let Q := P.filter (fun q => q ∣ F)
    P = Q ∪ Q.image f → Disjoint Q (Q.image f) →
    (∀ q ∈ Q, 3 < f q ∧ f q ∣ q + 1) →
    ∀ q ∈ Q, (∀ z : ℕ, z.Prime → 3 < z → z ∣ q + 1 → z = f q) ∧
      (∀ z : ℕ, z.Prime → 3 < z → ¬ z ∣ f q + 1) := by
  classical
  let Q := P.filter (fun q => q ∣ F)
  change P = Q ∪ Q.image f → Disjoint Q (Q.image f) → _
  intro heq hdisj hf
  have hs {q : ℕ} (h : q ∈ Q) := (Finset.mem_filter.mp h).1
  have hd {q : ℕ} (h : q ∈ Q) := (Finset.mem_filter.mp h).2
  have img_sub : Q.image f ⊆ P := heq ▸ Finset.subset_union_right
  have child_source {x z : ℕ} (hx : x ∈ P) (hz : z.Prime) (hz3 : 3 < z)
      (hdz : z ∣ x + 1) : ∃ t ∈ Q, f t = z := by
    have hzP := mem_of_dvd_lhs hP hdiv hz hz3
      ((hdz.trans (Finset.dvd_prod_of_mem (fun y => y + 1) hx)).mul_left _)
    have hzQ : z ∉ Q := fun h => no_root_child hP hdiv hz hz3 (hd h) hx hdz
    have hzU : z ∈ Q ∪ Q.image f := heq ▸ hzP
    exact Finset.mem_image.mp ((Finset.mem_union.mp hzU).resolve_left hzQ)
  intro q hq
  constructor
  · intro z hz hz3 hdz
    obtain ⟨t, ht, rfl⟩ := child_source (hs hq) hz hz3 hdz
    have htq : t = q := by
      by_contra hne
      exact no_collide hP hdiv hz hz3 (hs ht) (hs hq) (hf t ht).2 hdz hne
    rw [htq]
  · intro z hz hz3 hdz
    have hqi : f q ∈ Q.image f := Finset.mem_image_of_mem f hq
    obtain ⟨t, ht, rfl⟩ := child_source (img_sub hqi) hz hz3 hdz
    have hne : t ≠ f q := fun h => (Finset.disjoint_left.mp hdisj (h ▸ ht)) hqi
    exact no_collide hP hdiv hz hz3 (hs ht) (img_sub hqi) (hf t ht).2 hdz hne

theorem support_two_budget {F u v : ℕ} {P : Finset ℕ} (hF : 2 ∣ F)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    P.card + 1 ≤ u := by
  have hodd (p : ℕ) (hp : p ∈ P) : Odd p :=
    (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)
  have hprod : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p + 1)
      (fun p hp => even_iff_two_dvd.mp (hodd p hp).add_one)
  have ht : 2 ^ (P.card + 1) ∣ 2 ^ u * (3 ^ v * ∏ p ∈ P, p) := by
    rw [pow_succ', ← mul_assoc]
    exact (mul_dvd_mul hF hprod).trans hdiv
  have hc : Nat.Coprime 2 (3 ^ v * ∏ p ∈ P, p) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3))
      (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.mpr (hodd p hp))
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((Nat.Coprime.pow_left _ hc).dvd_of_dvd_mul_right ht)

theorem smooth_two_three {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → 3 < p → False) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨0, 0, rfl⟩
  | prime p hp =>
    have hle : p ≤ 3 := le_of_not_gt (h p hp dvd_rfl)
    have hge := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  | mul x y hx hy =>
    obtain ⟨a, b, hx'⟩ := hx (Nat.pos_of_mul_pos_right hn) (fun p hp hd => h p hp (hd.mul_right y))
    obtain ⟨c, d, hy'⟩ := hy (Nat.pos_of_mul_pos_left hn) (fun p hp hd => h p hp (hd.mul_left x))
    exact ⟨a + c, b + d, by rw [hx', hy', pow_add, pow_add]; ac_rfl⟩

theorem smooth_two_three_one_large {n r : ℕ} (hn : 0 < n) (hr : r ∣ n)
    (hsq : ¬ r * r ∣ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → 3 < p → p = r) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b * r := by
  obtain ⟨m, rfl⟩ := hr
  obtain ⟨a, b, hab⟩ := smooth_two_three (Nat.pos_of_mul_pos_left hn) (by
    intro p hp hpm hgt
    have heq := h p hp (hpm.mul_left r) hgt
    subst p
    exact hsq (Nat.mul_dvd_mul_left r hpm))
  exact ⟨a, b, by rw [hab, Nat.mul_comm r]⟩

theorem prime_source_residue {s : ℕ} (hs : 3 ≤ s) :
    ((1 + 3 ^ (2 ^ s)) / 2) % 144 = 113 := by
  have hpow : 3 ^ (2 ^ s) % 288 = 225 := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ 2 k, pow_mul, pow_two, Nat.mul_mod, ih]
  omega

theorem rigid_root_mod_three {s q r b c d : ℕ}
    (hs : 4 ≤ s) (hq : q.Prime) (hq3 : 3 < q) (hd : q ∣ 1 + 3 ^ (2 ^ s))
    (hr3 : 3 < r) (hroot : q + 1 = 2 * 3 ^ b * r)
    (hleaf : r + 1 = 2 ^ c * 3 ^ d) : q % 3 = 2 ∧ r % 3 = 2 := by
  have hsixteen : 16 ∣ q-1 :=
    (pow_dvd_pow (2 : ℕ) (show 4 ≤ s+1 by omega)).trans (root_order_data hq (by omega) hd).1
  have hprod : (3 ^ b * r) % 8 = 1 := by
    rw [Nat.mul_assoc] at hroot
    omega
  have cpow (j : ℕ) : 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3 := by
    induction j with
    | zero => decide
    | succ b ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with ih | ih <;> rw [ih] <;> decide
  have hpower := cpow b
  have hdpos : d ≠ 0 := by
    intro hzero
    rw [hzero, pow_zero, mul_one] at hleaf
    have hc : 3 ≤ c := by
      by_contra! h
      rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with h | h | h <;> rw [h] at hleaf <;> norm_num at hleaf <;> omega
    have h8 : 8 ∣ r+1 := hleaf ▸ pow_dvd_pow 2 hc
    have hr8 : r % 8 = 7 := by omega
    rw [Nat.mul_mod, hr8] at hprod
    rcases hpower with h | h <;> rw [h] at hprod <;> omega
  have h3r : 3 ∣ r+1 := hleaf ▸ (dvd_pow_self 3 hdpos).mul_left _
  have hbpos : b ≠ 0 := by
    intro hzero
    rw [hzero, pow_zero, mul_one] at hroot
    have h3q : 3 ∣ q := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
    omega
  have h3q : 3 ∣ q+1 := hroot ▸ ((dvd_pow_self 3 hbpos).mul_left _).mul_right _
  omega

theorem special_root {s q r b c d : ℕ} (hs : 4 ≤ s) (hq : q.Prime) (hq3 : 3 < q)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) (hqmod : q % 3 = 2) (hrmod : r % 3 = 2)
    (hroot : q + 1 = 2 * 3 ^ b * r) (hleaf : r + 1 = 2 ^ c * 3 ^ d)
    (hnine : q % 9 ≠ 8) : ∃ e : ℕ, q + 7 = 8 * 3 ^ e := by
  have hsixteen : 16 ∣ q-1 :=
    (pow_dvd_pow (2 : ℕ) (show 4 ≤ s+1 by omega)).trans (root_order_data hq (by omega) hd).1
  have hb : b = 1 := by
    by_contra hn
    by_cases hzero : b = 0
    · rw [hzero, pow_zero, mul_one] at hroot
      omega
    · have h9b : 9 ∣ (3:ℕ)^b := pow_dvd_pow 3 (show 2 ≤ b by omega)
      have h9q : 9 ∣ q+1 := hroot ▸ (h9b.mul_left 2).mul_right r
      omega
  rw [hb, pow_one] at hroot
  have hr8 : r % 8 = 3 := by omega
  have hc : c = 2 := by
    have hodd : 3 ^ d % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    by_contra hn
    by_cases hhigh : 3 ≤ c
    · have h8p : 8 ∣ (2:ℕ)^c := pow_dvd_pow 2 hhigh
      have h8r : 8 ∣ r+1 := hleaf ▸ h8p.mul_right _
      omega
    · rcases (show c=0 ∨ c=1 by omega) with h | h
      · rw [h, pow_zero, one_mul] at hleaf
        omega
      · rw [h, pow_one] at hleaf
        omega
  refine ⟨d+1, ?_⟩
  rw [hc] at hleaf
  rw [pow_succ]
  omega

theorem exists_root_not_eight {s u v : ℕ} {P : Finset ℕ}
    (hs : 12 ≤ s) (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    ∃ q ∈ P.filter (fun q => q ∣ 1 + 3 ^ (2 ^ s)), q % 9 ≠ 8 := by
  classical
  let F := 1 + 3 ^ (2 ^ s)
  let G := F / 2
  let Q := P.filter (fun q => q ∣ F)
  change ∃ q ∈ Q, q % 9 ≠ 8
  have hpowodd := Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow : Odd ((3 : ℕ) ^ (2 ^ s)))
  have hFG : F = 2 * G := by dsimp [F, G]; omega
  have hres : G % 144 = 113 := prime_source_residue (by omega)
  have hodd : G % 2 = 1 := by omega
  have hmod : G % 3 = 2 := by omega
  have h9 : G % 9 = 5 := by omega
  have hG : G ≠ 0 := by omega
  have hgF : G ∣ F := hFG ▸ dvd_mul_left G 2
  have big {q : ℕ} (hq : q.Prime) (hd : q ∣ G) : 3 < q := by
    have := hq.two_le
    by_contra! bad
    obtain rfl | rfl : q = 2 ∨ q = 3 := by omega
    · omega
    · omega
  have hsquare : Squarefree G := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have hqG : q ∣ G := (dvd_mul_right q q).trans hd
    exact not_sq_dvd_lhs hP hdiv hq (big hq hqG) ((hd.trans hgF).mul_right _)
  have heq : Q = G.primeFactors := by
    ext q
    constructor
    · intro h
      obtain ⟨hqP, hqF⟩ := Finset.mem_filter.mp h
      obtain ⟨hq, h3⟩ := hP q hqP
      rw [hFG] at hqF
      refine Nat.mem_primeFactors.mpr ⟨hq, ((hq.dvd_mul).mp hqF).resolve_left ?_, hG⟩
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · intro h
      obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp h
      have hqF := hd.trans hgF
      exact Finset.mem_filter.mpr
        ⟨mem_of_dvd_lhs hP hdiv hq (big hq hd) (hqF.mul_right _), hqF⟩
  have hprod : ∏ q ∈ Q, q = G := heq ▸ Nat.prod_primeFactors_of_squarefree hsquare

  by_contra! hall
  have hmodprod : G ≡ 8 ^ Q.card [MOD 9] := by
    simpa [hprod] using (Nat.ModEq.prod (s := Q) (f := fun q : ℕ => q)
      (g := fun _ => 8) (fun q hq => show q ≡ 8 [MOD 9] from hall q hq))
  have hsign (k : ℕ) : 8 ^ k % 9 = 1 ∨ 8 ^ k % 9 = 8 := by
    induction k with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  change G % 9 = 8 ^ Q.card % 9 at hmodprod
  rcases hsign Q.card with h | h <;> omega

theorem half_smooth_shape {s q r a b : ℕ} (hs : 4 ≤ s) (hq : q.Prime) (hq3 : 3 < q)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) (hr : Odd r) (h : q+1 = 2^a * 3^b * r) :
    q+1 = 2 * 3^b * r := by
  have hfour : 4 ∣ q-1 :=
    (pow_dvd_pow (2 : ℕ) (show 2 ≤ s + 1 by omega)).trans (root_order_data hq (by omega) hd).1
  have ha : a = 1 := by
    by_cases az : a = 0
    · rw [az, pow_zero, one_mul] at h
      have hh : Odd (q+1) := h ▸ ((by decide : Odd (3:ℕ)).pow.mul hr)
      obtain ⟨k,hk⟩ := hh
      omega
    · by_contra an
      have h4 : 4 ∣ q+1 := h ▸ (((pow_dvd_pow (2:ℕ) (show 2 ≤ a by omega)).mul_right (3^b)).mul_right r)
      omega
  simpa [ha] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  classical
  rintro hspecial ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro s u v P hs he hP hdiv
  let F := 1 + 3 ^ (2 ^ s)
  let Q := P.filter (fun q => q ∣ F)
  have children : ∀ q ∈ P, q ∣ F → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q+1 :=
    fun q hq hd => required_child (by omega) (hP q hq).1 (hP q hq).2 hd
  obtain ⟨f, hinj, hdis, himg, hf, hcount⟩ := root_prime_packing hP hdiv children
  change 2*Q.card ≤ P.card at hcount
  by_cases heq : P.card = 2*Q.card
  · have hcover : P = Q ∪ Q.image f := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ P) himg)
      rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj]
      change P.card ≤ Q.card + Q.card
      omega
    have hsupp := rigid_divisors f hP hdiv hcover hdis hf
    have shape (q : ℕ) (hq : q ∈ Q) : ∃ b c d : ℕ,
        q+1 = 2 * 3^b * f q ∧ f q+1 = 2^c * 3^d ∧ q%3 = 2 ∧ f q%3 = 2 := by
      have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
      have hqF : q ∣ F := (Finset.mem_filter.mp hq).2
      have hrP : f q ∈ P := himg (Finset.mem_image_of_mem f hq)
      have hrp := (hP _ hrP).1
      have hr3 := (hP _ hrP).2
      have hd := (hf q hq).2
      have hsingle := hsupp q hq
      have hsquare : ¬ f q * f q ∣ q+1 := fun h =>
        not_sq_dvd_lhs hP hdiv hrp hr3
          ((h.trans (Finset.dvd_prod_of_mem (fun z => z+1) hqP)).mul_left _)
      obtain ⟨a,b,hfac⟩ := smooth_two_three_one_large (Nat.succ_pos _) hd hsquare
        (fun p hp hpd hp3 => hsingle.1 p hp hp3 hpd)
      obtain ⟨c,d,hleaf⟩ := smooth_two_three (Nat.succ_pos (f q))
        (fun p hp hpd hp3 => hsingle.2 p hp hp3 hpd)
      have hroot := half_smooth_shape (by omega) (hP q hqP).1 (hP q hqP).2 hqF
        (hrp.odd_of_ne_two (by omega)) hfac
      exact ⟨b,c,d,hroot,hleaf,rigid_root_mod_three (by omega) (hP q hqP).1
        (hP q hqP).2 hqF hr3 hroot hleaf⟩
    obtain ⟨q, hq, hnine⟩ := exists_root_not_eight hs hP hdiv
    change q ∈ Q at hq
    obtain ⟨b,c,d,hroot,hleaf,hqmod,hrmod⟩ := shape q hq
    have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
    have hqF : q ∣ F := (Finset.mem_filter.mp hq).2
    obtain ⟨e,hspecialForm⟩ := special_root (by omega) (hP q hqP).1 (hP q hqP).2
      hqF hqmod hrmod hroot hleaf hnine
    exact (hspecial s q e hs (hP q hqP).1 (hP q hqP).2 hqF hspecialForm).elim
  · have hF : 2 ∣ F := by
      have hodd : Odd ((3:ℕ) ^ (2 ^ s)) := (by decide : Odd (3:ℕ)).pow
      obtain ⟨k,hk⟩ := hodd
      exact ⟨k+1, by dsimp [F]; omega⟩
    have hstrict : 2 * Q.card < P.card := by omega
    exact hB s u v P hs he hP hdiv (support_two_budget hF hP hdiv)
      ⟨hstrict, f, hinj, hdis, himg, hf⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2
