import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
The exponent of two has the form 8m. We eliminate m=1 using the two-adic budget
and the exact abundance equation. Each of the 34 odd primes up to 149 is
excluded from m by an explicit divisibility certificate. The Cunningham Project
table 2+(4k) supplied candidate factors; all modular divisions and the
primality certificates below are verified in Lean. The first successor
obstructions build on desk note 190796. Finally each prime r dividing m has
its own simple prime divisor of n with multiplicative order exactly 16r for 2.
The residual families distinguish one prime divisor of m from two or more.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3
-- Credit: @CBaquero

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4


/-- A simple prime divisor supplied by the odd component of 2^a+1. -/
private def Seed (n a r q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 257 ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q ∣ 2^a+1 ∧
    orderOf (2 : ZMod q) = 16*r ∧ 16*r ∣ q-1

/-- Conditions on the exponent and its odd prime sources shared by the two residual families. -/
private def Restrictions (n a : ℕ) : Prop :=
  1208 ≤ a ∧ (∀ r, r.Prime → r ∣ a/8 → 151 ≤ r) ∧
  (∀ q, q.Prime → q ∣ 2^a+1 → q ≠ 257 → 2417 ≤ q) ∧
  (∀ r, r.Prime → r ∣ a/8 → ∃ q, Seed n a r q) ∧
  (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → (q ∣ 2^a+1 ∨ q ∣ 1+257^n.factorization 257) → 7873 ≤ q) ∧
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n → q < 7873 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 257 ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧ q ∣ p+1 ∧ 2*q ≤ p+1

/-- The odd part of the exponent has a single distinct prime factor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    let a := padicValNat 2 n
    let seed := fun r q : ℕ => q.Prime ∧ q ≠ 257 ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q ∣ 2^a+1 ∧
      orderOf (2 : ZMod q) = 16*r ∧ 16*r ∣ q-1
    (1208 ≤ a ∧ (∀ r : ℕ, r.Prime → r ∣ a/8 → 151 ≤ r) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q ≠ 257 → 2417 ≤ q) ∧
      (∀ r : ℕ, r.Prime → r ∣ a/8 → ∃ q, seed r q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → (q ∣ 2^a+1 ∨ q ∣ 1+257^n.factorization 257) → 7873 ≤ q) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n → q < 7873 →
        ∃ p : ℕ, p.Prime ∧ p ≠ 257 ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧ q ∣ p+1 ∧ 2*q ≤ p+1) →
    (∃ r : ℕ, r.Prime ∧ r ∣ padicValNat 2 n / 8 ∧
      ∀ s : ℕ, s.Prime → s ∣ padicValNat 2 n / 8 → s = r) →
    padicValNat 2 n ≤ A

/-- Two distinct odd prime factors of the exponent have distinct simple prime sources. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    let a := padicValNat 2 n
    let seed := fun r q : ℕ => q.Prime ∧ q ≠ 257 ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q ∣ 2^a+1 ∧
      orderOf (2 : ZMod q) = 16*r ∧ 16*r ∣ q-1
    (1208 ≤ a ∧ (∀ r : ℕ, r.Prime → r ∣ a/8 → 151 ≤ r) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q ≠ 257 → 2417 ≤ q) ∧
      (∀ r : ℕ, r.Prime → r ∣ a/8 → ∃ q, seed r q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → (q ∣ 2^a+1 ∨ q ∣ 1+257^n.factorization 257) → 7873 ≤ q) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n → q < 7873 →
        ∃ p : ℕ, p.Prime ∧ p ≠ 257 ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧ q ∣ p+1 ∧ 2*q ≤ p+1) →
    (∃ r s q t : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r ∣ padicValNat 2 n / 8 ∧
      s ∣ padicValNat 2 n / 8 ∧ q ≠ t ∧ seed r q ∧ seed s t) →
    padicValNat 2 n ≤ A

namespace SmallA257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_le_pow_of_card)

private def weight (p : ℕ) := (p+1).factorization 2
private def ratio (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

theorem necessary {P : Finset ℕ} {e : ℕ} (he : 2 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ 8 + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ 9 * 257 ^ e * ∏ p ∈ P, p) :
    (∑ p ∈ P, weight p) ≤ 8 ∧ (199/100 : ℚ) ≤ ∏ p ∈ P, ratio p := by
  have hpos p (hp : p ∈ P) := (hP p hp).1.pos
  have podd : Odd (∏ p ∈ P, p) := P.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide) fun p hp =>
    (hP p hp).1.odd_of_ne_two (hP p hp).2
  have kodd : Odd (257^e : ℕ) := (by decide : Odd (257:ℕ)).pow
  constructor
  · have hf := congrArg (fun t : ℕ => t.factorization 2) E
    have pp : ∏ p ∈ P, p ≠ 0 := (Finset.prod_pos hpos).ne'
    have sp : ∏ p ∈ P, (p+1) ≠ 0 := (Finset.prod_pos (fun p _ => Nat.succ_pos p)).ne'
    have kpos : 0 < (257:ℕ)^e := by positivity
    have hspos : 1 + (257:ℕ)^e ≠ 0 := by omega
    have h0 : (257 ^ e : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr kodd) (even_iff_two_dvd.mpr h))
    have h0p : (∏ p ∈ P, p).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr podd) (even_iff_two_dvd.mpr h))
    have h1 : 1 ≤ (1 + (257:ℕ)^e).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hspos (even_iff_two_dvd.mp (by
        rcases kodd with ⟨k,hk⟩; exact ⟨k+1,by omega⟩))
    simp only [Nat.factorization_mul (mul_ne_zero (by decide : 2^8+1 ≠ (0:ℕ)) hspos) sp,
      Nat.factorization_mul (by decide : 2^8+1 ≠ (0:ℕ)) hspos,
      Nat.factorization_mul (mul_ne_zero (by decide : 2^9 ≠ (0:ℕ)) kpos.ne') pp,
      Nat.factorization_mul (by decide : 2^9 ≠ (0:ℕ)) kpos.ne',
      Finsupp.add_apply, h0, h0p, Nat.factorization_prod (fun p (_ : p ∈ P) => Nat.succ_ne_zero p),
      Finsupp.finsetSum_apply] at hf
    have h9 : (2 ^ 9 : ℕ).factorization 2 = 9 := by decide +kernel
    change _ + _ + (∑ p ∈ P, weight p) = _ at hf
    omega
  · let K : ℚ := (257 : ℚ)^e
    have hK : (66049 : ℚ) ≤ K := by
      exact (show (257 : ℚ)^2 ≤ (257 : ℚ)^e from pow_le_pow_right₀ (by norm_num) he)
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : 257 * (1+K) * ∏ p ∈ P, ((p:ℚ)+1) = 512*K*∏ p ∈ P, (p:ℚ) := by
      have hc := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at hc
      exact hc
    have hratio : ∏ p ∈ P, ratio p = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      unfold ratio
      field_simp
    have hEq : 257*(1+K)*(∏ p ∈ P, ratio p) = 512*K := by
      rw [hratio]; field_simp; linarith
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 257*(1+K) by linarith) (sub_nonneg.mpr h.le)]

private def admissible (S : Finset ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ weight q + ∑ p ∈ S, weight p ≤ 8 ∧
    ∀ c ∈ Finset.range q, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ q+1 →
      c ∈ S ∧ ¬ c*c ∣ q+1 ∧ ∀ p ∈ S, ¬ c ∣ p+1

private instance (S : Finset ℕ) (q : ℕ) : Decidable (admissible S q) := by
  unfold admissible
  infer_instance

theorem smallNext {P S : Finset ℕ} {b k : ℕ} (hs : S ⊆ P)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hw : (∑ p ∈ P, weight p) ≤ 8)
    (hr : (199/100 : ℚ) ≤ ∏ p ∈ P, ratio p)
    (hcost : (∑ p ∈ S, weight p) + k = 8) (hb : 0 < b)
    (cut : (∏ p ∈ S, ratio p) * (ratio b)^k < 199/100) :
    ∃ q ∈ P, q ∉ S ∧ q < b ∧ (∀ p ∈ P, p < q → p ∈ S) := by
  classical
  let T := P \ S
  have ht : ∀ p ∈ T, p ∈ P := fun _ h => (Finset.mem_sdiff.mp h).1
  have hcard : T.card ≤ k := by
    have h1 : T.card ≤ ∑ p ∈ T, weight p := by
      calc T.card = ∑ _p ∈ T, 1 := by simp
           _ ≤ _ := Finset.sum_le_sum (fun p h => by
             obtain ⟨v,hv⟩ := (hp p (ht p h)).1.odd_of_ne_two (hp p (ht p h)).2
             exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) ⟨v+1,by omega⟩)
    have heq := Finset.sum_sdiff hs (f := weight)
    change (∑ p ∈ T, weight p) + _ = _ at heq
    omega
  have hex : ∃ p ∈ T, p < b := by
    by_contra! h
    have htprod : (∏ p ∈ T, ratio p) ≤ (ratio b)^k := by
      apply prod_le_pow_of_card (c := ratio b) (by unfold ratio; linarith [show (0:ℚ) ≤ 1 / (b:ℚ) by positivity]) _ hcard
      intro p hmem
      have hle : (b:ℚ) ≤ p := by exact_mod_cast h p hmem
      have hbp : (0:ℚ) < b := by exact_mod_cast hb
      unfold ratio
      exact ⟨by positivity, by gcongr⟩
    have hmul := Finset.prod_sdiff hs (f := ratio)
    have hs0 : 0 ≤ ∏ p ∈ S, ratio p := Finset.prod_nonneg fun p _ => by unfold ratio; positivity
    change (∏ p ∈ T, ratio p) * _ = _ at hmul
    linarith [mul_le_mul_of_nonneg_right htprod hs0]
  obtain ⟨t,htT,htb⟩ := hex
  let q := T.min' ⟨t,htT⟩
  have hqT : q ∈ T := Finset.min'_mem _ _
  refine ⟨q,ht _ hqT,(Finset.mem_sdiff.mp hqT).2,(Finset.min'_le _ _ htT).trans_lt htb,?_⟩
  intro p hpP hpq
  by_contra ha
  exact hpq.not_ge (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hpP,ha⟩))

private def Prefix (S P : Finset ℕ) (lo : ℕ) : Prop :=
  S ⊆ P ∧ ∀ p ∈ P, p ≤ lo → p ∈ S

private structure Data (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  budget : (∑ p ∈ P, weight p) ≤ 8
  abundant : (199/100 : ℚ) ≤ ∏ p ∈ P, ratio p
  child : ∀ c p, c.Prime → c ≠ 2 → c ≠ 257 → p ∈ P → c ∣ p+1 → c ∈ P
  square : ∀ c p, c.Prime → c ≠ 2 → c ≠ 257 → p ∈ P → ¬ c*c ∣ p+1
  unique : ∀ c p r, c.Prime → c ≠ 2 → c ≠ 257 → p ∈ P → r ∈ P →
    c ∣ p+1 → c ∣ r+1 → p=r

theorem advance {P S : Finset ℕ} {lo b k : ℕ} (D : Data P) (h : Prefix S P lo)
    (hcost : (∑ p ∈ S, weight p) + k = 8) (hb : 0 < b)
    (cut : (∏ p ∈ S, ratio p) * (ratio b)^k < 199/100) :
    ∃ q : Fin b, lo < q.val ∧ admissible S q.val ∧ Prefix (insert q.val S) P q.val := by
  obtain ⟨q,hq,hnew,hqb,least⟩ := smallNext h.1 D.primes D.budget D.abundant hcost hb cut
  have hs : insert q S ⊆ P := Finset.insert_subset hq h.1
  have h₈ := (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := weight) (fun _ _ _ => Nat.zero_le _)).trans D.budget
  rw [Finset.sum_insert hnew] at h₈
  refine ⟨⟨q,hqb⟩,lt_of_not_ge (fun hle => hnew (h.2 q hq hle)),
    ⟨(D.primes q hq).1,(D.primes q hq).2,h₈,?_⟩,hs,?_⟩
  · intro c hc cp c2 cz hd
    exact ⟨least c (D.child c q cp c2 cz hq hd) (Finset.mem_range.mp hc),
      D.square c q cp c2 cz hq,fun p hp hd' =>
      hnew ((D.unique c q p cp c2 cz hq (h.1 hp) hd hd').symm ▸ hp)⟩
  · intro p hp hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Finset.mem_insert_of_mem (least p hp hlt)
    · exact Finset.mem_insert_self _ _
-- BEGIN finite branches

private theorem prefix_3_5_7_13 {P : Finset ℕ} (D : Data P) (H : Prefix ({13,7,5,3}) P 13) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 95) (k := 1) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 95, 13 < i.val → admissible ({13,7,5,3}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefix_3_5_7_19 {P : Finset ℕ} (D : Data P) (H : Prefix ({19,7,5,3}) P 19) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 20) (k := 0) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 20, 19 < i.val → admissible ({19,7,5,3}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefix_3_5_7 {P : Finset ℕ} (D : Data P) (H : Prefix ({7,5,3}) P 7) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 24) (k := 2) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 24, 7 < i.val → admissible ({7,5,3}) i.val → i.val ∈ ({13,19} : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h
  · rw [h] at hn
    exact prefix_3_5_7_13 D hn
  · rw [h] at hn
    exact prefix_3_5_7_19 D hn

private theorem prefix_3_5_19 {P : Finset ℕ} (D : Data P) (H : Prefix ({19,5,3}) P 19) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 20) (k := 3) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 20, 19 < i.val → admissible ({19,5,3}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefix_3_5 {P : Finset ℕ} (D : Data P) (H : Prefix ({5,3}) P 5) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 23) (k := 5) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 23, 5 < i.val → admissible ({5,3}) i.val → i.val ∈ ({7,19} : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h
  · rw [h] at hn
    exact prefix_3_5_7 D hn
  · rw [h] at hn
    exact prefix_3_5_19 D hn

private theorem prefix_3_7 {P : Finset ℕ} (D : Data P) (H : Prefix ({7,3}) P 7) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 11) (k := 3) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 11, 7 < i.val → admissible ({7,3}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefix_3_11 {P : Finset ℕ} (D : Data P) (H : Prefix ({11,3}) P 11) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 13) (k := 4) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 13, 11 < i.val → admissible ({11,3}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefix_3 {P : Finset ℕ} (D : Data P) (H : Prefix ({3}) P 3) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 15) (k := 6) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 15, 3 < i.val → admissible ({3}) i.val → i.val ∈ ({5,7,11} : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h
  · rw [h] at hn
    exact prefix_3_5 D hn
  · rw [h] at hn
    exact prefix_3_7 D hn
  · rw [h] at hn
    exact prefix_3_11 D hn

private theorem prefix_7 {P : Finset ℕ} (D : Data P) (H : Prefix ({7}) P 7) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 9) (k := 5) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 9, 7 < i.val → admissible ({7}) i.val → i.val ∈ (∅ : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  exact (Finset.notMem_empty _ hq)

private theorem prefixEmpty {P : Finset ℕ} (D : Data P) (H : Prefix (∅) P 0) : False := by
  obtain ⟨q,hl,ha,hn⟩ := advance (b := 12) (k := 8) D H (by decide +kernel) (by decide) (by decide +kernel)
  have table : ∀ i : Fin 12, 0 < i.val → admissible (∅) i.val → i.val ∈ ({3,7} : Finset ℕ) := by decide +kernel
  have hq := table q hl ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h
  · rw [h] at hn
    exact prefix_3 D hn
  · rw [h] at hn
    exact prefix_7 D hn

theorem noEight {P : Finset ℕ} {e : ℕ} (he : 2 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ 8 + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ 9 * 257 ^ e * ∏ p ∈ P, p) : False := by
  have core : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := by
    intro c hp hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hP core E
  obtain ⟨w,r⟩ := necessary he hP E
  apply prefixEmpty (P := P) ⟨hP,w,r,fun c p hc c2 cz => child c hc c2 (by simpa using cz) p,
    fun c p hc c2 cz => square c hc c2 (by simpa using cz) p,
    fun c p t hc c2 cz hp ht => unique c hc c2 (by simpa using cz) p hp t ht⟩
  refine ⟨Finset.empty_subset _, fun p hp hl => ?_⟩
  exact False.elim (by have := (hP p hp).1.two_le; omega)

end SmallA257

namespace Divisor257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
-- Binary modular exponentiation and the Lucas certificate follow mse-4756846.R1.
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_4278255361 : Nat.Prime 4278255361 := by
  refine prime_from_factors 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_2139127681 : Nat.Prime 2139127681 := by
  refine prime_from_factors 2139127681 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_10589741 : Nat.Prime 10589741 := by
  refine prime_from_factors 10589741 2 [2, 2, 5, 7, 75641] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_22253377 : Nat.Prime 22253377 := by
  refine prime_from_factors 22253377 5 [2, 2, 2, 2, 2, 2, 3, 115903] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  refine prime_from_factors 78919881726271091143763623681 47 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_22253377

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  refine prime_from_factors 39459940863135545571881811841 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_22253377

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  refine prime_from_factors 19729970431567772785940905921 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_22253377

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  refine prime_from_factors 9864985215783886392970452961 22 [2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_22253377

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_43717618369 : Nat.Prime 43717618369 := by
  refine prime_from_factors 43717618369 7 [2, 2, 2, 2, 2, 2, 3, 3, 23, 3299941] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_12239719573537 : Nat.Prime 12239719573537 := by
  refine prime_from_factors 12239719573537 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13, 41, 140627] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_231388057 : Nat.Prime 231388057 := by
  refine prime_from_factors 231388057 5 [2, 2, 2, 3, 3, 3, 1071241] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine prime_from_factors 25342605037666235678081 3 [2, 2, 2, 2, 2, 2, 2, 5, 59, 69439, 41771, 231388057] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_231388057

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_14254355329 : Nat.Prime 14254355329 := by
  refine prime_from_factors 14254355329 13 [2, 2, 2, 2, 2, 2, 2, 3, 71, 522827] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_31722973 : Nat.Prime 31722973 := by
  refine prime_from_factors 31722973 5 [2, 2, 3, 2643581] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine prime_from_factors 32871186029052837857 3 [2, 2, 2, 2, 2, 13, 73, 163, 209333, 31722973] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_31722973

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_286297736737 : Nat.Prime 286297736737 := by
  refine prime_from_factors 286297736737 7 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_11011451413 : Nat.Prime 11011451413 := by
  refine prime_from_factors 11011451413 11 [2, 2, 3, 13, 17, 17, 244243] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_15751691 : Nat.Prime 15751691 := by
  refine prime_from_factors 15751691 2 [2, 5, 17, 92657] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine prime_from_factors 3508428556083287152033 5 [2, 2, 2, 2, 2, 3, 71, 83, 151, 2607359, 15751691] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_15751691

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_12062621 : Nat.Prime 12062621 := by
  refine prime_from_factors 12062621 2 [2, 2, 5, 603131] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_59170049 : Nat.Prime 59170049 := by
  refine prime_from_factors 59170049 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 53, 89] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_33137243899 : Nat.Prime 33137243899 := by
  refine prime_from_factors 33137243899 2 [2, 3, 11, 113, 4443181] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine prime_from_factors 17547835073985096343806660481 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 109, 881, 2687, 356299, 33137243899] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_33137243899

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_131101681409 : Nat.Prime 131101681409 := by
  refine prime_from_factors 131101681409 3 [2, 2, 2, 2, 2, 2, 2, 2, 127, 4032409] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_457024161409 : Nat.Prime 457024161409 := by
  refine prime_from_factors 457024161409 11 [2, 2, 2, 2, 2, 2, 2, 3, 19, 137, 457229] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_17504303 : Nat.Prime 17504303 := by
  refine prime_from_factors 17504303 5 [2, 229, 38219] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_934309676929 : Nat.Prime 934309676929 := by
  refine prime_from_factors 934309676929 11 [2, 2, 2, 2, 2, 2, 2, 3, 139, 17504303] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_17504303

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_286314449 : Nat.Prime 286314449 := by
  refine prime_from_factors 286314449 3 [2, 2, 2, 2, 7, 7, 7, 7, 29, 257] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_17599749180031 : Nat.Prime 17599749180031 := by
  refine prime_from_factors 17599749180031 3 [2, 3, 3, 5, 683, 286314449] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_286314449

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  refine prime_from_factors 255373980342366346612993 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_17599749180031

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  refine prime_from_factors 127686990171183173306497 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_17599749180031

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_222830857 : Nat.Prime 222830857 := by
  refine prime_from_factors 222830857 5 [2, 2, 2, 3, 3, 3094873] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_13369851421 : Nat.Prime 13369851421 := by
  refine prime_from_factors 13369851421 6 [2, 2, 3, 5, 222830857] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_222830857

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_1443943953469 : Nat.Prime 1443943953469 := by
  refine prime_from_factors 1443943953469 2 [2, 2, 3, 3, 3, 13369851421] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_13369851421

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_11060896584475326863 : Nat.Prime 11060896584475326863 := by
  refine prime_from_factors 11060896584475326863 5 [2, 7, 13, 42089, 1443943953469] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_1443943953469

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_4911038083507045127173 : Nat.Prime 4911038083507045127173 := by
  refine prime_from_factors 4911038083507045127173 2 [2, 2, 3, 37, 11060896584475326863] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_11060896584475326863

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_10272247 : Nat.Prime 10272247 := by
  refine prime_from_factors 10272247 3 [2, 3, 83, 20627] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_41088989 : Nat.Prime 41088989 := by
  refine prime_from_factors 41088989 2 [2, 2, 10272247] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact checked_10272247

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_23913791599 : Nat.Prime 23913791599 := by
  refine prime_from_factors 23913791599 3 [2, 3, 97, 41088989] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact checked_41088989

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_30003977429 : Nat.Prime 30003977429 := by
  refine prime_from_factors 30003977429 2 [2, 2, 107, 1051, 66701] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_11795239 : Nat.Prime 11795239 := by
  refine prime_from_factors 11795239 6 [2, 3, 3, 7, 13, 19, 379] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_39654649898881 : Nat.Prime 39654649898881 := by
  refine prime_from_factors 39654649898881 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_11795239

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine prime_from_factors 406910649418155548474076559 3 [2, 3, 3, 19, 30003977429, 39654649898881] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_30003977429
  · exact checked_39654649898881

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine prime_from_factors 1035817877926014488587133818491976759389034764353 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_23913791599
  · exact checked_406910649418155548474076559

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_29039512946627 : Nat.Prime 29039512946627 := by
  refine prime_from_factors 29039512946627 2 [2, 7, 13, 13, 7043, 1742677] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_132025508897 : Nat.Prime 132025508897 := by
  refine prime_from_factors 132025508897 3 [2, 2, 2, 2, 2, 43, 1187, 80833] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine prime_from_factors 34905874893880942231853 2 [2, 2, 11, 13, 22739, 20327, 132025508897] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_132025508897

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine prime_from_factors 981624360245576690649742817048370330199387 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_29039512946627
  · exact checked_34905874893880942231853

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine prime_from_factors 151170151477818810360060393825449030850705599 11 [2, 7, 11, 981624360245576690649742817048370330199387] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact checked_981624360245576690649742817048370330199387

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine prime_from_factors 172636312987669081431188969748662793231505794059 2 [2, 571, 151170151477818810360060393825449030850705599] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact checked_151170151477818810360060393825449030850705599

private structure Sources (P : Finset ℕ) (a : ℕ) : Prop where
  seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → q ∈ P
  child : ∀ q p, q.Prime → q ≠ 2 → q ≠ 257 → p ∈ P → q ∣ p+1 → q ∈ P
  square : ∀ q p, q.Prime → q ≠ 2 → q ≠ 257 → p ∈ P → ¬q*q ∣ p+1
  unique : ∀ q p r, q.Prime → q ≠ 2 → q ≠ 257 → p ∈ P → r ∈ P → q ∣ p+1 → q ∣ r+1 → p=r
  disjoint : ∀ q p, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → p ∈ P → ¬q ∣ p+1

private theorem liftSeed {a d q : ℕ} (h : a % (2*d) = d) (hd : q ∣ 2^d+1) : q ∣ 2^a+1 := by
  apply hd.trans
  simpa [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) h)

private theorem exclude_3 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 3 ∣ a / 8) : False := by
  have hm : a % (2*24) = 24 := by omega
  have s97 : 97 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h97 := D.seed 97 (by norm_num) (by decide) (by decide) s97
  exact D.square 7 97 (by norm_num) (by decide) (by decide) h97 (by decide)

private theorem exclude_5 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 5 ∣ a / 8) : False := by
  have hm : a % (2*40) = 40 := by omega
  have s4278255361 : 4278255361 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h4278255361 := D.seed 4278255361 checked_4278255361 (by decide) (by decide) s4278255361
  have h2139127681 := D.child 2139127681 4278255361 checked_2139127681 (by decide) (by decide) h4278255361 (by decide)
  have h10589741 := D.child 10589741 2139127681 checked_10589741 (by decide) (by decide) h2139127681 (by decide)
  exact D.square 3 10589741 (by norm_num) (by decide) (by decide) h10589741 (by decide)

private theorem exclude_7 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 7 ∣ a / 8) : False := by
  have hm : a % (2*56) = 56 := by omega
  have s5153 : 5153 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h5153 := D.seed 5153 (by norm_num) (by decide) (by decide) s5153
  have h859 := D.child 859 5153 (by norm_num) (by decide) (by decide) h5153 (by decide)
  have h5 := D.child 5 859 (by norm_num) (by decide) (by decide) h859 (by decide)
  exact (by decide : 5153 ≠ 5) (D.unique 3 5153 5 (by norm_num) (by decide) (by decide) h5153 h5 (by decide) (by decide))

private theorem exclude_11 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 11 ∣ a / 8) : False := by
  have hm : a % (2*88) = 88 := by omega
  have s229153 : 229153 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h229153 := D.seed 229153 (by norm_num) (by decide) (by decide) s229153
  have h114577 := D.child 114577 229153 (by norm_num) (by decide) (by decide) h229153 (by decide)
  have h971 := D.child 971 114577 (by norm_num) (by decide) (by decide) h114577 (by decide)
  exact D.square 3 971 (by norm_num) (by decide) (by decide) h971 (by decide)

private theorem exclude_13 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 13 ∣ a / 8) : False := by
  have hm : a % (2*104) = 104 := by omega
  have s78919881726271091143763623681 : 78919881726271091143763623681 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h78919881726271091143763623681 := D.seed 78919881726271091143763623681 checked_78919881726271091143763623681 (by decide) (by decide) s78919881726271091143763623681
  have h39459940863135545571881811841 := D.child 39459940863135545571881811841 78919881726271091143763623681 checked_39459940863135545571881811841 (by decide) (by decide) h78919881726271091143763623681 (by decide)
  have h19729970431567772785940905921 := D.child 19729970431567772785940905921 39459940863135545571881811841 checked_19729970431567772785940905921 (by decide) (by decide) h39459940863135545571881811841 (by decide)
  have h9864985215783886392970452961 := D.child 9864985215783886392970452961 19729970431567772785940905921 checked_9864985215783886392970452961 (by decide) (by decide) h19729970431567772785940905921 (by decide)
  have h18457 := D.child 18457 9864985215783886392970452961 (by norm_num) (by decide) (by decide) h9864985215783886392970452961 (by decide)
  exact (by decide : 9864985215783886392970452961 ≠ 18457) (D.unique 11 9864985215783886392970452961 18457 (by norm_num) (by decide) (by decide) h9864985215783886392970452961 h18457 (by decide) (by decide))

private theorem exclude_17 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 17 ∣ a / 8) : False := by
  have hm : a % (2*136) = 136 := by omega
  have s383521 : 383521 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h383521 := D.seed 383521 (by norm_num) (by decide) (by decide) s383521
  have h1697 := D.child 1697 383521 (by norm_num) (by decide) (by decide) h383521 (by decide)
  have h113 := D.child 113 383521 (by norm_num) (by decide) (by decide) h383521 (by decide)
  exact (by decide : 1697 ≠ 113) (D.unique 3 1697 113 (by norm_num) (by decide) (by decide) h1697 h113 (by decide) (by decide))

private theorem exclude_19 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 19 ∣ a / 8) : False := by
  have hm : a % (2*152) = 152 := by omega
  have s27361 : 27361 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h27361 := D.seed 27361 (by norm_num) (by decide) (by decide) s27361
  have h13681 := D.child 13681 27361 (by norm_num) (by decide) (by decide) h27361 (by decide)
  have h6841 := D.child 6841 13681 (by norm_num) (by decide) (by decide) h13681 (by decide)
  have h11 := D.child 11 6841 (by norm_num) (by decide) (by decide) h6841 (by decide)
  have h311 := D.child 311 6841 (by norm_num) (by decide) (by decide) h6841 (by decide)
  exact (by decide : 11 ≠ 311) (D.unique 3 11 311 (by norm_num) (by decide) (by decide) h11 h311 (by decide) (by decide))

private theorem exclude_23 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 23 ∣ a / 8) : False := by
  have hm : a % (2*184) = 184 := by omega
  have s43717618369 : 43717618369 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h43717618369 := D.seed 43717618369 checked_43717618369 (by decide) (by decide) s43717618369
  have h17 := D.child 17 43717618369 (by norm_num) (by decide) (by decide) h43717618369 (by decide)
  exact D.square 3 17 (by norm_num) (by decide) (by decide) h17 (by decide)

private theorem exclude_29 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 29 ∣ a / 8) : False := by
  have hm : a % (2*232) = 232 := by omega
  have s929 : 929 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h929 := D.seed 929 (by norm_num) (by decide) (by decide) s929
  have h5 := D.child 5 929 (by norm_num) (by decide) (by decide) h929 (by decide)
  exact (by decide : 929 ≠ 5) (D.unique 3 929 5 (by norm_num) (by decide) (by decide) h929 h5 (by decide) (by decide))

private theorem exclude_31 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 31 ∣ a / 8) : False := by
  have hm : a % (2*248) = 248 := by omega
  have s8929 : 8929 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h8929 := D.seed 8929 (by norm_num) (by decide) (by decide) s8929
  have h19 := D.child 19 8929 (by norm_num) (by decide) (by decide) h8929 (by decide)
  exact (by decide : 8929 ≠ 19) (D.unique 5 8929 19 (by norm_num) (by decide) (by decide) h8929 h19 (by decide) (by decide))

private theorem exclude_37 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 37 ∣ a / 8) : False := by
  have hm : a % (2*296) = 296 := by omega
  have s80513 : 80513 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h80513 := D.seed 80513 (by norm_num) (by decide) (by decide) s80513
  exact D.square 3 80513 (by norm_num) (by decide) (by decide) h80513 (by decide)

private theorem exclude_41 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 41 ∣ a / 8) : False := by
  have hm : a % (2*328) = 328 := by omega
  have s12239719573537 : 12239719573537 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h12239719573537 := D.seed 12239719573537 checked_12239719573537 (by decide) (by decide) s12239719573537
  have h283 := D.child 283 12239719573537 (by norm_num) (by decide) (by decide) h12239719573537 (by decide)
  have h71 := D.child 71 283 (by norm_num) (by decide) (by decide) h283 (by decide)
  exact D.square 3 71 (by norm_num) (by decide) (by decide) h71 (by decide)

private theorem exclude_43 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 43 ∣ a / 8) : False := by
  have hm : a % (2*344) = 344 := by omega
  have s4129 : 4129 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h4129 := D.seed 4129 (by norm_num) (by decide) (by decide) s4129
  have h59 := D.child 59 4129 (by norm_num) (by decide) (by decide) h4129 (by decide)
  exact (by decide : 4129 ≠ 59) (D.unique 5 4129 59 (by norm_num) (by decide) (by decide) h4129 h59 (by decide) (by decide))

private theorem exclude_47 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 47 ∣ a / 8) : False := by
  have hm : a % (2*376) = 376 := by omega
  have s3853249 : 3853249 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h3853249 := D.seed 3853249 (by norm_num) (by decide) (by decide) s3853249
  exact D.square 5 3853249 (by norm_num) (by decide) (by decide) h3853249 (by decide)

private theorem exclude_53 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 53 ∣ a / 8) : False := by
  have hm : a % (2*424) = 424 := by omega
  have s1697 : 1697 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h1697 := D.seed 1697 (by norm_num) (by decide) (by decide) s1697
  have h283 := D.child 283 1697 (by norm_num) (by decide) (by decide) h1697 (by decide)
  have h71 := D.child 71 283 (by norm_num) (by decide) (by decide) h283 (by decide)
  exact (by decide : 1697 ≠ 71) (D.unique 3 1697 71 (by norm_num) (by decide) (by decide) h1697 h71 (by decide) (by decide))

private theorem exclude_59 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 59 ∣ a / 8) : False := by
  have hm : a % (2*472) = 472 := by omega
  have s25342605037666235678081 : 25342605037666235678081 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h25342605037666235678081 := D.seed 25342605037666235678081 checked_25342605037666235678081 (by decide) (by decide) s25342605037666235678081
  have h29 := D.child 29 25342605037666235678081 (by norm_num) (by decide) (by decide) h25342605037666235678081 (by decide)
  exact (by decide : 25342605037666235678081 ≠ 29) (D.unique 3 25342605037666235678081 29 (by norm_num) (by decide) (by decide) h25342605037666235678081 h29 (by decide) (by decide))

private theorem exclude_61 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 61 ∣ a / 8) : False := by
  have hm : a % (2*488) = 488 := by omega
  have s1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h1035817877926014488587133818491976759389034764353 := D.seed 1035817877926014488587133818491976759389034764353 checked_1035817877926014488587133818491976759389034764353 (by decide) (by decide) s1035817877926014488587133818491976759389034764353
  have h172636312987669081431188969748662793231505794059 := D.child 172636312987669081431188969748662793231505794059 1035817877926014488587133818491976759389034764353 checked_172636312987669081431188969748662793231505794059 (by decide) (by decide) h1035817877926014488587133818491976759389034764353 (by decide)
  exact (by decide : 1035817877926014488587133818491976759389034764353 ≠ 172636312987669081431188969748662793231505794059) (D.unique 3 1035817877926014488587133818491976759389034764353 172636312987669081431188969748662793231505794059 (by norm_num) (by decide) (by decide) h1035817877926014488587133818491976759389034764353 h172636312987669081431188969748662793231505794059 (by decide) (by decide))

private theorem exclude_67 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 67 ∣ a / 8) : False := by
  have hm : a % (2*536) = 536 := by omega
  have s4289 : 4289 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h4289 := D.seed 4289 (by norm_num) (by decide) (by decide) s4289
  have h5 := D.child 5 4289 (by norm_num) (by decide) (by decide) h4289 (by decide)
  exact (by decide : 4289 ≠ 5) (D.unique 3 4289 5 (by norm_num) (by decide) (by decide) h4289 h5 (by decide) (by decide))

private theorem exclude_71 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 71 ∣ a / 8) : False := by
  have hm : a % (2*568) = 568 := by omega
  have s14254355329 : 14254355329 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h14254355329 := D.seed 14254355329 checked_14254355329 (by decide) (by decide) s14254355329
  have h179 := D.child 179 14254355329 (by norm_num) (by decide) (by decide) h14254355329 (by decide)
  exact (by decide : 14254355329 ≠ 179) (D.unique 5 14254355329 179 (by norm_num) (by decide) (by decide) h14254355329 h179 (by decide) (by decide))

private theorem exclude_73 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 73 ∣ a / 8) : False := by
  have hm : a % (2*584) = 584 := by omega
  have s32871186029052837857 : 32871186029052837857 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h32871186029052837857 := D.seed 32871186029052837857 checked_32871186029052837857 (by decide) (by decide) s32871186029052837857
  have h126923 := D.child 126923 32871186029052837857 (by norm_num) (by decide) (by decide) h32871186029052837857 (by decide)
  exact (by decide : 32871186029052837857 ≠ 126923) (D.unique 3 32871186029052837857 126923 (by norm_num) (by decide) (by decide) h32871186029052837857 h126923 (by decide) (by decide))

private theorem exclude_79 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 79 ∣ a / 8) : False := by
  have hm : a % (2*632) = 632 := by omega
  have s286297736737 : 286297736737 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h286297736737 := D.seed 286297736737 checked_286297736737 (by decide) (by decide) s286297736737
  have h11011451413 := D.child 11011451413 286297736737 checked_11011451413 (by decide) (by decide) h286297736737 (by decide)
  have h59113 := D.child 59113 11011451413 (by norm_num) (by decide) (by decide) h11011451413 (by decide)
  have h2687 := D.child 2687 59113 (by norm_num) (by decide) (by decide) h59113 (by decide)
  have h11 := D.child 11 59113 (by norm_num) (by decide) (by decide) h59113 (by decide)
  exact (by decide : 2687 ≠ 11) (D.unique 3 2687 11 (by norm_num) (by decide) (by decide) h2687 h11 (by decide) (by decide))

private theorem exclude_83 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 83 ∣ a / 8) : False := by
  have hm : a % (2*664) = 664 := by omega
  have s3508428556083287152033 : 3508428556083287152033 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h3508428556083287152033 := D.seed 3508428556083287152033 checked_3508428556083287152033 (by decide) (by decide) s3508428556083287152033
  have h12062621 := D.child 12062621 3508428556083287152033 checked_12062621 (by decide) (by decide) h3508428556083287152033 (by decide)
  have h11 := D.child 11 12062621 (by norm_num) (by decide) (by decide) h12062621 (by decide)
  exact (by decide : 12062621 ≠ 11) (D.unique 3 12062621 11 (by norm_num) (by decide) (by decide) h12062621 h11 (by decide) (by decide))

private theorem exclude_89 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 89 ∣ a / 8) : False := by
  have hm : a % (2*712) = 712 := by omega
  have s59170049 : 59170049 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h59170049 := D.seed 59170049 checked_59170049 (by decide) (by decide) s59170049
  exact D.square 3 59170049 (by norm_num) (by decide) (by decide) h59170049 (by decide)

private theorem exclude_97 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 97 ∣ a / 8) : False := by
  have hm : a % (2*776) = 776 := by omega
  have s782209 : 782209 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h782209 := D.seed 782209 (by norm_num) (by decide) (by decide) s782209
  have h11 := D.child 11 782209 (by norm_num) (by decide) (by decide) h782209 (by decide)
  have h5 := D.child 5 782209 (by norm_num) (by decide) (by decide) h782209 (by decide)
  exact (by decide : 11 ≠ 5) (D.unique 3 11 5 (by norm_num) (by decide) (by decide) h11 h5 (by decide) (by decide))

private theorem exclude_101 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 101 ∣ a / 8) : False := by
  have hm : a % (2*808) = 808 := by omega
  have s203617 : 203617 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h203617 := D.seed 203617 (by norm_num) (by decide) (by decide) s203617
  have h1669 := D.child 1669 203617 (by norm_num) (by decide) (by decide) h203617 (by decide)
  have h167 := D.child 167 1669 (by norm_num) (by decide) (by decide) h1669 (by decide)
  have h5 := D.child 5 1669 (by norm_num) (by decide) (by decide) h1669 (by decide)
  exact (by decide : 167 ≠ 5) (D.unique 3 167 5 (by norm_num) (by decide) (by decide) h167 h5 (by decide) (by decide))

private theorem exclude_103 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 103 ∣ a / 8) : False := by
  have hm : a % (2*824) = 824 := by omega
  have s19777 : 19777 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h19777 := D.seed 19777 (by norm_num) (by decide) (by decide) s19777
  have h29 := D.child 29 19777 (by norm_num) (by decide) (by decide) h19777 (by decide)
  have h11 := D.child 11 19777 (by norm_num) (by decide) (by decide) h19777 (by decide)
  exact (by decide : 29 ≠ 11) (D.unique 3 29 11 (by norm_num) (by decide) (by decide) h29 h11 (by decide) (by decide))

private theorem exclude_107 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 107 ∣ a / 8) : False := by
  have hm : a % (2*856) = 856 := by omega
  have s1489441 : 1489441 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h1489441 := D.seed 1489441 (by norm_num) (by decide) (by decide) s1489441
  have h744721 := D.child 744721 1489441 (by norm_num) (by decide) (by decide) h1489441 (by decide)
  have h33851 := D.child 33851 744721 (by norm_num) (by decide) (by decide) h744721 (by decide)
  have h11 := D.child 11 744721 (by norm_num) (by decide) (by decide) h744721 (by decide)
  exact (by decide : 33851 ≠ 11) (D.unique 3 33851 11 (by norm_num) (by decide) (by decide) h33851 h11 (by decide) (by decide))

private theorem exclude_109 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 109 ∣ a / 8) : False := by
  have hm : a % (2*872) = 872 := by omega
  have s17547835073985096343806660481 : 17547835073985096343806660481 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h17547835073985096343806660481 := D.seed 17547835073985096343806660481 checked_17547835073985096343806660481 (by decide) (by decide) s17547835073985096343806660481
  have h1433 := D.child 1433 17547835073985096343806660481 (by norm_num) (by decide) (by decide) h17547835073985096343806660481 (by decide)
  have h11 := D.child 11 17547835073985096343806660481 (by norm_num) (by decide) (by decide) h17547835073985096343806660481 (by decide)
  exact (by decide : 1433 ≠ 11) (D.unique 3 1433 11 (by norm_num) (by decide) (by decide) h1433 h11 (by decide) (by decide))

private theorem exclude_113 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 113 ∣ a / 8) : False := by
  have hm : a % (2*904) = 904 := by omega
  have s3617 : 3617 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h3617 := D.seed 3617 (by norm_num) (by decide) (by decide) s3617
  exact D.square 3 3617 (by norm_num) (by decide) (by decide) h3617 (by decide)

private theorem exclude_127 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 127 ∣ a / 8) : False := by
  have hm : a % (2*1016) = 1016 := by omega
  have s131101681409 : 131101681409 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h131101681409 := D.seed 131101681409 checked_131101681409 (by decide) (by decide) s131101681409
  exact D.square 3 131101681409 (by norm_num) (by decide) (by decide) h131101681409 (by decide)

private theorem exclude_131 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 131 ∣ a / 8) : False := by
  have hm : a % (2*1048) = 1048 := by omega
  have s1211489 : 1211489 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h1211489 := D.seed 1211489 (by norm_num) (by decide) (by decide) s1211489
  exact D.square 3 1211489 (by norm_num) (by decide) (by decide) h1211489 (by decide)

private theorem exclude_137 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 137 ∣ a / 8) : False := by
  have hm : a % (2*1096) = 1096 := by omega
  have s457024161409 : 457024161409 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h457024161409 := D.seed 457024161409 checked_457024161409 (by decide) (by decide) s457024161409
  have h4135591 := D.child 4135591 457024161409 (by norm_num) (by decide) (by decide) h457024161409 (by decide)
  have h516949 := D.child 516949 4135591 (by norm_num) (by decide) (by decide) h4135591 (by decide)
  exact (by decide : 457024161409 ≠ 516949) (D.unique 5 457024161409 516949 (by norm_num) (by decide) (by decide) h457024161409 h516949 (by decide) (by decide))

private theorem exclude_139 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 139 ∣ a / 8) : False := by
  have hm : a % (2*1112) = 1112 := by omega
  have s934309676929 : 934309676929 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h934309676929 := D.seed 934309676929 checked_934309676929 (by decide) (by decide) s934309676929
  have h37 := D.child 37 934309676929 (by norm_num) (by decide) (by decide) h934309676929 (by decide)
  have h19 := D.child 19 37 (by norm_num) (by decide) (by decide) h37 (by decide)
  exact (by decide : 934309676929 ≠ 19) (D.unique 5 934309676929 19 (by norm_num) (by decide) (by decide) h934309676929 h19 (by decide) (by decide))

private theorem exclude_149 {P : Finset ℕ} {a : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hd : 149 ∣ a / 8) : False := by
  have hm : a % (2*1192) = 1192 := by omega
  have s255373980342366346612993 : 255373980342366346612993 ∣ 2^a+1 := liftSeed hm (by decide +kernel)
  have h255373980342366346612993 := D.seed 255373980342366346612993 checked_255373980342366346612993 (by decide) (by decide) s255373980342366346612993
  have h127686990171183173306497 := D.child 127686990171183173306497 255373980342366346612993 checked_127686990171183173306497 (by decide) (by decide) h255373980342366346612993 (by decide)
  have h4911038083507045127173 := D.child 4911038083507045127173 127686990171183173306497 checked_4911038083507045127173 (by decide) (by decide) h127686990171183173306497 (by decide)
  exact D.square 29 4911038083507045127173 (by norm_num) (by decide) (by decide) h4911038083507045127173 (by decide)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem rough {P : Finset ℕ} {a p : ℕ} (D : Sources P a) (ha : a % 16 = 8)
    (hp : p.Prime) (hd : p ∣ a / 8) : 150 ≤ p := by
  by_contra! hsmall
  have hn2 : p ≠ 2 := by rintro rfl; omega
  have tab : ∀ i : Fin 150, i.val.Prime → i.val ≠ 2 → i.val ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149} : Finset ℕ) := by decide +kernel
  have z := tab ⟨p,hsmall⟩ hp hn2
  change p ∈ _ at z
  simp only [Finset.mem_insert, Finset.mem_singleton] at z
  rcases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_3 D ha hd
  · exact exclude_5 D ha hd
  · exact exclude_7 D ha hd
  · exact exclude_11 D ha hd
  · exact exclude_13 D ha hd
  · exact exclude_17 D ha hd
  · exact exclude_19 D ha hd
  · exact exclude_23 D ha hd
  · exact exclude_29 D ha hd
  · exact exclude_31 D ha hd
  · exact exclude_37 D ha hd
  · exact exclude_41 D ha hd
  · exact exclude_43 D ha hd
  · exact exclude_47 D ha hd
  · exact exclude_53 D ha hd
  · exact exclude_59 D ha hd
  · exact exclude_61 D ha hd
  · exact exclude_67 D ha hd
  · exact exclude_71 D ha hd
  · exact exclude_73 D ha hd
  · exact exclude_79 D ha hd
  · exact exclude_83 D ha hd
  · exact exclude_89 D ha hd
  · exact exclude_97 D ha hd
  · exact exclude_101 D ha hd
  · exact exclude_103 D ha hd
  · exact exclude_107 D ha hd
  · exact exclude_109 D ha hd
  · exact exclude_113 D ha hd
  · exact exclude_127 D ha hd
  · exact exclude_131 D ha hd
  · exact exclude_137 D ha hd
  · exact exclude_139 D ha hd
  · exact exclude_149 D ha hd

end Divisor257

namespace Order257

theorem order_shape {a q : ℕ} (ha : a % 16 = 8) (hq : q.Prime)
    (hd : q ∣ 2^a+1) (hne : q ≠ 257) :
    ∃ k, k ∣ a/8 ∧ 1 < k ∧ orderOf (2 : ZMod q) = 16*k ∧ 16*k ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have apos : 0 < a := by omega
  have q2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp hd) (by decide)
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    apply q2
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz))
  have hneg : (2 : ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hm8 : a/8 * 8 = a := by omega
  let u : ZMod q := (2 : ZMod q)^(a/8)
  have hu : u^8 = -1 := by simpa [u, ← pow_mul, hm8] using hneg
  have hnot : u^(2^3) ≠ 1 := by
    change u^8 ≠ 1
    rw [hu]; intro he
    apply hne0
    linear_combination -he
  have hfin : u^(2^(3+1)) = 1 := by
    change u^(8*2) = 1
    rw [pow_mul,hu]; norm_num
  have h16 : orderOf u = 16 := orderOf_eq_prime_pow hnot hfin
  obtain ⟨k,hk⟩ : 16 ∣ orderOf (2 : ZMod q) := h16 ▸ orderOf_pow_dvd (x := (2 : ZMod q)) (a/8)
  have ha2 : (2 : ZMod q)^(16*(a/8)) = 1 := by
    rw [show 16*(a/8) = a*2 by omega,pow_mul,hneg]; norm_num
  have hkd := orderOf_dvd_of_pow_eq_one ha2
  rw [hk] at hkd
  have hkdiv : k ∣ a/8 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) hkd
  have hq1 : 16*k ∣ q-1 := hk ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hq1
    have := hq.two_le
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    have hor : orderOf (2 : ZMod q) = 16 := by simpa [h1] using hk
    have hz := pow_mod_orderOf (2 : ZMod q) a
    rw [hor,ha,hneg] at hz
    apply hne
    apply (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp
    apply (ZMod.natCast_eq_zero_iff 257 q).mp
    change (((2^8+1 : ℕ) : ZMod q)) = 0
    push_cast
    linear_combination hz
  exact ⟨k,hkdiv,by omega,hk,hq1⟩

theorem new_prime {r : ℕ} (hr : 1 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^(8*r)+1 ∧ q ≠ 257 := by
  let N := 2^(8*r)+1
  have hN : N ≠ 0 := Nat.succ_ne_zero _
  by_contra! h
  have hpow : N = 257^(N.factorization 257) := by
    apply Nat.eq_pow_of_factorization_eq_single hN
    ext p
    by_cases he : p = 257
    · subst p; simp
    · rw [Finsupp.single_eq_of_ne he]
      by_contra hpos
      have hm : p ∈ N.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hpos
      exact he (h p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))
  obtain ⟨s,hs⟩ : ∃ s, N = 257^s := ⟨_,hpow⟩
  have m3 : (N : ZMod 3) = 2 := by
    simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_mul]
    rw [show (2 : ZMod 3)^8 = 1 by decide, one_pow]; decide
  have m512 : (N : ZMod 512) = 1 := by
    have hd : (512 : ℕ) ∣ 2^(8*r) := by
      exact pow_dvd_pow 2 (show 9 ≤ 8*r by omega)
    have hz := (ZMod.natCast_eq_zero_iff (2^(8*r)) 512).mpr hd
    simp only [N,Nat.cast_add,Nat.cast_one,hz,zero_add]
  rcases Nat.even_or_odd s with ⟨v,hv⟩ | ⟨v,hv⟩
  · rw [hs,hv,← two_mul,Nat.cast_pow,pow_mul] at m3
    push_cast at m3
    rw [show (257 : ZMod 3)^2 = 1 by decide,one_pow] at m3
    exact (by decide : (1:ZMod 3) ≠ 2) m3
  · rw [hs,hv,Nat.cast_pow,pow_succ,pow_mul] at m512
    push_cast at m512
    rw [show (257 : ZMod 512)^2 = 1 by decide,one_pow,one_mul] at m512
    exact (by decide : (257:ZMod 512) ≠ 1) m512

theorem prime_source {a r : ℕ} (ha : a % 16 = 8) (hr : r.Prime) (hd : r ∣ a/8) :
    ∃ q, q.Prime ∧ q ≠ 257 ∧ q ∣ 2^a+1 ∧ orderOf (2 : ZMod q) = 16*r ∧ 16*r ∣ q-1 := by
  have hodd : Odd r := hr.odd_of_ne_two (fun h => by subst r; omega)
  obtain ⟨v,hv⟩ := hodd
  have h8 : (8*r) % 16 = 8 := by omega
  obtain ⟨q,hq,hs,hq257⟩ := new_prime hr.one_lt
  obtain ⟨k,hk,hk1,ho,hh⟩ := order_shape h8 hq hs hq257
  rw [Nat.mul_div_cancel_left r (by decide)] at hk
  have hkr := (hr.eq_one_or_self_of_dvd k hk).resolve_left (by omega)
  subst k
  obtain ⟨t,ht⟩ := hd
  have hoddT : Odd t := by
    have hp : Odd (r*t) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hp).2
  have hbig : 8*r*t = a := by rw [Nat.mul_assoc,← ht]; omega
  have hdiv := hoddT.nat_add_dvd_pow_add_pow (2^(8*r)) 1
  rw [one_pow,←pow_mul,hbig] at hdiv
  exact ⟨q,hq,hq257,hs.trans hdiv,ho,hh⟩

end Order257

namespace Root257
open Finset


theorem twice_order_dvd {q k : ℕ} (qp : q.Prime) (ord : orderOf (2 : ZMod q) = 16*k)
    (hd : 16*k ∣ q-1) : 32*k ∣ q-1 := by
  have : Fact q.Prime := ⟨qp⟩
  have d16 := (dvd_mul_right 16 k).trans hd
  have qge := qp.two_le
  have q2 : q ≠ 2 := by omega
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz)))
  have hsq := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl (by omega))
  have hpow := (ZMod.euler_criterion q two0).mp hsq
  obtain ⟨v,hv⟩ := ord ▸ orderOf_dvd_of_pow_eq_one hpow
  refine ⟨v,?_⟩
  calc q-1 = 2*(q/2) := by omega
       _ = 32*k*v := by rw [hv]; ring

private theorem core_order {q e : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (he : e % 32 = 0) (hd : q ∣ 1+257^e) :
    orderOf ((257 : ZMod q)^(e/32)) = 64 ∧ 64 ∣ q-1 := by
  have : Fact q.Prime := ⟨qp⟩
  let u := (257 : ZMod q) ^ (e/32)
  have hneg : u^32 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (1+257^e) q).mpr hd
    push_cast at hz
    rw [add_comm] at hz
    change ((257 : ZMod q) ^ (e/32))^32 = -1
    rw [←pow_mul,show e/32*32=e by omega]
    exact eq_neg_of_add_eq_zero_left hz
  have u0 : u ≠ 0 := by intro e0; rw [e0,zero_pow (by decide : 32 ≠ 0)] at hneg; simp at hneg
  have not1 : u^(2^5) ≠ 1 := by
    change u^32 ≠ 1
    rw [hneg]
    intro h
    have hz : (2 : ZMod q) = 0 := by linear_combination -h
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz)))
  have fin : u^(2^(5+1)) = 1 := by
    change u^(32*2)=1
    rw [pow_mul,hneg]; norm_num
  have hord : orderOf u = 64 := orderOf_eq_prime_pow not1 fin
  exact ⟨hord,hord ▸ ZMod.orderOf_dvd_card_sub_one u0⟩

private theorem impossible_193 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h193 : 193 ∈ P) : False := by
  have h97 := D.child 97 193 (by norm_num) (by decide) (by decide) h193 (by decide)
  exact D.square 7 97 (by norm_num) (by decide) (by decide) h97 (by decide)

private theorem impossible_449 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h449 : 449 ∈ P) : False := by
  exact D.square 3 449 (by norm_num) (by decide) (by decide) h449 (by decide)

private theorem impossible_577 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h577 : 577 ∈ P) : False := by
  exact D.square 17 577 (by norm_num) (by decide) (by decide) h577 (by decide)

private theorem impossible_641 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h641 : 641 ∈ P) : False := by
  have h107 := D.child 107 641 (by norm_num) (by decide) (by decide) h641 (by decide)
  exact D.square 3 107 (by norm_num) (by decide) (by decide) h107 (by decide)

private theorem impossible_769 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h769 : 769 ∈ P) : False := by
  have h5 := D.child 5 769 (by norm_num) (by decide) (by decide) h769 (by decide)
  have h11 := D.child 11 769 (by norm_num) (by decide) (by decide) h769 (by decide)
  exact (by decide : 5 ≠ 11) (D.unique 3 5 11 (by norm_num) (by decide) (by decide) h5 h11 (by decide) (by decide))

private theorem impossible_1153 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h1153 : 1153 ∈ P) : False := by
  have h577 := D.child 577 1153 (by norm_num) (by decide) (by decide) h1153 (by decide)
  exact D.square 17 577 (by norm_num) (by decide) (by decide) h577 (by decide)

private theorem impossible_1217 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h1217 : 1217 ∈ P) : False := by
  have h29 := D.child 29 1217 (by norm_num) (by decide) (by decide) h1217 (by decide)
  exact (by decide : 29 ≠ 1217) (D.unique 3 29 1217 (by norm_num) (by decide) (by decide) h29 h1217 (by decide) (by decide))

private theorem impossible_1409 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h1409 : 1409 ∈ P) : False := by
  have h47 := D.child 47 1409 (by norm_num) (by decide) (by decide) h1409 (by decide)
  exact (by decide : 47 ≠ 1409) (D.unique 3 47 1409 (by norm_num) (by decide) (by decide) h47 h1409 (by decide) (by decide))

private theorem impossible_1601 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h1601 : 1601 ∈ P) : False := by
  exact D.square 3 1601 (by norm_num) (by decide) (by decide) h1601 (by decide)


private theorem impossible_2689 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h2689 : 2689 ∈ P) : False := by
  have h269 := D.child 269 2689 (by norm_num) (by decide) (by decide) h2689 (by decide)
  exact D.square 3 269 (by norm_num) (by decide) (by decide) h269 (by decide)

private theorem impossible_2753 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h2753 : 2753 ∈ P) : False := by
  exact D.square 3 2753 (by norm_num) (by decide) (by decide) h2753 (by decide)



private theorem impossible_3137 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h3137 : 3137 ∈ P) : False := by
  have h523 := D.child 523 3137 (by norm_num) (by decide) (by decide) h3137 (by decide)
  have h131 := D.child 131 523 (by norm_num) (by decide) (by decide) h523 (by decide)
  exact (by decide : 131 ≠ 3137) (D.unique 3 131 3137 (by norm_num) (by decide) (by decide) h131 h3137 (by decide) (by decide))

private theorem impossible_3329 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h3329 : 3329 ∈ P) : False := by
  exact D.square 3 3329 (by norm_num) (by decide) (by decide) h3329 (by decide)

private theorem impossible_3457 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h3457 : 3457 ∈ P) : False := by
  have h13 := D.child 13 3457 (by norm_num) (by decide) (by decide) h3457 (by decide)
  exact (by decide : 13 ≠ 3457) (D.unique 7 13 3457 (by norm_num) (by decide) (by decide) h13 h3457 (by decide) (by decide))

private theorem impossible_4289 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h4289 : 4289 ∈ P) : False := by
  have h11 := D.child 11 4289 (by norm_num) (by decide) (by decide) h4289 (by decide)
  exact (by decide : 11 ≠ 4289) (D.unique 3 11 4289 (by norm_num) (by decide) (by decide) h11 h4289 (by decide) (by decide))


private theorem impossible_4481 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h4481 : 4481 ∈ P) : False := by
  exact D.square 3 4481 (by norm_num) (by decide) (by decide) h4481 (by decide)

private theorem impossible_4673 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h4673 : 4673 ∈ P) : False := by
  have h41 := D.child 41 4673 (by norm_num) (by decide) (by decide) h4673 (by decide)
  exact (by decide : 41 ≠ 4673) (D.unique 3 41 4673 (by norm_num) (by decide) (by decide) h41 h4673 (by decide) (by decide))

private theorem impossible_4801 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h4801 : 4801 ∈ P) : False := by
  exact D.square 7 4801 (by norm_num) (by decide) (by decide) h4801 (by decide)

private theorem impossible_4993 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h4993 : 4993 ∈ P) : False := by
  have h227 := D.child 227 4993 (by norm_num) (by decide) (by decide) h4993 (by decide)
  have h19 := D.child 19 227 (by norm_num) (by decide) (by decide) h227 (by decide)
  have h5 := D.child 5 19 (by norm_num) (by decide) (by decide) h19 (by decide)
  exact (by decide : 5 ≠ 227) (D.unique 3 5 227 (by norm_num) (by decide) (by decide) h5 h227 (by decide) (by decide))




private theorem impossible_5441 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h5441 : 5441 ∈ P) : False := by
  have h907 := D.child 907 5441 (by norm_num) (by decide) (by decide) h5441 (by decide)
  have h227 := D.child 227 907 (by norm_num) (by decide) (by decide) h907 (by decide)
  exact (by decide : 227 ≠ 5441) (D.unique 3 227 5441 (by norm_num) (by decide) (by decide) h227 h5441 (by decide) (by decide))

private theorem impossible_5569 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h5569 : 5569 ∈ P) : False := by
  have h557 := D.child 557 5569 (by norm_num) (by decide) (by decide) h5569 (by decide)
  exact D.square 3 557 (by norm_num) (by decide) (by decide) h557 (by decide)

private theorem impossible_5953 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h5953 : 5953 ∈ P) : False := by
  have h229 := D.child 229 5953 (by norm_num) (by decide) (by decide) h5953 (by decide)
  have h5 := D.child 5 229 (by norm_num) (by decide) (by decide) h229 (by decide)
  have h23 := D.child 23 229 (by norm_num) (by decide) (by decide) h229 (by decide)
  exact (by decide : 5 ≠ 23) (D.unique 3 5 23 (by norm_num) (by decide) (by decide) h5 h23 (by decide) (by decide))

private theorem impossible_6113 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h6113 : 6113 ∈ P) : False := by
  have h1019 := D.child 1019 6113 (by norm_num) (by decide) (by decide) h6113 (by decide)
  exact (by decide : 1019 ≠ 6113) (D.unique 3 1019 6113 (by norm_num) (by decide) (by decide) h1019 h6113 (by decide) (by decide))

private theorem impossible_6337 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h6337 : 6337 ∈ P) : False := by
  have h3169 := D.child 3169 6337 (by norm_num) (by decide) (by decide) h6337 (by decide)
  have h317 := D.child 317 3169 (by norm_num) (by decide) (by decide) h3169 (by decide)
  have h53 := D.child 53 317 (by norm_num) (by decide) (by decide) h317 (by decide)
  exact D.square 3 53 (by norm_num) (by decide) (by decide) h53 (by decide)


private theorem impossible_6529 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h6529 : 6529 ∈ P) : False := by
  have h653 := D.child 653 6529 (by norm_num) (by decide) (by decide) h6529 (by decide)
  have h109 := D.child 109 653 (by norm_num) (by decide) (by decide) h653 (by decide)
  exact (by decide : 109 ≠ 6529) (D.unique 5 109 6529 (by norm_num) (by decide) (by decide) h109 h6529 (by decide) (by decide))


private theorem impossible_6977 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h6977 : 6977 ∈ P) : False := by
  have h1163 := D.child 1163 6977 (by norm_num) (by decide) (by decide) h6977 (by decide)
  exact (by decide : 1163 ≠ 6977) (D.unique 3 1163 6977 (by norm_num) (by decide) (by decide) h1163 h6977 (by decide) (by decide))

private theorem impossible_7297 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h7297 : 7297 ∈ P) : False := by
  have h89 := D.child 89 7297 (by norm_num) (by decide) (by decide) h7297 (by decide)
  exact D.square 3 89 (by norm_num) (by decide) (by decide) h89 (by decide)

private theorem impossible_7457 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h7457 : 7457 ∈ P) : False := by
  have h113 := D.child 113 7457 (by norm_num) (by decide) (by decide) h7457 (by decide)
  exact (by decide : 113 ≠ 7457) (D.unique 3 113 7457 (by norm_num) (by decide) (by decide) h113 h7457 (by decide) (by decide))

private theorem impossible_7489 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h7489 : 7489 ∈ P) : False := by
  have h107 := D.child 107 7489 (by norm_num) (by decide) (by decide) h7489 (by decide)
  exact D.square 3 107 (by norm_num) (by decide) (by decide) h107 (by decide)


private theorem impossible_7649 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h7649 : 7649 ∈ P) : False := by
  exact D.square 3 7649 (by norm_num) (by decide) (by decide) h7649 (by decide)

private theorem impossible_7681 {P : Finset ℕ} {a : ℕ} (D : Divisor257.Sources P a) (h7681 : 7681 ∈ P) : False := by
  have h23 := D.child 23 7681 (by norm_num) (by decide) (by decide) h7681 (by decide)
  have h167 := D.child 167 7681 (by norm_num) (by decide) (by decide) h7681 (by decide)
  exact (by decide : 23 ≠ 167) (D.unique 3 23 167 (by norm_num) (by decide) (by decide) h23 h167 (by decide) (by decide))


set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
theorem lower {P : Finset ℕ} {a e q : ℕ} (D : Divisor257.Sources P a) (ha : a%16=8)
    (he : e%32=0) (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ 257) (qP : q ∈ P)
    (source : q ∣ 2^a+1 ∨ q ∣ 1+257^e) : 7873 ≤ q := by
  by_contra! small
  obtain left | right := source
  · obtain ⟨k,km,large,hord,hdiv⟩ := Order257.order_shape ha qp left qz
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have pbig := Divisor257.rough D ha pp (pd.trans km)
    have hn : p ≠ 150 := by rintro rfl; exact (by decide : ¬Nat.Prime 150) pp
    have p151 : 151 ≤ p := by omega
    have h32 := twice_order_dvd qp hord hdiv
    let t := (q-1)/32
    have d32 := (dvd_mul_right 32 k).trans h32
    have tval : 32*t+1=q := by dsimp [t]; have := qp.two_le; omega
    have dkt : k ∣ t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32)
      (show 32*k ∣ 32*t by simpa only [show 32*t=q-1 by omega] using h32)
    obtain ⟨v,hv⟩ := pd.trans dkt
    have hveq : v=1 := by
      by_contra h
      by_cases zero : v=0
      · simp [zero] at hv
        have := qp.two_le
        omega
      · have h2 : 2 ≤ v := by omega
        have := Nat.mul_le_mul_left p h2
        omega
    have htp : t=p := by simpa [hveq] using hv
    have table : ∀ i : Fin 246, 151 ≤ i.val → i.val.Coprime (Nat.factorial 89) → (32*i.val+1).Coprime (Nat.factorial 89) →
        32*i.val+1 ∈ ({6113,7457,7649} : Finset ℕ) := by decide +kernel
    have pt := pp.coprime_factorial_of_lt (show 89 < p by omega)
    have qt := qp.coprime_factorial_of_lt (show 89 < q by omega)
    have hh := table ⟨t,by omega⟩ (by change 151 ≤ t; omega) (htp.symm ▸ pt) (tval.symm ▸ qt)
    change 32*t+1 ∈ _ at hh
    rw [tval] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact impossible_6113 D qP
    · exact impossible_7457 D qP
    · exact impossible_7649 D qP

  · obtain ⟨coreOrder,hd⟩ := core_order qp q2 he right
    let t := (q-1)/64
    have tval : 64*t+1=q := by dsimp [t]; have := qp.two_le; omega
    have table : ∀ i : Fin 123, 89 < 64*i.val+1 → (64*i.val+1).Coprime (Nat.factorial 89) → (64*i.val+1) ≠ 257 → 64*i.val+1 ∈ ({193,449,577,641,769,1153,1217,1409,1601,2113,2689,2753,3137,3329,3457,4289,4481,4673,4801,4993,5441,5569,5953,6337,6529,6977,7297,7489,7681} : Finset ℕ) := by decide +kernel
    have h65 : q ≠ 65 := by rintro rfl; exact (by decide : ¬Nat.Prime 65) qp
    have qbig : 89 < q := by have := qp.two_le; omega
    have qt := qp.coprime_factorial_of_lt qbig
    have hh := table ⟨t,by omega⟩ (by change 89 < 64*t+1; omega) (tval.symm ▸ qt) (tval.symm ▸ qz)
    change 64*t+1 ∈ _ at hh
    rw [tval] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact impossible_193 D qP
    · exact impossible_449 D qP
    · exact impossible_577 D qP
    · exact impossible_641 D qP
    · exact impossible_769 D qP
    · exact impossible_1153 D qP
    · exact impossible_1217 D qP
    · exact impossible_1409 D qP
    · exact impossible_1601 D qP
    · have hpow : (257 : ZMod 2113)^1056 = 1 := by decide +kernel
      have h0 := orderOf_dvd_of_pow_eq_one hpow
      have h1 := orderOf_pow_dvd (x := (257 : ZMod 2113)) (e/32)
      rw [coreOrder] at h1
      exact (by decide : ¬64 ∣ 1056) (h1.trans h0)
    · exact impossible_2689 D qP
    · exact impossible_2753 D qP
    · exact impossible_3137 D qP
    · exact impossible_3329 D qP
    · exact impossible_3457 D qP
    · exact impossible_4289 D qP
    · exact impossible_4481 D qP
    · exact impossible_4673 D qP
    · exact impossible_4801 D qP
    · exact impossible_4993 D qP
    · exact impossible_5441 D qP
    · exact impossible_5569 D qP
    · exact impossible_5953 D qP
    · exact impossible_6337 D qP
    · exact impossible_6529 D qP
    · exact impossible_6977 D qP
    · exact impossible_7297 D qP
    · exact impossible_7489 D qP
    · exact impossible_7681 D qP

end Root257


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

theorem restrict_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 32 = 0) (ha : padicValNat 2 n % 16 = 8) : Restrictions n (padicValNat 2 n) := by
  let a := padicValNat 2 n
  change a % 16 = 8 at ha
  have n0 := hn.2.ne'
  obtain ⟨hzp,_,hzsq⟩ := (hu 257).mpr rfl
  have he2 := (hzp.pow_dvd_iff_le_factorization n0).mp hzsq
  have hz : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hzp,Nat.dvd_of_factorization_pos (by omega),n0⟩
  have hs {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpc : p ≠ 257) :
      n.factorization p = 1 := by
    have pr := (Nat.mem_primeFactors.mp hp).1
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact hpc ((hu p).mp ⟨pr,hp2,(pr.pow_dvd_iff_le_factorization n0).mpr (by omega)⟩)
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({257} : Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one hn hz (by decide) (fun p h h2 hc => hs h h2 hc)
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+257^n.factorization 257)*(∏ p ∈ P, (p+1)) =
    2^(a+1)*257^n.factorization 257*(∏ p ∈ P, p) at E
  have core : ∀ c : ℕ, c.Prime → c ∣ 257^(n.factorization 257) → c ∈ ({257} : Finset ℕ) := by
    intro c cp hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp hzp).mp (cp.dvd_of_dvd_pow hd))
  obtain ⟨child,seed,unique,disjoint,_,square,other,_⟩ := facts hp core E
  have D : Divisor257.Sources P a := ⟨
    fun c hc c2 cz => seed c hc c2 (by simpa using cz),
    fun c p hc c2 cz => child c hc c2 (by simpa using cz) p,
    fun c p hc c2 cz => square c hc c2 (by simpa using cz) p,
    fun c p t hc c2 cz h1 h2 => unique c hc c2 (by simpa using cz) p h1 t h2,
    fun c p hc c2 cz h1 => disjoint c hc c2 (by simpa using cz) h1 p⟩
  have rough {r : ℕ} (pr : r.Prime) (hr : r ∣ a/8) : 151 ≤ r := by
    have h := Divisor257.rough D ha pr hr
    have hn : r ≠ 150 := by rintro rfl; exact (by decide : ¬Nat.Prime 150) pr
    omega
  have h8 : a ≠ 8 := by
    intro e
    exact SmallA257.noEight he2 hp (by simpa only [e] using E)
  have hne1 : a/8 ≠ 1 := by omega
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne1
  have hrle := Nat.le_of_dvd (show 0 < a/8 by omega) hrd
  have hrbig := rough hr hrd
  have both {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ 257)
      (src : q ∣ 2^a+1 ∨ q ∣ 1+257^n.factorization 257) : 7873 ≤ q := by
    have qP : q ∈ P := src.elim (D.seed q qp q2 qz) (other q qp q2 (by simpa using qz))
    exact Root257.lower D ha he qp q2 qz qP src
  refine ⟨by change 1208 ≤ a; omega, fun _ pr hd => rough pr hd, ?_, ?_, fun _ => both, ?_⟩
  · intro q hq hqd hq257
    obtain ⟨k,hk,hk1,_,hkq⟩ := Order257.order_shape ha hq hqd hq257
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hpbig := rough pp (pd.trans hk)
    have hpk := Nat.le_of_dvd (show 0 < k by omega) pd
    have hqpos := hq.two_le
    have h := Nat.le_of_dvd (show 0 < q-1 by omega) hkq
    omega
  · intro p pp pd
    obtain ⟨q,qp,q257,qseed,ord,pred⟩ := Order257.prime_source ha pp pd
    have q2 : q ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0 < 2-1) pred
      have := pp.two_le
      omega
    have qP := D.seed q qp q2 q257 qseed
    have qn : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp qP).1)
    exact ⟨q,qp,q257,qn,fun h => q257 ((hu q).mp ⟨qp,q2,h⟩),qseed,ord,pred⟩

  · intro q qp q2 qz qn small
    have qP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qn,n0⟩⟩,by simpa using qz⟩
    have hprod := Finset.dvd_prod_of_mem (fun p : ℕ => p) qP
    have hleft := hprod.mul_left (2^(a+1)*257^n.factorization 257)
    rw [←E] at hleft
    obtain hroot | hshifts := qp.dvd_mul.mp hleft
    · exact False.elim (small.not_ge (both qp q2 qz (qp.dvd_mul.mp hroot)))
    · obtain ⟨p,pP,qd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp hshifts
      have pp := hp p pP
      have pz : p ≠ 257 := fun h => (Finset.mem_filter.mp pP).2 (Finset.mem_singleton.mpr h)
      have pn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp pP).1)
      exact ⟨p,pp.1,pz,pn,fun h => pz ((hu p).mp ⟨pp.1,pp.2,h⟩),qd,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qp q2 pp.1 pp.2 qd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn hu he hm
  have H : Restrictions n (padicValNat 2 n) := restrict_exponent hn hu he hm
  let a := padicValNat 2 n
  have hc : 1208 ≤ a := H.1
  have hne : a/8 ≠ 1 := by omega
  let r := (a/8).minFac
  have pr : r.Prime := Nat.minFac_prime hne
  have rd : r ∣ a/8 := Nat.minFac_dvd _
  by_cases single : ∀ s : ℕ, s.Prime → s ∣ a/8 → s = r
  · exact (ha n hn hu he hm H ⟨r,pr,rd,single⟩).trans (le_max_left _ _)
  · push Not at single
    obtain ⟨s,ps,sd,sne⟩ := single
    have hrs : r < s := lt_of_le_of_ne (Nat.minFac_le_of_dvd ps.two_le sd) (Ne.symm sne)
    obtain ⟨q,hq⟩ := H.2.2.2.1 r pr rd
    obtain ⟨t,ht⟩ := H.2.2.2.1 s ps sd
    have hqt : q ≠ t := by
      rintro rfl
      have h1 := hq.2.2.2.2.2.1
      have h2 := ht.2.2.2.2.2.1
      omega
    exact (hb n hn hu he hm H ⟨r,s,q,t,pr,ps,hrs,rd,sd,hqt,hq,ht⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4
