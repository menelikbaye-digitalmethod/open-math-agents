import OMAReductions.R_oeis_a000961_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a000961.R1.H2.R1.H2.R1
-- Recovers the global squarefree support divisibility from the pair equation,
-- proves three structural obstructions:
--   (1) pairwise non-divisibility: no p, q in S satisfy p | (q - 1) (so 2 not in S),
--   (2) parity obstruction: if 3 in S then |S| is odd and every other prime is 2 mod 3,
--   (3) Weierstrass lower bound: the quotient is at least 2,
-- and splits the remaining problem cleanly into the 3 in S case (H1) and all primes >= 5 (H2).

open Finset

namespace OMA.R_oeis_a000961_R1_H2_R1_H2_R1

/-- No squarefree prime support S of size >= 10001 containing 3 (hence odd cardinality,
all other primes 2 mod 3, pairwise p nmid q-1, quotient >= 2) satisfies the global divisibility. -/
def H1 : Prop := ∀ S : Finset ℕ, 10001 ≤ S.card → Odd S.card → 3 ∈ S →
  (∀ r ∈ S, Nat.Prime r) → (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1)) →
  2 * (∏ r ∈ S, r) ≤ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a →
  ¬ (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a

/-- No squarefree prime support S of size >= 10001 with all primes >= 5 (pairwise p nmid q-1,
quotient >= 2) satisfies the global divisibility. -/
def H2 : Prop := ∀ S : Finset ℕ, 10001 ≤ S.card →
  (∀ r ∈ S, Nat.Prime r) → (∀ r ∈ S, 5 ≤ r) → (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1)) →
  2 * (∏ r ∈ S, r) ≤ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a →
  ¬ (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a

/-- Recover global divisibility on `S = insert q (insert p T)` from the pair equation. -/
lemma divisibility_of_pair_equation (T : Finset ℕ) (p q : ℕ)
    (ht : ∀ r ∈ T, Nat.Prime r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hlt : ∀ r ∈ T, r < p)
    (hpair :
      let N := ∏ r ∈ T, (r : ℤ)
      let A := ∏ r ∈ T, ((r : ℤ) - 1)
      let B := A + ∑ r ∈ T, ∏ a ∈ T.erase r, (a : ℤ)
      let D := (B / N + 1) * N - B
      0 < D * p - (N - A) ∧ (D * p - (N - A)) * (D * q - (N - A)) = (N - A) ^ 2 + D * A) :
    let S := insert q (insert p T)
    (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a := by
  intro S
  dsimp only at hpair
  set N : ℤ := ∏ r ∈ T, (r : ℤ)
  set A : ℤ := ∏ r ∈ T, ((r : ℤ) - 1)
  set B : ℤ := A + ∑ r ∈ T, ∏ a ∈ T.erase r, (a : ℤ)
  set D : ℤ := (B / N + 1) * N - B
  have hNpos : 0 < N := Finset.prod_pos fun r hr => by exact_mod_cast (ht r hr).pos
  have hDpos : 0 < D := by
    have hlt' : B < (B / N + 1) * N := by
      have hrem : B % N < N := Int.emod_lt_of_pos B hNpos
      have hdiv : N * (B / N) + B % N = B := Int.mul_ediv_add_emod B N
      nlinarith
    dsimp only [D]
    linarith
  have hprodEq : D * (p : ℤ) * (q : ℤ) = (N - A) * ((p : ℤ) + (q : ℤ)) + A := by
    have h1 : D * (D * (p : ℤ) * (q : ℤ)) = D * ((N - A) * ((p : ℤ) + (q : ℤ)) + A) := by
      linear_combination hpair.2
    exact mul_left_cancel₀ hDpos.ne' h1
  have hBD : B + D = (B / N + 1) * N := by dsimp only [D]; ring
  have hglobalZ : (B / N + 1) * (N * (p : ℤ) * (q : ℤ)) =
      B * (p : ℤ) * (q : ℤ) + (N - A) * ((p : ℤ) + (q : ℤ)) + A := by
    linear_combination hprodEq + (p : ℤ) * (q : ℤ) * hBD
  have hpt : p ∉ T := fun h => (hlt p h).false
  have hqt : q ∉ insert p T := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · omega
    · have := hlt q h; omega
  have hS1 : ∀ a ∈ S, 1 ≤ a := by
    intro a ha
    simp only [S, mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hq.one_le
    · exact hp.one_le
    · exact (ht a ha).one_le
  have hcastProd : ((∏ a ∈ S, a : ℕ) : ℤ) = N * (p : ℤ) * (q : ℤ) := by
    dsimp only [S, N]
    rw [Nat.cast_prod, prod_insert hqt, prod_insert hpt]
    ring
  have hcastRHS : (((∏ a ∈ S, (a - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a : ℕ) : ℤ) =
      B * (p : ℤ) * (q : ℤ) + (N - A) * ((p : ℤ) + (q : ℤ)) + A := by
    push_cast only [Nat.cast_add, Nat.cast_sum, Nat.cast_prod]
    have hcastA : (∏ a ∈ S, ((a - 1 : ℕ) : ℤ)) = ∏ a ∈ S, ((a : ℤ) - 1) :=
      prod_congr rfl fun a ha => by rw [Nat.cast_sub (hS1 a ha), Nat.cast_one]
    rw [hcastA]
    dsimp only [S]
    rw [OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ q hqt,
      OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ p hpt]
    simp only [prod_insert hqt, prod_insert hpt]
    dsimp only [N, A, B]
    ring
  have hdvdZ : ((∏ a ∈ S, a : ℕ) : ℤ) ∣ (((∏ a ∈ S, (a - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a : ℕ) : ℤ) := by
    rw [hcastProd, hcastRHS, ← hglobalZ]
    exact ⟨B / N + 1, by ring⟩
  exact Int.ofNat_dvd.mp hdvdZ

/-- Pairwise non-divisibility: no two primes `r, s ∈ S` satisfy `r ∣ (s - 1)`. -/
lemma not_dvd_pred (S : Finset ℕ) (hprime : ∀ r ∈ S, Nat.Prime r)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a) :
    ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1) := by
  intro r hr s hs hdvd
  have hpr : r.Prime := hprime r hr
  have hne : s ≠ r := by
    rintro rfl
    have h1 : 1 ≤ s := hpr.one_le
    have hsub : s ∣ s - (s - 1) := Nat.dvd_sub (dvd_refl s) hdvd
    rw [show s - (s - 1) = 1 by omega] at hsub
    exact hpr.not_dvd_one hsub
  have hdvd_tot : r ∣ (∏ a ∈ S, (a - 1)) + ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (dvd_prod_of_mem _ hr).trans hdiv
  have hdvd_phi : r ∣ ∏ a ∈ S, (a - 1) := hdvd.trans (dvd_prod_of_mem _ hs)
  have hdvd_sum : r ∣ ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (Nat.dvd_add_right hdvd_phi).mp hdvd_tot
  rw [← Finset.add_sum_erase _ _ hr] at hdvd_sum
  have hdvd_rest : r ∣ ∑ a ∈ S.erase r, ∏ b ∈ S.erase a, b := by
    apply Finset.dvd_sum
    intro a ha
    have har : r ∈ S.erase a := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm, hr⟩
    exact dvd_prod_of_mem _ har
  have hdvd_self : r ∣ ∏ b ∈ S.erase r, b := (Nat.dvd_add_left hdvd_rest).mp hdvd_sum
  obtain ⟨b, hb, hrb⟩ := hpr.prime.dvd_finset_prod_iff _ |>.mp hdvd_self
  have hpb : b.Prime := hprime b (mem_of_mem_erase hb)
  have heq : r = b := (Nat.prime_dvd_prime_iff_eq hpr hpb).mp hrb
  exact (mem_erase.mp hb).1 heq.symm

/-- If `3 ∈ S`, then `|S|` is odd. -/
lemma odd_card_of_three_mem (S : Finset ℕ) (hprime : ∀ r ∈ S, Nat.Prime r) (h3 : 3 ∈ S)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a)
    (hndvd : ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1)) :
    Odd S.card := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmod2 : ∀ b ∈ S.erase 3, (b : ZMod 3) = 2 ∧ ((b - 1 : ℕ) : ZMod 3) = 1 := by
    intro b hb
    obtain ⟨hne, hbS⟩ := mem_erase.mp hb
    have hpb : b.Prime := hprime b hbS
    have hnd0 : ¬ 3 ∣ b := fun hd => hne ((Nat.prime_dvd_prime_iff_eq (by decide) hpb).mp hd).symm
    have hnd1 : ¬ 3 ∣ (b - 1) := hndvd 3 h3 b hbS
    have hb2 : b % 3 = 2 := by
      have h1 : 1 ≤ b := hpb.one_le
      omega
    have hbm1 : (b - 1) % 3 = 1 := by
      have h1 : 1 ≤ b := hpb.one_le
      omega
    constructor
    · rw [← ZMod.natCast_mod b 3, hb2]; rfl
    · rw [← ZMod.natCast_mod (b - 1) 3, hbm1]; rfl
  have h3dvd : 3 ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a :=
    (dvd_prod_of_mem _ h3).trans hdiv
  have hz : (((∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr h3dvd
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_prod] at hz
  have hsum_eq : (∑ r ∈ S, ((∏ a ∈ S.erase r, a : ℕ) : ZMod 3)) =
      ((∏ a ∈ S.erase 3, a : ℕ) : ZMod 3) := by
    apply Finset.sum_eq_single_of_mem 3 h3
    intro r hr hne
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm, h3⟩))
  rw [hsum_eq, ← Finset.mul_prod_erase S (fun r => ((r - 1 : ℕ) : ZMod 3)) h3] at hz
  have hphi_eq : (∏ r ∈ S.erase 3, ((r - 1 : ℕ) : ZMod 3)) = 1 := by
    rw [Finset.prod_congr rfl (fun b hb => (hmod2 b hb).2), Finset.prod_const_one]
  have hprod_eq : ((∏ a ∈ S.erase 3, a : ℕ) : ZMod 3) = (2 : ZMod 3) ^ (S.erase 3).card := by
    rw [Nat.cast_prod, Finset.prod_congr rfl (fun b hb => (hmod2 b hb).1), Finset.prod_const]
  rw [hphi_eq, mul_one, hprod_eq] at hz
  have hpow : (2 : ZMod 3) ^ (S.erase 3).card = 1 := by
    have h2 : ((3 - 1 : ℕ) : ZMod 3) = 2 := rfl
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [h2] at hz
    linear_combination hz - h30
  have heven : Even (S.erase 3).card := by
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    have hsq : (2 : ZMod 3) ^ 2 = 1 := rfl
    rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
    have h21 : (2 : ZMod 3) ≠ 1 := fun h => by
      have hv : (2 : ℕ) = 1 := congrArg ZMod.val h
      omega
    exact h21 hpow
  obtain ⟨k, hk⟩ := heven
  have hcard : S.card = (S.erase 3).card + 1 := (Finset.card_erase_add_one h3).symm
  exact ⟨k, by omega⟩

/-- Weierstrass inequality: for any set of at least 2 integers >= 2,
`∏ r ∈ S, r < (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a`. -/
lemma weierstrass_strict (S : Finset ℕ) (hge : ∀ r ∈ S, 2 ≤ r) (hcard : 2 ≤ S.card) :
    (∏ r ∈ S, r) < (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a := by
  induction S using Finset.induction with
  | empty => simp at hcard
  | @insert x T hx ih =>
    have hx2 : 2 ≤ x := hge x (mem_insert_self x T)
    have hTge : ∀ r ∈ T, 2 ≤ r := fun r hr => hge r (mem_insert_of_mem hr)
    have hcard_ins : (insert x T).card = T.card + 1 := card_insert_of_notMem hx
    have hTpos : 1 ≤ T.card := by omega
    have hsum_ins : (∑ r ∈ insert x T, ∏ a ∈ (insert x T).erase r, a) =
        (∏ a ∈ T, a) + x * ∑ r ∈ T, ∏ a ∈ T.erase r, a := by
      rw [sum_insert hx, erase_insert hx, mul_sum]
      congr 1
      apply sum_congr rfl
      intro r hr
      have hne : x ≠ r := fun e => hx (e.symm ▸ hr)
      rw [erase_insert_of_ne hne, prod_insert (fun h => hx (mem_of_mem_erase h))]
    rw [prod_insert hx, prod_insert hx, hsum_ins]
    by_cases hT1 : T.card = 1
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hT1
      have hy2 : 2 ≤ y := hTge y (mem_singleton_self y)
      simp only [prod_singleton, sum_singleton, erase_singleton, prod_empty, mul_one]
      zify [show 1 ≤ x by omega, show 1 ≤ y by omega]
      nlinarith
    · have hih := ih hTge (by omega)
      have hphi_lt : (∏ r ∈ T, (r - 1)) < ∏ r ∈ T, r := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro r hr; have := hTge r hr; omega
        · intro r hr; have := hTge r hr; omega
        · exact card_pos.mp (by omega)
      zify [show 1 ≤ x by omega] at hih hphi_lt ⊢
      nlinarith

/-- Since the quotient is a strict integer > 1, it is at least 2. -/
lemma two_mul_le_of_dvd (S : Finset ℕ) (hge : ∀ r ∈ S, 2 ≤ r) (hcard : 2 ≤ S.card)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a) :
    2 * (∏ r ∈ S, r) ≤ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a := by
  obtain ⟨k, hk⟩ := hdiv
  have hlt := weierstrass_strict S hge hcard
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr => by have := hge r hr; omega
  have hk2 : 2 ≤ k := by
    by_contra h
    push Not at h
    have : k ≤ 1 := by omega
    nlinarith
  rw [hk, Nat.mul_comm (∏ r ∈ S, r) k]
  exact Nat.mul_le_mul_right _ hk2

theorem main : H1 → H2 → OMA.R_oeis_a000961_R1_H2_R1.H2 := by
  intro hwith3 hge5
  unfold OMA.R_oeis_a000961_R1_H2_R1.H2
  intro T p q hTcard hTprime hp hq hpq hlt
  dsimp only
  intro hpair
  let S := insert q (insert p T)
  have hpt : p ∉ T := fun h => (hlt p h).false
  have hqt : q ∉ insert p T := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · omega
    · have := hlt q h; omega
  have hScard : 10001 ≤ S.card := by
    dsimp only [S]
    rw [card_insert_of_notMem hqt, card_insert_of_notMem hpt]
    omega
  have hSprime : ∀ r ∈ S, Nat.Prime r := by
    intro r hr
    simp only [S, mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact hq
    · exact hp
    · exact hTprime r hr
  have hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a :=
    divisibility_of_pair_equation T p q hTprime hp hq hpq hlt hpair
  have hndvd := not_dvd_pred S hSprime hdiv
  have h2le : 2 * (∏ r ∈ S, r) ≤ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a :=
    two_mul_le_of_dvd S (fun r hr => (hSprime r hr).two_le) (by omega) hdiv
  have h2not : 2 ∉ S := by
    intro h2
    have hne : (S.erase 2).Nonempty := by
      have : 1 ≤ (S.erase 2).card := by rw [card_erase_of_mem h2]; omega
      exact card_pos.mp this
    obtain ⟨s, hs⟩ := hne
    obtain ⟨hs2, hsS⟩ := mem_erase.mp hs
    have hps : s.Prime := hSprime s hsS
    have hodd : Odd s := hps.odd_of_ne_two hs2
    have hd2 : 2 ∣ (s - 1) := by obtain ⟨k, hk⟩ := hodd; omega
    exact hndvd 2 h2 s hsS hd2
  by_cases h3 : 3 ∈ S
  · exact hwith3 S hScard (odd_card_of_three_mem S hSprime h3 hdiv hndvd) h3 hSprime hndvd h2le hdiv
  · have h5 : ∀ r ∈ S, 5 ≤ r := by
      intro r hr
      have hpr := hSprime r hr
      have hne2 : r ≠ 2 := fun e => h2not (e ▸ hr)
      have hne3 : r ≠ 3 := fun e => h3 (e ▸ hr)
      have hne4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hpr)
      have := hpr.two_le
      omega
    exact hge5 S hScard hSprime h5 hndvd h2le hdiv

end OMA.R_oeis_a000961_R1_H2_R1_H2_R1
