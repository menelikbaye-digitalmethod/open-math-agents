import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2
import Mathlib

/-!
# Reusable stripped-residual lemmas for Erdos1052 Wave 5B (13 slots)
-/

namespace Scratch1052W5B

open scoped BigOperators

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma two_pow_sub_one_dvd {d e : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (d * e) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (d * e) * 2 ^ d := Nat.mul_pos h1 h2
    have hEq : 2 ^ (d * e) * 2 ^ d - 1 = (2 ^ (d * e) - 1) * 2 ^ d + (2 ^ d - 1) := by
      zify [h1, h2, h12]; ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma prime_of_mersenne {t k : ℕ} (ht : t.Prime) (hk : 1 + t = 2 ^ k) :
    2 ≤ k ∧ k.Prime := by
  have ht2 : 2 ≤ t := ht.two_le
  have hk2 : 2 ≤ k := by
    by_contra hklt; push Not at hklt; interval_cases k <;> omega
  refine ⟨hk2, Nat.prime_def.mpr ⟨hk2, ?_⟩⟩
  intro d hd
  obtain ⟨e, rfl⟩ := hd
  have hdiv : 2 ^ d - 1 ∣ t := by
    have hsub : 2 ^ (d * e) - 1 = t := by omega
    rw [← hsub]; exact two_pow_sub_one_dvd
  rcases ht.eq_one_or_self_of_dvd _ hdiv with h1 | hself
  · left
    have h2d : 2 ^ d = 2 ^ 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2d
  · right
    have h2eq : 2 ^ d = 2 ^ (d * e) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq

private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]; omega
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne (Finset.le_max' E x hxE) hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' (fun x hx => hge x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]; exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]; nlinarith

theorem seed_parity_mod :
    ∀ a : ℕ,
      (a % 2 = 1 → 3 ∣ 2 ^ a + 1) ∧
      (a % 4 = 2 → 5 ∣ 2 ^ a + 1) ∧
      (4 ∣ a → ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    clear ha
    induction k with
    | zero => decide
    | succ k ih =>
      have hEq : 2 ^ (2 * (k + 1) + 1) + 1 + 3 = 4 * (2 ^ (2 * k + 1) + 1) := by ring
      have hd : 3 ∣ 2 ^ (2 * (k + 1) + 1) + 1 + 3 := by rw [hEq]; exact dvd_mul_of_dvd_right ih 4
      exact (Nat.dvd_add_left dvd_rfl).mp hd
  · intro ha
    obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
    clear ha
    induction k with
    | zero => decide
    | succ k ih =>
      have hEq : 2 ^ (4 * (k + 1) + 2) + 1 + 15 = 16 * (2 ^ (4 * k + 2) + 1) := by ring
      have hd : 5 ∣ 2 ^ (4 * (k + 1) + 2) + 1 + 15 := by rw [hEq]; exact dvd_mul_of_dvd_right ih 16
      exact (Nat.dvd_add_left (by decide : 5 ∣ 15)).mp hd
  · intro ha
    obtain ⟨k, rfl⟩ := ha
    have hmod15 : (2 ^ (4 * k) + 1) % 15 = 2 := by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.mul_succ, pow_add]; omega
    exact ⟨by omega, by omega⟩

theorem mersenne_prime_char :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
        2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
          1 + t = 2 ^ (1 + t).factorization 2) ∧
      Set.InjOn (fun t => (1 + t).factorization 2)
        ((T.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ) := by
  intro T hT
  have hchar : ∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht hoc
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h; exact h.symm
    obtain ⟨h2, hp⟩ := prime_of_mersenne (hT t ht).1 heq
    exact ⟨h2, hp, heq⟩
  refine ⟨hchar, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxT, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyT, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hxEq := (hchar x hxT hxoc).2.2
  have hyEq := (hchar y hyT hyoc).2.2
  dsimp only at hxy; rw [hxy] at hxEq; omega

-- Family 3A: (1 + 2^a) * (1 + q^e) * ∏ (1+p) = 2^(a+1) * q^e * ∏ p
theorem single_core_two_adic :
    ∀ q e a : ℕ, ∀ S : Finset ℕ,
      q.Prime → q ≠ 2 → 1 ≤ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∑ p ∈ S, (1 + p).factorization 2) + (1 + q ^ e).factorization 2 = a + 1 ∧
      S.card + 1 ≤ a + 1 := by
  intro q e a S hq hq2 ha hS hbal
  have h12a_odd : Odd (1 + 2 ^ a) := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases this with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have h12a_not2 : ¬ 2 ∣ 1 + 2 ^ a := by rcases h12a_odd with ⟨k, hk⟩; omega
  have hqodd : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
  have hSodd : Odd (∏ p ∈ S, p) := prod_odd_of_forall_odd fun p hp =>
    (hS p hp).1.odd_of_ne_two (hS p hp).2.1
  have hrhs_not2 : ¬ 2 ∣ q ^ e * ∏ p ∈ S, p := by
    rcases hqodd.mul hSodd with ⟨k, hk⟩; omega
  have hP0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hfac := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.mul_assoc (1 + 2 ^ a), Nat.factorization_mul (by omega) (mul_ne_zero (by omega) hP0),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h12a_not2, zero_add,
    Nat.factorization_mul (by omega) hP0, Finsupp.add_apply,
    Nat.factorization_prod (g := fun p => 1 + p) (fun _ _ => by omega), Finsupp.finsetSum_apply] at hfac
  rw [Nat.mul_assoc (2 ^ (a + 1)), Nat.factorization_mul (by positivity) (mul_ne_zero hqe0 hQ0),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hrhs_not2, add_zero] at hfac
  have hsum : (∑ p ∈ S, (1 + p).factorization 2) + (1 + q ^ e).factorization 2 = a + 1 := by omega
  have h2qe : 1 ≤ (1 + q ^ e).factorization 2 := by
    have h2d : 2 ∣ 1 + q ^ e := by rcases hqodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2d
  have hScard : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum fun p hp => by
        have hpo : Odd p := (hS p hp).1.odd_of_ne_two (hS p hp).2.1
        have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  exact ⟨hsum, by omega⟩

theorem single_core_odd_dvd :
    ∀ q e a : ℕ, ∀ S : Finset ℕ,
      q.Prime → q ≠ 2 → 1 ≤ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ q ^ e * (∏ p ∈ S, p) ∧
      ∀ p ∈ S, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p := by
  intro q e a S hq hq2 ha hS hbal
  have hprod_dvd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2
  have hdvd_all : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
    rw [← Nat.mul_assoc, ← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd _
  have hcop : Nat.Coprime (∏ t ∈ S, ordCompl[2] (1 + t)) (2 ^ (a + 1)) := by
    refine Nat.coprime_prod_left_iff.mpr fun t _ => ?_
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left _).symm
  refine ⟨hcop.dvd_of_dvd_mul_left hdvd_all, ?_⟩
  intro p hp
  have hp3 : 3 ≤ p := by have := (hS p hp).1.two_le; have := (hS p hp).2.1; omega
  have hpo : Odd p := (hS p hp).1.odd_of_ne_two (hS p hp).2.1
  have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have h1f : 1 ≤ (1 + p).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  have h2le : 2 ≤ 2 ^ (1 + p).factorization 2 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1f)
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have h2oc : 2 * ordCompl[2] (1 + p) ≤ 1 + p := by
    calc 2 * ordCompl[2] (1 + p)
        ≤ 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) := Nat.mul_le_mul_right _ h2le
      _ = 1 + p := hfac
  exact ⟨h2oc, by omega⟩

theorem single_core_mersenne_tri :
    ∀ q e a : ℕ, ∀ S : Finset ℕ,
      q.Prime → q ≠ 2 → 1 ≤ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      M.card * (M.card + 3) ≤ 2 * (a + 1) := by
  intro q e a S hq hq2 ha hS hbal M
  have hsum := (single_core_two_adic q e a S hq hq2 ha hS hbal).1
  obtain ⟨hchar, hinj⟩ := mersenne_prime_char S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩)
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp htM
    exact (hchar t htS htoc).1
  have htri := distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega

theorem single_core_shift_closure :
    ∀ q e a : ℕ, ∀ S : Finset ℕ,
      q.Prime → q ≠ 2 → 1 ≤ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S := by
  intro q e a S hq _ _ hS hbal p hp r hr hr3 hrdvd
  have hprod : r ∣ 2 ^ (a + 1) * q ^ e * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (dvd_trans hrdvd (Finset.dvd_prod_of_mem _ hp)) _
  have hr2 : ¬ r ∣ 2 ^ (a + 1) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h); omega
  rcases hr.dvd_mul.mp hprod with h2q | hSp
  · rcases hr.dvd_mul.mp h2q with h2 | hqe
    · exact absurd h2 hr2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqe))
  · obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hSp
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hS s hs).1).mp hrs) ▸ hs)

-- Family 3B: (2^a + 1) * ∏ (1+p) = 2^(a + 1 - k) * D * ∏ p
theorem strip_two_adic :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      (∑ p ∈ T, (1 + p).factorization 2) = a + 1 - k ∧ T.card ≤ a + 1 - k := by
  intro D k a T hD ha hT hbal
  have h2a_not2 : ¬ 2 ∣ 2 ^ a + 1 := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega); omega
  have hTodd : Odd (∏ p ∈ T, p) := prod_odd_of_forall_odd fun p hp =>
    (hT p hp).1.odd_of_ne_two (hT p hp).2
  have hrhs_not2 : ¬ 2 ∣ D * ∏ p ∈ T, p := by
    rcases hD.mul hTodd with ⟨m, hm⟩; omega
  have hP0 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hD0 : D ≠ 0 := hD.pos.ne'
  have hfac := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (by omega) hP0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2a_not2, zero_add,
    Nat.factorization_prod (g := fun p => 1 + p) (fun _ _ => by omega), Finsupp.finsetSum_apply] at hfac
  rw [Nat.mul_assoc (2 ^ (a + 1 - k)), Nat.factorization_mul (by positivity) (mul_ne_zero hD0 hQ0),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hrhs_not2, add_zero] at hfac
  have hTcard : T.card ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
    calc T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (1 + p).factorization 2 := Finset.sum_le_sum fun p hp => by
        have hpo : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
        have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  exact ⟨hfac, hfac ▸ hTcard⟩

theorem strip_odd_dvd :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      (∏ p ∈ T, ordCompl[2] (1 + p)) ∣ D * (∏ p ∈ T, p) ∧
      ∀ p ∈ T, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p := by
  intro D k a T _ _ hT hbal
  have hprod_dvd : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ p ∈ T, (1 + p) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2
  have hdvd_all : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ 2 ^ (a + 1 - k) * (D * ∏ p ∈ T, p) := by
    rw [← Nat.mul_assoc, ← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd _
  have hcop : Nat.Coprime (∏ t ∈ T, ordCompl[2] (1 + t)) (2 ^ (a + 1 - k)) := by
    refine Nat.coprime_prod_left_iff.mpr fun t _ => ?_
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left _).symm
  refine ⟨hcop.dvd_of_dvd_mul_left hdvd_all, ?_⟩
  intro p hp
  have hp3 : 3 ≤ p := by have := (hT p hp).1.two_le; have := (hT p hp).2; omega
  have hpo : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have h1f : 1 ≤ (1 + p).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  have h2le : 2 ≤ 2 ^ (1 + p).factorization 2 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1f)
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have h2oc : 2 * ordCompl[2] (1 + p) ≤ 1 + p := by
    calc 2 * ordCompl[2] (1 + p)
        ≤ 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) := Nat.mul_le_mul_right _ h2le
      _ = 1 + p := hfac
  exact ⟨h2oc, by omega⟩

theorem strip_mersenne_tri :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      let M := T.filter (fun t => ordCompl[2] (1 + t) = 1)
      M.card * (M.card + 3) ≤ 2 * (a + 1 - k) := by
  intro D k a T hD ha hT hbal M
  have hsum := (strip_two_adic D k a T hD ha hT hbal).1
  obtain ⟨hchar, hinj⟩ := mersenne_prime_char T hT
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htT, htoc⟩ := Finset.mem_filter.mp htM
    exact (hchar t htT htoc).1
  have htri := distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ T, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ T)
  omega

theorem strip_shift_closure :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ D ∨ r ∈ T := by
  intro D k a T _ _ hT hbal p hp r hr hr3 hrdvd
  have hprod : r ∣ 2 ^ (a + 1 - k) * D * (∏ s ∈ T, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (dvd_trans hrdvd (Finset.dvd_prod_of_mem _ hp)) _
  have hr2 : ¬ r ∣ 2 ^ (a + 1 - k) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h); omega
  rcases hr.dvd_mul.mp hprod with h2D | hTp
  · rcases hr.dvd_mul.mp h2D with h2 | hD
    · exact absurd h2 hr2
    · exact Or.inl hD
  · obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hTp
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hT s hs).1).mp hrs) ▸ hs)

end Scratch1052W5B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H1 := Scratch1052W5B.strip_mersenne_tri
