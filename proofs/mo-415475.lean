import OMAStatements.S_mo_415475
import Mathlib

namespace MO415475

open Finset

lemma fac_g {i p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hi : i ≠ 0)
    (ht : q ^ t ∣ i) :
    (i * p ^ t / q ^ t).factorization p = i.factorization p + t ∧
      (i * p ^ t / q ^ t).factorization q = i.factorization q - t := by
  have hd : q ^ t ∣ i * p ^ t := dvd_mul_of_dvd_left ht _
  rw [Nat.factorization_div hd, Nat.factorization_mul hi (pow_ne_zero _ hp.ne_zero),
    hp.factorization_pow, hq.factorization_pow]
  simp [Finsupp.single_apply, hpq, hpq.symm]

lemma g_le {i p q t : ℕ} (hpq : p < q) : i * p ^ t / q ^ t ≤ i := by
  apply Nat.div_le_of_le_mul
  rw [mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hpq.le t) le_rfl

lemma g_pos {i p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hi : i ≠ 0) (ht : q ^ t ∣ i) :
    0 < i * p ^ t / q ^ t := by
  apply Nat.div_pos _ (pow_pos hq.pos _)
  calc q ^ t ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) ht
    _ ≤ i * p ^ t := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)

lemma g_mul {i j p q t s : ℕ} (hq : q.Prime) (ht : q ^ t ∣ i) (hs : q ^ s ∣ j) :
    (i * p ^ t / q ^ t) * (j * p ^ s / q ^ s) = i * j * p ^ (t + s) / q ^ (t + s) := by
  obtain ⟨a, rfl⟩ := ht
  obtain ⟨b, rfl⟩ := hs
  have h1 : q ^ t * a * p ^ t / q ^ t = a * p ^ t := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
  have h2 : q ^ s * b * p ^ s / q ^ s = b * p ^ s := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
  have h3 : q ^ t * a * (q ^ s * b) * p ^ (t + s) / q ^ (t + s) = a * b * p ^ (t + s) := by
    rw [show q ^ t * a * (q ^ s * b) * p ^ (t + s) = q ^ (t + s) * (a * b * p ^ (t + s)) by ring,
      Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
  rw [h1, h2, h3]; ring

theorem sol : type_of% @OMA.S_mo_415475.main := by
  intro N hN v count hmax hmin p q hp hq hpq
  by_contra hlt
  push_neg at hlt
  have hpq' : p ≠ q := hpq.ne
  have hmem : ∀ w (ij : ℕ × ℕ), ij ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun ij : ℕ × ℕ => ij.1 * ij.2 = w)
      ↔ (1 ≤ ij.1 ∧ ij.1 ≤ N) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ N) ∧ ij.1 * ij.2 = w := by
    intro w ij; simp [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]
  -- v ≠ 0
  have hv : v ≠ 0 := by
    rintro rfl
    have h1 := hmax 1
    have h0 : count 0 = 0 := by
      show Finset.card _ = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ij hij
      simp only [Finset.mem_product, Finset.mem_Icc] at hij
      exact Nat.mul_ne_zero (by omega) (by omega)
    have h11 : 0 < count 1 := by
      show 0 < Finset.card _
      apply Finset.card_pos.2
      exact ⟨(1, 1), (hmem 1 (1, 1)).2 ⟨⟨le_rfl, hN⟩, ⟨le_rfl, hN⟩, rfl⟩⟩
    omega
  set ep := v.factorization p with hep
  set eq := v.factorization q with heq
  set d := eq - ep with hd
  have hd0 : d ≠ 0 := by omega
  set m := v * p ^ d / q ^ d with hm
  have hmv : m < v := by
    rw [hm, Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)]
    have := Nat.pow_lt_pow_left hpq hd0
    have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv
    nlinarith
  have hlt2 := hmin m hmv
  let T : ℕ → ℕ := fun i =>
    (i.factorization p + i.factorization q - ep) - (i.factorization p + i.factorization q - eq)
  let F : ℕ × ℕ → ℕ × ℕ := fun ij =>
    (ij.1 * p ^ T ij.1 / q ^ T ij.1, ij.2 * p ^ (d - T ij.1) / q ^ (d - T ij.1))
  -- basic facts about a pair
  have facts : ∀ ij : ℕ × ℕ, (1 ≤ ij.1 ∧ ij.1 ≤ N) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ N) ∧ ij.1 * ij.2 = v →
      ij.1 ≠ 0 ∧ ij.2 ≠ 0 ∧ T ij.1 ≤ ij.1.factorization q ∧ d - T ij.1 ≤ ij.2.factorization q ∧
        T ij.1 ≤ d ∧ q ^ T ij.1 ∣ ij.1 ∧ q ^ (d - T ij.1) ∣ ij.2 := by
    rintro ij ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩
    have hi : ij.1 ≠ 0 := by omega
    have hj : ij.2 ≠ 0 := by omega
    have hf := Nat.factorization_mul hi hj
    rw [h3] at hf
    have fp : ep = ij.1.factorization p + ij.2.factorization p := by
      rw [hep, hf]; rfl
    have fq : eq = ij.1.factorization q + ij.2.factorization q := by
      rw [heq, hf]; rfl
    have hT : T ij.1 = (ij.1.factorization p + ij.1.factorization q - ep) -
        (ij.1.factorization p + ij.1.factorization q - eq) := rfl
    have a1 : T ij.1 ≤ ij.1.factorization q := by omega
    have a2 : d - T ij.1 ≤ ij.2.factorization q := by omega
    refine ⟨hi, hj, a1, a2, by omega, ?_, ?_⟩
    · exact (hq.pow_dvd_iff_le_factorization hi).2 a1
    · exact (hq.pow_dvd_iff_le_factorization hj).2 a2
  have key : count v ≤ count m := by
    show Finset.card _ ≤ Finset.card _
    apply Finset.card_le_card_of_injOn F
    · intro ij hij
      rw [Finset.mem_coe, hmem] at hij
      rw [Finset.mem_coe, hmem]
      obtain ⟨hi, hj, -, -, htd, hdi, hdj⟩ := facts ij hij
      obtain ⟨⟨h1, h1N⟩, ⟨h2, h2N⟩, h3⟩ := hij
      refine ⟨⟨g_pos hp hq hi hdi, (g_le hpq).trans h1N⟩,
        ⟨g_pos hp hq hj hdj, (g_le hpq).trans h2N⟩, ?_⟩
      show ij.1 * p ^ T ij.1 / q ^ T ij.1 * (ij.2 * p ^ (d - T ij.1) / q ^ (d - T ij.1)) = m
      rw [g_mul hq hdi hdj, h3, show T ij.1 + (d - T ij.1) = d by omega]
    · intro a ha b hb hab
      rw [Finset.mem_coe, hmem] at ha hb
      obtain ⟨hai, haj, ha1, -, -, hda, -⟩ := facts a ha
      obtain ⟨hbi, hbj, hb1, -, -, hdb, -⟩ := facts b hb
      have h1 : a.1 * p ^ T a.1 / q ^ T a.1 = b.1 * p ^ T b.1 / q ^ T b.1 := congrArg Prod.fst hab
      obtain ⟨ap, aq⟩ := fac_g hp hq hpq' hai hda
      obtain ⟨bp, bq⟩ := fac_g hp hq hpq' hbi hdb
      rw [h1] at ap aq
      have hTa : T a.1 = (a.1.factorization p + a.1.factorization q - ep) -
          (a.1.factorization p + a.1.factorization q - eq) := rfl
      have hTb : T b.1 = (b.1.factorization p + b.1.factorization q - ep) -
          (b.1.factorization p + b.1.factorization q - eq) := rfl
      have hT : T a.1 = T b.1 := by omega
      rw [hT] at h1 hda
      have e1 : a.1 * p ^ T b.1 = b.1 * p ^ T b.1 :=
        (Nat.div_left_inj (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_left hdb _)).1 h1
      have e2 : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) e1
      have e3 : a.2 = b.2 := by
        have := ha.2.2.trans hb.2.2.symm
        rw [e2] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hbi) this
      exact Prod.ext e2 e3
  omega

end MO415475

theorem OMA.solution : type_of% @OMA.S_mo_415475.main := MO415475.sol
