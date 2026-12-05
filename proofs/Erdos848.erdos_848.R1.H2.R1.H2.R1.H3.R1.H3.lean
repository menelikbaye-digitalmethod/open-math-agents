import OMAReductions.R_Erdos848_erdos_848_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

namespace OMA.E848H3
open Finset

lemma primes_sparse (N : ℕ) (hN : 2 ^ 2300 ≤ N) :
    1100 * (Nat.primesLE N).card ≤ N := by
  let S := (Nat.primesLE N).filter (fun p => p < 2 ^ 2210)
  let L := (Nat.primesLE N).filter (fun p => ¬ p < 2 ^ 2210)
  have hcard : (Nat.primesLE N).card = S.card + L.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun p => p < 2 ^ 2210)]
  have hS : S.card ≤ 2 ^ 2210 := by
    calc S.card ≤ (Finset.range (2 ^ 2210)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact hp.2
      _ = 2 ^ 2210 := Finset.card_range _
  have hL_pow : 2 ^ (2210 * L.card) ≤ 2 ^ (2 * N) := by
    calc 2 ^ (2210 * L.card)
        = (2 ^ 2210) ^ L.card := by rw [pow_mul]
      _ = ∏ _ ∈ L, 2 ^ 2210 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ L, p := by
          apply Finset.prod_le_prod'
          intro p hp
          simp only [L, Finset.mem_filter, not_lt] at hp
          exact hp.2
      _ ≤ ∏ p ∈ Nat.primesLE N, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · exact Finset.filter_subset _ _
          · intro p hp _
            exact (Nat.prime_of_mem_primesLE hp).one_le
      _ = primorial N := (primorial_eq_prod_primesLE N).symm
      _ ≤ 4 ^ N := primorial_le_four_pow N
      _ = (2 ^ 2) ^ N := by norm_num
      _ = 2 ^ (2 * N) := by rw [← pow_mul]
  have hL_mul : 2210 * L.card ≤ 2 * N :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hL_pow
  have hL : 1105 * L.card ≤ N := by omega
  have hpow : 243100 * 2 ^ 2210 ≤ N := by
    have h1 : 243100 ≤ 2 ^ 18 := by norm_num
    have h2 : 2 ^ 18 ≤ 2 ^ 90 := by norm_num
    have h90 : (2300 : ℕ) = 90 + 2210 := by omega
    calc 243100 * 2 ^ 2210 ≤ 2 ^ 18 * 2 ^ 2210 := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ 90 * 2 ^ 2210 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (90 + 2210) := (pow_add 2 90 2210).symm
      _ = 2 ^ 2300 := by rw [← h90]
      _ ≤ N := hN
  have hS_mul : 243100 * S.card ≤ N :=
    le_trans (Nat.mul_le_mul_left 243100 hS) hpow
  rw [hcard]
  omega

lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) :
    ¬ p * p ∣ a * b + 1 := by
  intro hd
  have hd1 : p ∣ a * b + 1 := dvd_trans (dvd_mul_left p p) hd
  have hd2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have h1 : p ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
  exact hp.not_dvd_one h1

lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c := by
  have hcop_p : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hpb).symm
  have hcop : Nat.Coprime b (p * p) := hcop_p.mul_right hcop_p
  let M := p * p
  have hM : 0 < M := mul_pos hp.pos hp.pos
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime b hcop
  let cZ : ZMod M := -(u⁻¹ : (ZMod M)ˣ)
  refine ⟨cZ.val, ZMod.val_lt cZ, ?_⟩
  intro a
  rw [← ZMod.natCast_eq_zero_iff]
  have hb : (b : ZMod M) = (u : ZMod M) := (ZMod.coe_unitOfCoprime b hcop).symm
  have hc : (cZ.val : ZMod M) = cZ := ZMod.natCast_zmod_val cZ
  constructor
  · intro h
    have hZ : (a : ZMod M) * (u : ZMod M) + 1 = 0 := by
      simpa [hb] using h
    have haZ : (a : ZMod M) = cZ := by
      calc (a : ZMod M) = ((a : ZMod M) * (u : ZMod M)) * (u⁻¹ : (ZMod M)ˣ) := by
            simp [mul_assoc]
        _ = (-1) * (u⁻¹ : (ZMod M)ˣ) := by
            rw [eq_neg_of_add_eq_zero_left hZ]
        _ = cZ := by simp [cZ]
    have hval : ((a : ZMod M)).val = cZ.val := congrArg ZMod.val haZ
    simpa [ZMod.val_natCast] using hval
  · intro h
    have haZ : (a : ZMod M) = (cZ.val : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff']
      rw [h, Nat.mod_eq_of_lt (ZMod.val_lt cZ)]
    push_cast
    rw [haZ, hc, hb]
    simp [cZ]

lemma not_four_dvd_sq_add_one (a : ℕ) : ¬ 2 * 2 ∣ a * a + 1 := by
  intro h
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k) + 1 = 4 * (k * k) + 1 := by ring
    omega
  · have : (2 * k + 1) * (2 * k + 1) + 1 = 4 * (k * k + k) + 2 := by ring
    omega

lemma not_25_dvd_sq_add_one_of_isStar {a : ℕ} (ha : a % 25 ≠ 7 ∧ a % 25 ≠ 18) :
    ¬ 5 * 5 ∣ a * a + 1 := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have h1 : (a % 25 * (a % 25) + 1) % 25 = (a * a + 1) % 25 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [← h1] at h
  have hlt : a % 25 < 25 := Nat.mod_lt a (by norm_num)
  have hdec : ∀ r : Fin 25, r.1 ≠ 7 → r.1 ≠ 18 → (r.1 * r.1 + 1) % 25 ≠ 0 := by decide
  exact hdec ⟨a % 25, hlt⟩ ha.1 ha.2 h

lemma prime_mod_four_eq_one_of_dvd_sq_add_one {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ a * a + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a * a + 1) p).mpr hd
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p), ?_⟩
    push_cast at hZ
    exact (eq_neg_of_add_eq_zero_left hZ).symm
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  · omega

lemma sq_add_one_mod_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r : ℕ, r < p * p ∧ ∀ a : ℕ, p * p ∣ a * a + 1 →
      a % (p * p) = r ∨ a % (p * p) = p * p - r := by
  by_cases hex : ∃ a₀ : ℕ, p * p ∣ a₀ * a₀ + 1
  · rcases hex with ⟨a₀, ha₀⟩
    let M := p * p
    have hM : 0 < M := mul_pos hp.pos hp.pos
    let r := a₀ % M
    have hr_lt : r < M := Nat.mod_lt a₀ hM
    have hr_dvd : M ∣ r * r + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at ha₀ ⊢
      simpa [r, Nat.add_mod, Nat.mul_mod] using ha₀
    have hpr : ¬ p ∣ r := by
      intro hdiv
      exact not_sq_dvd_of_dvd hp hdiv (by simpa [mul_comm] using hr_dvd)
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exfalso; apply hpr; rw [h0]; exact dvd_zero p
      · exact hpos
    refine ⟨r, hr_lt, ?_⟩
    intro a ha
    have haZ : ((p : ℤ) * (p : ℤ)) ∣ ((a : ℤ) * (a : ℤ) + 1) := by
      exact_mod_cast ha
    have hrZ : ((p : ℤ) * (p : ℤ)) ∣ ((r : ℤ) * (r : ℤ) + 1) := by
      exact_mod_cast hr_dvd
    have hdiff : ((p : ℤ) * (p : ℤ)) ∣ ((a : ℤ) - (r : ℤ)) * ((a : ℤ) + (r : ℤ)) := by
      have heq : ((a : ℤ) - (r : ℤ)) * ((a : ℤ) + (r : ℤ)) =
          ((a : ℤ) * (a : ℤ) + 1) - ((r : ℤ) * (r : ℤ) + 1) := by ring
      rw [heq]
      exact dvd_sub haZ hrZ
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_not_both : ¬ ((p : ℤ) ∣ (a : ℤ) - (r : ℤ) ∧ (p : ℤ) ∣ (a : ℤ) + (r : ℤ)) := by
      rintro ⟨h1, h2⟩
      have h2r : (p : ℤ) ∣ 2 * (r : ℤ) := by
        have heq : 2 * (r : ℤ) = ((a : ℤ) + (r : ℤ)) - ((a : ℤ) - (r : ℤ)) := by ring
        rw [heq]
        exact dvd_sub h2 h1
      have hp2Z : ¬ (p : ℤ) ∣ 2 := by
        intro hd2
        have hd2N : p ∣ 2 := Int.ofNat_dvd.mp hd2
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2N
        have hge : 2 ≤ p := hp.two_le
        exact hp2 (le_antisymm hle hge)
      rcases hpZ.dvd_or_dvd h2r with h | h
      · exact hp2Z h
      · exact hpr (Int.ofNat_dvd.mp h)
    have hcases : ((p : ℤ) * (p : ℤ)) ∣ (a : ℤ) - (r : ℤ) ∨
        ((p : ℤ) * (p : ℤ)) ∣ (a : ℤ) + (r : ℤ) := by
      have hp_dvd_prod : (p : ℤ) ∣ ((a : ℤ) - (r : ℤ)) * ((a : ℤ) + (r : ℤ)) :=
        dvd_trans (dvd_mul_left (p : ℤ) (p : ℤ)) hdiff
      rcases hpZ.dvd_or_dvd hp_dvd_prod with h1 | h2
      · left
        have hnot2 : ¬ (p : ℤ) ∣ (a : ℤ) + (r : ℤ) := fun h2 => hp_not_both ⟨h1, h2⟩
        rcases h1 with ⟨k, hk⟩
        rw [hk] at hdiff
        have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hdiff' : (p : ℤ) ∣ k * ((a : ℤ) + (r : ℤ)) := by
          have : (p : ℤ) * k * ((a : ℤ) + (r : ℤ)) = (p : ℤ) * (k * ((a : ℤ) + (r : ℤ))) := by ring
          rw [this] at hdiff
          exact (mul_dvd_mul_iff_left hp_ne).mp hdiff
        rcases hpZ.dvd_or_dvd hdiff' with hk_dvd | h2
        · rw [hk]
          exact mul_dvd_mul_left (p : ℤ) hk_dvd
        · exact absurd h2 hnot2
      · right
        have hnot1 : ¬ (p : ℤ) ∣ (a : ℤ) - (r : ℤ) := fun h1 => hp_not_both ⟨h1, h2⟩
        rcases h2 with ⟨k, hk⟩
        rw [hk] at hdiff
        have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hdiff' : (p : ℤ) ∣ ((a : ℤ) - (r : ℤ)) * k := by
          have : ((a : ℤ) - (r : ℤ)) * ((p : ℤ) * k) = (p : ℤ) * (((a : ℤ) - (r : ℤ)) * k) := by ring
          rw [this] at hdiff
          exact (mul_dvd_mul_iff_left hp_ne).mp hdiff
        rcases hpZ.dvd_or_dvd hdiff' with h1 | hk_dvd
        · exact absurd h1 hnot1
        · rw [hk]
          exact mul_dvd_mul_left (p : ℤ) hk_dvd
    rcases hcases with hsub | hadd
    · left
      rcases hsub with ⟨k, hk⟩
      have hmodZ : (a : ℤ) % (M : ℤ) = (r : ℤ) % (M : ℤ) := by
        have haeq : (a : ℤ) = (r : ℤ) + (M : ℤ) * k := by
          dsimp [M]; linarith
        rw [haeq, Int.add_mul_emod_self_left]
      have hmodN : ((a % M : ℕ) : ℤ) = ((r : ℕ) : ℤ) := by
        have hr_mod : (r : ℤ) % (M : ℤ) = (r : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)
        rw [Int.natCast_emod, hmodZ, hr_mod]
      exact Int.ofNat.inj hmodN
    · right
      have haddN : M ∣ a + r := by
        exact_mod_cast hadd
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hr_lt] at haddN
      have ham : a % M < M := Nat.mod_lt a hM
      have hsum_pos : 0 < a % M + r := by omega
      have hsum_lt : a % M + r < 2 * M := by omega
      rcases Nat.dvd_of_mod_eq_zero haddN with ⟨k, hk⟩
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      dsimp [M] at hk
      omega
  · refine ⟨0, mul_pos hp.pos hp.pos, ?_⟩
    intro a ha
    exact absurd ⟨a, ha⟩ hex

lemma card_filter_mod_le_rat (N M : ℕ) (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ a b, P a → P b → a % M = b % M) :
    (((Icc 1 N).filter P).card : ℚ) ≤ (N : ℚ) / (M : ℚ) + 1 := by
  let S := (Icc 1 N).filter P
  have hinj : Set.InjOn (fun a => a / M) (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    have hmod := huniq a b ha.2 hb.2
    have h1 := Nat.div_add_mod a M
    have h2 := Nat.div_add_mod b M
    rw [hab, hmod] at h1
    omega
  have hsub : S.image (fun a => a / M) ⊆ range (N / M + 1) := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨a, ha, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right ha.1.2
  have hcard_le : S.card ≤ N / M + 1 := by
    calc S.card = (S.image (fun a => a / M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (N / M + 1)).card := Finset.card_le_card hsub
      _ = N / M + 1 := Finset.card_range _
  have hnat : M * S.card ≤ N + M := by
    calc M * S.card ≤ M * (N / M + 1) := Nat.mul_le_mul_left M hcard_le
      _ = M * (N / M) + M := by ring
      _ ≤ N + M := Nat.add_le_add_right (Nat.mul_div_le N M) M
  have hrat : (M : ℚ) * (S.card : ℚ) ≤ (N : ℚ) + (M : ℚ) := by exact_mod_cast hnat
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have h1 : (S.card : ℚ) ≤ ((N : ℚ) + (M : ℚ)) / (M : ℚ) :=
    (le_div_iff₀ hMq).mpr (by linarith)
  have h2 : ((N : ℚ) + (M : ℚ)) / (M : ℚ) = (N : ℚ) / (M : ℚ) + 1 := by
    field_simp
  linarith

lemma sum_inv_sq_tail (B M : ℕ) (hB : 2 ≤ B) :
    ∑ n ∈ (range M).filter (fun n => B ≤ n), (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / ((B : ℚ) - 1) := by
  by_cases hMB : M ≤ B
  · have hemp : (range M).filter (fun n => B ≤ n) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    have hBq : (1 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 1 < B)
    positivity
  · push Not at hMB
    have hfilter : (range M).filter (fun n => B ≤ n) = Ico B M := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfilter, Finset.sum_Ico_eq_sum_range]
    have hle : ∑ k ∈ range (M - B), (1 : ℚ) / ((B + k : ℕ) : ℚ) ^ 2 ≤
        ∑ k ∈ range (M - B), ((1 : ℚ) / ((B - 1 + k : ℕ) : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ)) := by
      apply Finset.sum_le_sum
      intro k _
      have h1 : (2 : ℚ) ≤ ((B + k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ B + k)
      have h2 : ((B - 1 + k : ℕ) : ℚ) = ((B + k : ℕ) : ℚ) - 1 := by
        have hB1 : 1 ≤ B := by omega
        push_cast [hB1]
        ring
      rw [h2]
      have hx0 : ((B + k : ℕ) : ℚ) ≠ 0 := by linarith
      have hx1 : ((B + k : ℕ) : ℚ) - 1 ≠ 0 := by linarith
      have hid : (1 : ℚ) / (((B + k : ℕ) : ℚ) - 1) - 1 / ((B + k : ℕ) : ℚ) =
          1 / (((B + k : ℕ) : ℚ) * (((B + k : ℕ) : ℚ) - 1)) := by
        field_simp
        ring
      rw [hid]
      have hpos : (0 : ℚ) < ((B + k : ℕ) : ℚ) * (((B + k : ℕ) : ℚ) - 1) := by nlinarith
      apply one_div_le_one_div_of_le hpos
      nlinarith
    refine le_trans hle ?_
    have htel : ∑ k ∈ range (M - B), ((1 : ℚ) / ((B - 1 + k : ℕ) : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ)) =
        (1 : ℚ) / ((B - 1 : ℕ) : ℚ) - (1 : ℚ) / ((B - 1 + (M - B) : ℕ) : ℚ) := by
      have heq : ∀ k, (1 : ℚ) / ((B + k : ℕ) : ℚ) = (1 : ℚ) / ((B - 1 + (k + 1) : ℕ) : ℚ) := by
        intro k
        have : B + k = B - 1 + (k + 1) := by omega
        rw [this]
      simp_rw [heq]
      rw [Finset.sum_range_sub' (fun k => (1 : ℚ) / ((B - 1 + k : ℕ) : ℚ)) (M - B)]
      simp
    rw [htel]
    have hB1 : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by
      have : 1 ≤ B := by omega
      push_cast [this]
      ring
    rw [hB1]
    have hnonneg : (0 : ℚ) ≤ 1 / ((B - 1 + (M - B) : ℕ) : ℚ) := by positivity
    linarith

def invSqCeil (p : ℕ) : ℕ := (1000000 + p * p - 1) / (p * p)

lemma inv_sq_le_invSqCeil {p : ℕ} (hp : 0 < p) :
    (1 : ℚ) / (p : ℚ) ^ 2 ≤ (invSqCeil p : ℚ) / 1000000 := by
  have hp2 : 0 < p * p := mul_pos hp hp
  have hnat : 1000000 ≤ invSqCeil p * (p * p) := by
    have hdiv := Nat.div_add_mod (1000000 + p * p - 1) (p * p)
    have hmod : (1000000 + p * p - 1) % (p * p) < p * p := Nat.mod_lt _ hp2
    dsimp [invSqCeil]
    rw [mul_comm]
    omega
  have hrat : (1000000 : ℚ) ≤ (invSqCeil p : ℚ) * ((p : ℚ) ^ 2) := by
    have : (1000000 : ℚ) ≤ (invSqCeil p : ℚ) * ((p : ℚ) * (p : ℚ)) := by exact_mod_cast hnat
    linarith
  have hpq : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpq (by norm_num)]
  linarith

lemma sum_prime_odd_no5 (M : ℕ) :
    ∑ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ≠ 5), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 171 / 1000 := by
  let S := (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ≠ 5)
  let L100 : List ℕ :=
    [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  have hnodup : L100.Nodup := by decide
  let P100 : Finset ℕ := ⟨L100, hnodup⟩
  have hsplit : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 =
      ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2 +
      ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hsub100 : S.filter (· < 100) ⊆ P100 := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
    rcases hp with ⟨⟨⟨_, hp_prime⟩, hp3, hp5⟩, hp100⟩
    have h2 : p % 2 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have h3 : p = 3 ∨ p % 3 ≠ 0 := by
      by_cases hm : p % 3 = 0
      · left
        rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
      · right; exact hm
    have h5 : p % 5 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have h7 : p = 7 ∨ p % 7 ≠ 0 := by
      by_cases hm : p % 7 = 0
      · left
        rcases hp_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
      · right; exact hm
    have hdec : (List.range 100).all (fun r =>
        !(decide (3 ≤ r ∧ r ≠ 5 ∧ r % 2 ≠ 0 ∧ (r = 3 ∨ r % 3 ≠ 0) ∧
          r % 5 ≠ 0 ∧ (r = 7 ∨ r % 7 ≠ 0))) || decide (r ∈ L100)) = true := by decide
    have hmem := List.all_eq_true.mp hdec p (List.mem_range.mpr hp100)
    have hcond : decide (3 ≤ p ∧ p ≠ 5 ∧ p % 2 ≠ 0 ∧ (p = 3 ∨ p % 3 ≠ 0) ∧
        p % 5 ≠ 0 ∧ (p = 7 ∨ p % 7 ≠ 0)) = true :=
      decide_eq_true ⟨hp3, hp5, h2, h3, h5, h7⟩
    simp only [hcond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
    exact Finset.mem_mk.mpr (Multiset.mem_coe.mpr hmem)
  have h1 : ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 160890 / 1000000 := by
    calc ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ P100, (1 : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub100
          intro _ _ _; positivity
      _ ≤ ∑ p ∈ P100, (invSqCeil p : ℚ) / 1000000 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : 0 < p := by
            have hall : L100.all (fun q => decide (0 < q)) = true := by decide
            have hq := List.all_eq_true.mp hall p (Multiset.mem_coe.mp (Finset.mem_mk.mp hp))
            exact decide_eq_true_eq.mp hq
          exact inv_sq_le_invSqCeil hp0
      _ = ((∑ p ∈ P100, invSqCeil p : ℕ) : ℚ) / 1000000 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Nat.cast_sum]
      _ ≤ 160890 / 1000000 := by
          have hsum : ∑ p ∈ P100, invSqCeil p = (L100.map invSqCeil).sum := by
            change (Multiset.map invSqCeil (L100 : Multiset ℕ)).sum = (L100.map invSqCeil).sum
            rw [Multiset.map_coe, Multiset.sum_coe]
          have hdec : (L100.map invSqCeil).sum ≤ 160890 := by decide
          rw [hsum]
          gcongr
          exact_mod_cast hdec
  have h2 : ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 99 := by
    calc ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ (range (M + 1)).filter (fun p => 100 ≤ p), (1 : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [S, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range] at hp ⊢
            exact ⟨Nat.lt_succ_of_le hp.1.1.1, Nat.le_of_not_lt hp.2⟩
          · intro _ _ _; positivity
      _ ≤ 1 / ((100 : ℚ) - 1) := sum_inv_sq_tail 100 (M + 1) (by norm_num)
      _ = 1 / 99 := by norm_num
  change ∑ p ∈ S, _ ≤ _
  linarith

lemma sum_prime_odd (M : ℕ) :
    ∑ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 211 / 1000 := by
  let S := (Nat.primesLE M).filter (fun p => 3 ≤ p)
  have hsplit : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 =
      ∑ p ∈ S.filter (· = 5), (1 : ℚ) / (p : ℚ) ^ 2 +
      ∑ p ∈ S.filter (· ≠ 5), (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h5 : ∑ p ∈ S.filter (· = 5), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 25 := by
    calc ∑ p ∈ S.filter (· = 5), (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ ({5} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
            exact hp.2
          · intro _ _ _; positivity
      _ = 1 / 25 := by norm_num
  have hne5 : S.filter (· ≠ 5) = (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ≠ 5) := by
    ext p
    simp only [S, Finset.mem_filter]
    tauto
  have hno5 := sum_prime_odd_no5 M
  change ∑ p ∈ S, _ ≤ _
  rw [hsplit, hne5]
  linarith

lemma sum_prime_1mod4 (M : ℕ) :
    ∑ p ∈ (Nat.primesLE M).filter (fun p => 13 ≤ p ∧ p % 4 = 1), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 156 / 10000 := by
  let S := (Nat.primesLE M).filter (fun p => 13 ≤ p ∧ p % 4 = 1)
  let L100 : List ℕ := [13, 17, 29, 37, 41, 53, 61, 73, 89, 97]
  have hnodup : L100.Nodup := by decide
  let P100 : Finset ℕ := ⟨L100, hnodup⟩
  have hsplit : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 =
      ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2 +
      ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hsub100 : S.filter (· < 100) ⊆ P100 := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
    rcases hp with ⟨⟨⟨_, hp_prime⟩, hp13, hp4⟩, hp100⟩
    have h2 : p % 2 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have h3 : p % 3 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have h5 : p % 5 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have h7 : p % 7 ≠ 0 := by
      intro hm
      rcases hp_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    have hdec : (List.range 100).all (fun r =>
        !(decide (13 ≤ r ∧ r % 4 = 1 ∧ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0)) ||
          decide (r ∈ L100)) = true := by decide
    have hmem := List.all_eq_true.mp hdec p (List.mem_range.mpr hp100)
    have hcond : decide (13 ≤ p ∧ p % 4 = 1 ∧ p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0) = true :=
      decide_eq_true ⟨hp13, hp4, h2, h3, h5, h7⟩
    simp only [hcond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
    exact Finset.mem_mk.mpr (Multiset.mem_coe.mpr hmem)
  have h1 : ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 12950 / 1000000 := by
    calc ∑ p ∈ S.filter (· < 100), (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ P100, (1 : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub100
          intro _ _ _; positivity
      _ ≤ ∑ p ∈ P100, (invSqCeil p : ℚ) / 1000000 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : 0 < p := by
            have hall : L100.all (fun q => decide (0 < q)) = true := by decide
            have hq := List.all_eq_true.mp hall p (Multiset.mem_coe.mp (Finset.mem_mk.mp hp))
            exact decide_eq_true_eq.mp hq
          exact inv_sq_le_invSqCeil hp0
      _ = ((∑ p ∈ P100, invSqCeil p : ℕ) : ℚ) / 1000000 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Nat.cast_sum]
      _ ≤ 12950 / 1000000 := by
          have hsum : ∑ p ∈ P100, invSqCeil p = (L100.map invSqCeil).sum := by
            change (Multiset.map invSqCeil (L100 : Multiset ℕ)).sum = (L100.map invSqCeil).sum
            rw [Multiset.map_coe, Multiset.sum_coe]
          have hdec : (L100.map invSqCeil).sum ≤ 12950 := by decide
          rw [hsum]
          gcongr
          exact_mod_cast hdec
  have h2 : ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (4 * 97) := by
    let m := M / 4 + 1
    let T := (range m).image (fun i => 4 * (25 + i) + 1)
    have hsub : S.filter (fun p => ¬ p < 100) ⊆ T := by
      intro p hp
      simp only [S, Finset.mem_filter, Nat.mem_primesLE, not_lt] at hp
      simp only [T, Finset.mem_image, Finset.mem_range]
      refine ⟨p / 4 - 25, ?_, ?_⟩
      · have hle : p ≤ M := hp.1.1.1
        have hge : 100 ≤ p := hp.2
        omega
      · have hmod : p % 4 = 1 := hp.1.2.2
        have hge : 100 ≤ p := hp.2
        omega
    have hinj : Set.InjOn (fun i => 4 * (25 + i) + 1) (range m : Set ℕ) := by
      intro i _ j _ hij
      dsimp only at hij
      omega
    calc ∑ p ∈ S.filter (fun p => ¬ p < 100), (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ T, (1 : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _; positivity
      _ = ∑ i ∈ range m, (1 : ℚ) / ((4 * (25 + i) + 1 : ℕ) : ℚ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ i ∈ range m, ((1 / 4 : ℚ) * (1 / ((4 * (25 + i) - 3 : ℕ) : ℚ) -
            1 / ((4 * (25 + i) + 1 : ℕ) : ℚ))) := by
          apply Finset.sum_le_sum
          intro i _
          have hpos1 : (0 : ℚ) < ((4 * (25 + i) - 3 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < 4 * (25 + i) - 3)
          have hpos2 : (0 : ℚ) < ((4 * (25 + i) + 1 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < 4 * (25 + i) + 1)
          have hdiff : ((4 * (25 + i) + 1 : ℕ) : ℚ) - ((4 * (25 + i) - 3 : ℕ) : ℚ) = 4 := by
            have hle : 3 ≤ 4 * (25 + i) := by omega
            push_cast [hle]
            ring
          have hid : (1 / 4 : ℚ) * (1 / ((4 * (25 + i) - 3 : ℕ) : ℚ) -
              1 / ((4 * (25 + i) + 1 : ℕ) : ℚ)) =
              1 / (((4 * (25 + i) - 3 : ℕ) : ℚ) * ((4 * (25 + i) + 1 : ℕ) : ℚ)) := by
            have h1 : ((4 * (25 + i) - 3 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos1
            have h2 : ((4 * (25 + i) + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos2
            field_simp
            linarith
          rw [hid]
          apply one_div_le_one_div_of_le
          · positivity
          · have hle : ((4 * (25 + i) - 3 : ℕ) : ℚ) ≤ ((4 * (25 + i) + 1 : ℕ) : ℚ) := by
              linarith
            nlinarith
      _ = (1 / 4 : ℚ) * ∑ i ∈ range m, (1 / ((4 * (25 + i) - 3 : ℕ) : ℚ) -
            1 / ((4 * (25 + i) + 1 : ℕ) : ℚ)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 4 : ℚ) * (1 / ((4 * 25 - 3 : ℕ) : ℚ) - 1 / ((4 * (25 + m) - 3 : ℕ) : ℚ)) := by
          have heq : ∀ i, 4 * (25 + i) + 1 = 4 * (25 + (i + 1)) - 3 := by
            intro i; omega
          simp_rw [heq]
          rw [Finset.sum_range_sub' (fun i => (1 : ℚ) / ((4 * (25 + i) - 3 : ℕ) : ℚ)) m]
      _ ≤ 1 / (4 * 97) := by
          have hnonneg : (0 : ℚ) ≤ 1 / ((4 * (25 + m) - 3 : ℕ) : ℚ) := by positivity
          have h97 : ((4 * 25 - 3 : ℕ) : ℚ) = 97 := by norm_num
          rw [h97]
          linarith
  change ∑ p ∈ S, _ ≤ _
  linarith

lemma card_c7_lower (N : ℕ) :
    (N : ℚ) ≤ 25 * (((Icc 1 N).filter (fun a => a % 25 = 7)).card : ℚ) + 24 := by
  have hsub : (range (N / 25)).image (fun k => 25 * k + 7) ⊆ (Icc 1 N).filter (fun a => a % 25 = 7) := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    have hmul : 25 * (k + 1) ≤ 25 * (N / 25) := Nat.mul_le_mul_left 25 hk
    have hdiv := Nat.mul_div_le N 25
    omega
  have hinj : Set.InjOn (fun k => 25 * k + 7) (range (N / 25) : Set ℕ) := by
    intro i _ j _ hij
    dsimp only at hij
    omega
  have hcard : N / 25 ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
    calc N / 25 = (range (N / 25)).card := (Finset.card_range _).symm
      _ = ((range (N / 25)).image (fun k => 25 * k + 7)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := Finset.card_le_card hsub
  have hnat : N ≤ 25 * ((Icc 1 N).filter (fun a => a % 25 = 7)).card + 24 := by
    have hmod : N % 25 < 25 := Nat.mod_lt N (by norm_num)
    have hdiv := Nat.div_add_mod N 25
    omega
  exact_mod_cast hnat

/- Part 2: Elementary helpers -/

lemma prime_le_N_of_sq_dvd {N p a b : ℕ} (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hd : p * p ∣ a * b + 1) : p ≤ N := by
  have hle : p * p ≤ a * b + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hlt : p * p < (N + 1) * (N + 1) := by nlinarith
  by_contra h
  push Not at h
  nlinarith

lemma not_25_dvd_of_mod25_7_or_18 {a b : ℕ} (ha : a % 25 = 7 ∨ a % 25 = 18)
    (hb : b % 25 ≠ 7 ∧ b % 25 ≠ 18) : ¬ 5 * 5 ∣ a * b + 1 := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have h1 : (a % 25 * (b % 25) + 1) % 25 = (a * b + 1) % 25 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [← h1] at h
  have hdec : ∀ x y : Fin 25, (x.1 = 7 ∨ x.1 = 18) → y.1 ≠ 7 → y.1 ≠ 18 →
      (x.1 * y.1 + 1) % 25 ≠ 0 := by decide
  exact hdec ⟨a % 25, Nat.mod_lt a (by norm_num)⟩ ⟨b % 25, Nat.mod_lt b (by norm_num)⟩
    ha hb.1 hb.2 h

lemma prime_ge_13_of_mod4_eq_1_ne_5 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : p ≠ 5) :
    13 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hdec : ∀ r : Fin 13, 2 ≤ r.1 → r.1 % 4 = 1 → r.1 ≠ 5 → r.1 % 3 = 0 := by decide
  have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (hdec ⟨p, hlt⟩ hp.two_le hp4 hp5)
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega

lemma not_four_dvd_of_b_even {a b : ℕ} (hb : b % 2 = 0) : ¬ 2 * 2 ∣ a * b + 1 := by
  intro h
  have hb2 : b = 2 * (b / 2) := by omega
  rw [hb2] at h
  have hmul : a * (2 * (b / 2)) = 2 * (a * (b / 2)) := by ring
  rw [hmul] at h
  have h2 : 2 ∣ 2 * (a * (b / 2)) + 1 := dvd_trans (dvd_mul_left 2 2) h
  omega

lemma not_four_dvd_of_mod4_1 {a b : ℕ} (hb : b % 4 = 1) (ha : a % 4 = 1 ∨ a % 2 = 0) :
    ¬ 2 * 2 ∣ a * b + 1 := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have hmod : (a * b + 1) % 4 = ((a % 4) * (b % 4) + 1) % 4 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod, hb] at h
  have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
  rcases ha4 with ha' | ha' | ha' <;> simp [ha'] at h

lemma not_four_dvd_of_mod4_3 {a b : ℕ} (hb : b % 4 = 3) (ha : a % 4 = 3) :
    ¬ 2 * 2 ∣ a * b + 1 := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have hmod : (a * b + 1) % 4 = ((a % 4) * (b % 4) + 1) % 4 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod, ha, hb] at h
  norm_num at h

lemma two_pow_2300_ge : 10 ^ 13 ≤ 2 ^ 2300 := by
  have h1 : 10 ^ 13 ≤ 2 ^ 44 := by norm_num
  have h2 : 2 ^ 44 ≤ 2 ^ 2300 := by
    have hsum : (2300 : ℕ) = 44 + 2256 := by omega
    rw [hsum, pow_add]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact le_trans h1 h2

/- Large prime bounds (B = 2000) -/

private lemma modEq_sq_dvd_mul_add_one {p b a₁ a₂ : ℕ} (hp : p.Prime)
    (h1 : p * p ∣ a₁ * b + 1) (h2 : p * p ∣ a₂ * b + 1) :
    a₁ % (p * p) = a₂ % (p * p) := by
  by_cases hpb : p ∣ b
  · exact absurd h1 (fun h => not_sq_dvd_of_dvd hp hpb h)
  · rcases prime_sq_dvd_mul_add_one_iff hp hpb with ⟨c, _, hc⟩
    rw [(hc a₁).mp h1, (hc a₂).mp h2]

private lemma card_biUnion_filter_le (N b : ℕ) (S : Finset ℕ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] (m : ℕ) (hm : 0 < m) (C D : ℚ)
    (hPrime : ∀ p ∈ S, p.Prime)
    (hsub : ∀ p ∈ S, ∀ a, P a p → p * p ∣ a * b + 1)
    (hinj : ∀ p ∈ S, ∀ a₁ a₂, P a₁ p → P a₂ p →
      a₁ % (m * (p * p)) = a₂ % (m * (p * p)))
    (hcast : ∀ p ∈ S, (N : ℚ) / ((m * (p * p) : ℕ) : ℚ) = (N : ℚ) / m * ((1 : ℚ) / (p : ℚ) ^ 2))
    (hcard : (S.card : ℚ) ≤ C) (hsum : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ D) :
    ((S.biUnion (fun p => (Icc 1 N).filter (fun a => P a p))).card : ℚ) ≤
      (N : ℚ) / m * D + C := by
  have hbiQ : ((S.biUnion (fun p => (Icc 1 N).filter (fun a => P a p))).card : ℚ) ≤
      ∑ p ∈ S, (((Icc 1 N).filter (fun a => P a p)).card : ℚ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∑ p ∈ S, (((Icc 1 N).filter (fun a => P a p)).card : ℚ) ≤
      ∑ p ∈ S, ((N : ℚ) / m * ((1 : ℚ) / (p : ℚ) ^ 2) + 1) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime := hPrime p hp
    by_cases hpb : p ∣ b
    · have hemp : (Icc 1 N).filter (fun a => P a p) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨_, hd⟩
        exact not_sq_dvd_of_dvd hp_prime hpb (hsub p hp a hd)
      rw [hemp, Finset.card_empty]
      positivity
    · have hle := card_filter_mod_le_rat N (m * (p * p))
        (mul_pos hm (mul_pos hp_prime.pos hp_prime.pos))
        (fun a => P a p) (hinj p hp)
      rw [hcast p hp] at hle
      exact hle
  have hsum_eq : ∑ p ∈ S, ((N : ℚ) / m * ((1 : ℚ) / (p : ℚ) ^ 2) + 1) =
      (N : ℚ) / m * (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) + (S.card : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hN0 : (0 : ℚ) ≤ (N : ℚ) / m := div_nonneg (by positivity) (by exact_mod_cast hm.le)
  calc ((S.biUnion (fun p => (Icc 1 N).filter (fun a => P a p))).card : ℚ)
      ≤ (N : ℚ) / m * (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) + (S.card : ℚ) := by
        linarith [le_trans hbiQ hterm, hsum_eq]
    _ ≤ (N : ℚ) / m * D + C := by
      have := mul_le_mul_of_nonneg_left hsum hN0
      linarith

lemma largeB_card_le (N b : ℕ) (hN : 2 ^ 2300 ≤ N) :
    ((((Nat.primesLE N).filter (2000 < ·)).biUnion
      (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * b + 1))).card : ℚ) ≤
      (N : ℚ) / 2000 + (N : ℚ) / 1100 := by
  let S_B := (Nat.primesLE N).filter (2000 < ·)
  have hPrime : ∀ p ∈ S_B, p.Prime := by
    intro p hp
    simp only [S_B, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact hp.1.2
  have key := card_biUnion_filter_le N b S_B (fun a p => p * p ∣ a * b + 1)
    1 (by norm_num) ((N : ℚ) / 1100) (1 / 2000) hPrime
    (fun p hp a h => h)
    (fun p hp a₁ a₂ h1 h2 => by simpa using modEq_sq_dvd_mul_add_one (hPrime p hp) h1 h2)
    (by intro p hp; push_cast; ring)
    (by
      have hsub : S_B.card ≤ (Nat.primesLE N).card := Finset.card_le_card (Finset.filter_subset _ _)
      have hsp := primes_sparse N hN
      have hnat : 1100 * S_B.card ≤ N := by omega
      have hrat : (1100 : ℚ) * (S_B.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hnat
      linarith)
    (by
      calc ∑ p ∈ S_B, (1 : ℚ) / (p : ℚ) ^ 2
          ≤ ∑ p ∈ (range (N + 1)).filter (fun p => 2001 ≤ p), (1 : ℚ) / (p : ℚ) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [S_B, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range] at hp ⊢
              exact ⟨Nat.lt_succ_of_le hp.1.1, hp.2⟩
            · intro _ _ _; positivity
        _ ≤ 1 / ((2001 : ℚ) - 1) := sum_inv_sq_tail 2001 (N + 1) (by norm_num)
        _ = 1 / 2000 := by norm_num)
  simpa [S_B, div_eq_mul_inv, one_mul] using key
lemma largeA_card_le (N : ℕ) (hN : 2 ^ 2300 ≤ N) :
    ((((Nat.primesLE N).filter (fun p => 2000 < p ∧ p % 4 = 1)).biUnion
      (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
      (N : ℚ) / 1000 + (N : ℚ) / 500000 + (N : ℚ) / 1100 := by
  let S_A := (Nat.primesLE N).filter (fun p => 2000 < p ∧ p % 4 = 1)
  let Med := S_A.filter (fun p => p * p ≤ 2 * N)
  let Huge := S_A.filter (fun p => ¬ p * p ≤ 2 * N)
  have hsub_union : S_A.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1)) ⊆
      Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1)) ∪
      Huge.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1)) := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨p, hp, ha_mem⟩
    rw [Finset.mem_union]
    by_cases hle : p * p ≤ 2 * N
    · left; exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hle⟩, ha_mem⟩
    · right; exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hle⟩, ha_mem⟩
  have hcard_union : ((S_A.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
      ((Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) +
      ((Huge.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) := by
    have h1 := Finset.card_le_card hsub_union
    have h2 := Finset.card_union_le
      (Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1)))
      (Huge.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1)))
    exact_mod_cast le_trans h1 h2
  have hMed : ((Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
      (N : ℚ) / 1000 + (N : ℚ) / 500000 := by
    have hbiQ : ((Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
        ∑ p ∈ Med, (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∑ p ∈ Med, (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ) ≤
        ∑ p ∈ Med, (2 * ((N : ℚ) / (p : ℚ) ^ 2) + 2) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Med, S_A, Finset.mem_filter, Nat.mem_primesLE] at hp
      have hp_prime : p.Prime := hp.1.1.2
      have hp2 : p ≠ 2 := by omega
      rcases sq_add_one_mod_prime_sq hp_prime hp2 with ⟨r, _, hr⟩
      have hsub : (Icc 1 N).filter (fun a => p * p ∣ a * a + 1) ⊆
          (Icc 1 N).filter (fun a => a % (p * p) = r) ∪
          (Icc 1 N).filter (fun a => a % (p * p) = p * p - r) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
        rcases hr a ha.2 with hmod | hmod
        · left; exact ⟨ha.1, hmod⟩
        · right; exact ⟨ha.1, hmod⟩
      have hcard_le : (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ) ≤
          (((Icc 1 N).filter (fun a => a % (p * p) = r)).card : ℚ) +
          (((Icc 1 N).filter (fun a => a % (p * p) = p * p - r)).card : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hb1 := card_filter_mod_le_rat N (p * p) (mul_pos hp_prime.pos hp_prime.pos)
        (fun a => a % (p * p) = r) (fun a₁ a₂ h1 h2 => by rw [h1, h2])
      have hb2 := card_filter_mod_le_rat N (p * p) (mul_pos hp_prime.pos hp_prime.pos)
        (fun a => a % (p * p) = p * p - r) (fun a₁ a₂ h1 h2 => by rw [h1, h2])
      have hcast : ((p * p : ℕ) : ℚ) = (p : ℚ) ^ 2 := by push_cast; ring
      rw [hcast] at hb1 hb2
      linarith
    have hsum_eq : ∑ p ∈ Med, (2 * ((N : ℚ) / (p : ℚ) ^ 2) + 2) =
        2 * (N : ℚ) * (∑ p ∈ Med, (1 : ℚ) / (p : ℚ) ^ 2) + 2 * (Med.card : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp_rw [div_eq_mul_inv, one_mul, ← mul_assoc, ← Finset.mul_sum]
      ring
    have htail : ∑ p ∈ Med, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 2000 := by
      calc ∑ p ∈ Med, (1 : ℚ) / (p : ℚ) ^ 2
          ≤ ∑ p ∈ (range (N + 1)).filter (fun p => 2001 ≤ p), (1 : ℚ) / (p : ℚ) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Med, S_A, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range] at hp ⊢
              exact ⟨Nat.lt_succ_of_le hp.1.1.1, hp.1.2.1⟩
            · intro _ _ _; positivity
        _ ≤ 1 / ((2001 : ℚ) - 1) := sum_inv_sq_tail 2001 (N + 1) (by norm_num)
        _ = 1 / 2000 := by norm_num
    have hMed_card : 2 * (Med.card : ℚ) ≤ (N : ℚ) / 500000 := by
      have hsub_rng : Med ⊆ range (Nat.sqrt (2 * N) + 1) := by
        intro p hp
        simp only [Med, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
        exact Nat.le_sqrt.mpr hp.2
      have hcard_sqrt : Med.card ≤ Nat.sqrt (2 * N) + 1 := by
        calc Med.card ≤ (range (Nat.sqrt (2 * N) + 1)).card := Finset.card_le_card hsub_rng
          _ = Nat.sqrt (2 * N) + 1 := Finset.card_range _
      have h10 : 10 ^ 13 ≤ N := le_trans two_pow_2300_ge hN
      let q := N / 1000000
      have hq : 10000000 ≤ q := by omega
      have hNlt : N < 1000000 * (q + 1) := by omega
      have hsq_lt : 2 * N < (q - 1) * (q - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have hm1 : 9999999 ≤ m := by omega
        have hNlt' : N < 1000000 * (m + 2) := by rw [hm] at hNlt; exact hNlt
        have hm_sub : q - 1 = m := by omega
        rw [hm_sub]
        have h1 : 2 * N < 2000000 * m + 4000000 := by omega
        have h2 : 2000000 * m + 4000000 ≤ 9999999 * m := by omega
        have h3 : 9999999 * m ≤ m * m := Nat.mul_le_mul_right m hm1
        omega
      have hsqrt_lt : Nat.sqrt (2 * N) < q - 1 := by
        by_contra hge
        push Not at hge
        have hmul : (q - 1) * (q - 1) ≤ Nat.sqrt (2 * N) * Nat.sqrt (2 * N) :=
          Nat.mul_le_mul hge hge
        have hsqle : Nat.sqrt (2 * N) * Nat.sqrt (2 * N) ≤ 2 * N := Nat.sqrt_le (2 * N)
        omega
      have hle_q : Med.card ≤ q := by omega
      have hnat : 1000000 * Med.card ≤ N := by
        calc 1000000 * Med.card ≤ 1000000 * q := Nat.mul_le_mul_left 1000000 hle_q
          _ ≤ N := Nat.mul_div_le N 1000000
      have hrat : (1000000 : ℚ) * (Med.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hnat
      linarith
    have hN0 : (0 : ℚ) ≤ (N : ℚ) := by positivity
    calc ((Med.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ)
        ≤ ∑ p ∈ Med, (2 * ((N : ℚ) / (p : ℚ) ^ 2) + 2) := le_trans hbiQ hterm
      _ = 2 * (N : ℚ) * (∑ p ∈ Med, (1 : ℚ) / (p : ℚ) ^ 2) + 2 * (Med.card : ℚ) := hsum_eq
      _ ≤ 2 * (N : ℚ) * (1 / 2000) + (N : ℚ) / 500000 := by gcongr
      _ = (N : ℚ) / 1000 + (N : ℚ) / 500000 := by ring
  have hHuge : ((Huge.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
      (N : ℚ) / 1100 := by
    have hbiQ : ((Huge.biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))).card : ℚ) ≤
        ∑ p ∈ Huge, (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∑ p ∈ Huge, (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ) ≤
        (Huge.card : ℚ) := by
      have hle : ∑ p ∈ Huge, ((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤
          ∑ _ ∈ Huge, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Huge, S_A, Finset.mem_filter, Nat.mem_primesLE, not_le] at hp
        have hp_prime : p.Prime := hp.1.1.2
        have hp2 : p ≠ 2 := by omega
        have hhuge : 2 * N < p * p := hp.2
        rcases sq_add_one_mod_prime_sq hp_prime hp2 with ⟨r, _, hr⟩
        apply Finset.card_le_one.mpr
        intro a₁ ha₁ a₂ ha₂
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
        have ha₁_lt : a₁ < p * p := by omega
        have ha₂_lt : a₂ < p * p := by omega
        have hm₁ := hr a₁ ha₁.2
        have hm₂ := hr a₂ ha₂.2
        rw [Nat.mod_eq_of_lt ha₁_lt] at hm₁
        rw [Nat.mod_eq_of_lt ha₂_lt] at hm₂
        rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2 <;> omega
      have hrat : (∑ p ∈ Huge, (((Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card : ℚ)) ≤
          ((∑ _ ∈ Huge, 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hle
      simpa using hrat
    have hHuge_card : (Huge.card : ℚ) ≤ (N : ℚ) / 1100 := by
      have hsub : Huge ⊆ Nat.primesLE N :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsp := primes_sparse N hN
      have hnat : 1100 * Huge.card ≤ N := by
        have := Finset.card_le_card hsub
        omega
      have hrat : (1100 : ℚ) * (Huge.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hnat
      linarith
    linarith
  linarith

/- Small prime bounds (p ≤ 2000) -/

def S_no5 (B : ℕ) : Finset ℕ := (Nat.primesLE B).filter (fun p => 3 ≤ p ∧ p ≠ 5)
def S_1 (B : ℕ) : Finset ℕ := (Nat.primesLE B).filter (fun p => 13 ≤ p ∧ p % 4 = 1)
def S_2 (B : ℕ) : Finset ℕ := (Nat.primesLE B).filter (fun p => 3 ≤ p)

lemma S_no5_eq (B : ℕ) : S_no5 B = (Nat.primesLE B).filter (fun p => 3 ≤ p ∧ p ≠ 5) := rfl
lemma S_1_eq (B : ℕ) : S_1 B = (Nat.primesLE B).filter (fun p => 13 ≤ p ∧ p % 4 = 1) := rfl
lemma S_2_eq (B : ℕ) : S_2 B = (Nat.primesLE B).filter (fun p => 3 ≤ p) := rfl

lemma mem_S_no5 {B p : ℕ} : p ∈ S_no5 B ↔ p ≤ B ∧ p.Prime ∧ 3 ≤ p ∧ p ≠ 5 := by
  rw [S_no5_eq, Finset.mem_filter, Nat.mem_primesLE]; tauto
lemma mem_S_1 {B p : ℕ} : p ∈ S_1 B ↔ p ≤ B ∧ p.Prime ∧ 13 ≤ p ∧ p % 4 = 1 := by
  rw [S_1_eq, Finset.mem_filter, Nat.mem_primesLE]; tauto
lemma mem_S_2 {B p : ℕ} : p ∈ S_2 B ↔ p ≤ B ∧ p.Prime ∧ 3 ≤ p := by
  rw [S_2_eq, Finset.mem_filter, Nat.mem_primesLE]; tauto

lemma card_S_no5_le (B : ℕ) : (S_no5 B).card ≤ B := by
  have hsub : S_no5 B ⊆ Icc 1 B := by
    intro p hp
    rw [S_no5_eq, Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [Finset.mem_Icc]
    exact ⟨by omega, hp.1.1⟩
  simpa using Finset.card_le_card hsub

lemma card_S_1_le (B : ℕ) : (S_1 B).card ≤ B := by
  have hsub : S_1 B ⊆ Icc 1 B := by
    intro p hp
    rw [S_1_eq, Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [Finset.mem_Icc]
    exact ⟨by omega, hp.1.1⟩
  simpa using Finset.card_le_card hsub

lemma card_S_2_le (B : ℕ) : (S_2 B).card ≤ B := by
  have hsub : S_2 B ⊆ Icc 1 B := by
    intro p hp
    rw [S_2_eq, Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [Finset.mem_Icc]
    exact ⟨by omega, hp.1.1⟩
  simpa using Finset.card_le_card hsub

private lemma S_no5_sum_bound (B : ℕ) :
    ∑ p ∈ (S_no5 B), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 171 / 1000 := by
  rw [S_no5_eq B]; exact sum_prime_odd_no5 B

private lemma S_no5_card_bound (B : ℕ) : ((S_no5 B).card : ℚ) ≤ (B : ℚ) := by
  exact_mod_cast card_S_no5_le B

lemma smallBad25_card_le (N b r B : ℕ) :
    (((S_no5 B).biUnion (fun p => (Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1))).card : ℚ) ≤
      (N : ℚ) / 25 * (171 / 1000) + (B : ℚ) := by
  have key := card_biUnion_filter_le N b (S_no5 B) (fun a p => a % 25 = r ∧ p * p ∣ a * b + 1)
    25 (by norm_num) (B : ℚ) (171 / 1000) (fun p hp => (mem_S_no5.mp hp).2.1)
    (fun p hp a h => h.2)
    (fun p hp a₁ a₂ h1 h2 => by
      have hp' : p.Prime := (mem_S_no5.mp hp).2.1
      have hp3 : 3 ≤ p := (mem_S_no5.mp hp).2.2.1
      have hp5 : p ≠ 5 := (mem_S_no5.mp hp).2.2.2
      have h5 : ¬ p ∣ 5 := by
        intro hd
        rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h | h
        · omega
        · exact hp5 h
      have hcop5 : Nat.Coprime 5 p := (hp'.coprime_iff_not_dvd.mpr h5).symm
      have hcop25 : Nat.Coprime 25 (p * p) :=
        (hcop5.mul_left hcop5).mul_right (hcop5.mul_left hcop5)
      have hm25 : a₁ ≡ a₂ [MOD 25] := by dsimp [Nat.ModEq]; rw [h1.1, h2.1]
      have hmp : a₁ ≡ a₂ [MOD p * p] := by
        simpa [Nat.ModEq] using modEq_sq_dvd_mul_add_one hp' h1.2 h2.2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop25).mp ⟨hm25, hmp⟩)
    (by intro p hp; push_cast; ring)
    (S_no5_card_bound B) (S_no5_sum_bound B)
  simpa using key
lemma smallBad100_card_le (N b r25 r4 B : ℕ) :
    (((S_no5 B).biUnion (fun p => (Icc 1 N).filter (fun a => a % 25 = r25 ∧ a % 4 = r4 ∧ p * p ∣ a * b + 1))).card : ℚ) ≤
      (N : ℚ) / 100 * (171 / 1000) + (B : ℚ) := by
  have key := card_biUnion_filter_le N b (S_no5 B)
    (fun a p => a % 25 = r25 ∧ a % 4 = r4 ∧ p * p ∣ a * b + 1)
    100 (by norm_num) (B : ℚ) (171 / 1000) (fun p hp => (mem_S_no5.mp hp).2.1)
    (fun p hp a h => h.2.2)
    (fun p hp a₁ a₂ h1 h2 => by
      have hp' : p.Prime := (mem_S_no5.mp hp).2.1
      have hp3 : 3 ≤ p := (mem_S_no5.mp hp).2.2.1
      have hp5 : p ≠ 5 := (mem_S_no5.mp hp).2.2.2
      have hnot2 : ¬ p ∣ 2 := by
        intro hd
        rcases (by decide : Nat.Prime 2).eq_one_or_self_of_dvd p hd with h | h
        · omega
        · omega
      have hcop2 : Nat.Coprime 2 p := (hp'.coprime_iff_not_dvd.mpr hnot2).symm
      have h5 : ¬ p ∣ 5 := by
        intro hd
        rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h | h
        · omega
        · exact hp5 h
      have hcop5 : Nat.Coprime 5 p := (hp'.coprime_iff_not_dvd.mpr h5).symm
      have hcop10 : Nat.Coprime 10 p := hcop2.mul_left hcop5
      have hcop100 : Nat.Coprime 100 (p * p) :=
        (hcop10.mul_left hcop10).mul_right (hcop10.mul_left hcop10)
      have hm25 : a₁ ≡ a₂ [MOD 25] := by dsimp [Nat.ModEq]; rw [h1.1, h2.1]
      have hm4 : a₁ ≡ a₂ [MOD 4] := by dsimp [Nat.ModEq]; rw [h1.2.1, h2.2.1]
      have hm100 : a₁ ≡ a₂ [MOD 100] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩
      have hmp : a₁ ≡ a₂ [MOD p * p] := by
        simpa [Nat.ModEq] using modEq_sq_dvd_mul_add_one hp' h1.2.2 h2.2.2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop100).mp ⟨hm100, hmp⟩)
    (by intro p hp; push_cast; ring)
    (S_no5_card_bound B) (S_no5_sum_bound B)
  simpa using key
lemma smallV_odd_card_le (N B : ℕ) :
    (((S_1 B).biUnion (fun p => (Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1))).card : ℚ) ≤
      (N : ℚ) * (156 / 10000) + 2 * (B : ℚ) := by
  have hbiQ : (((S_1 B).biUnion (fun p => (Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1))).card : ℚ) ≤
      ∑ p ∈ (S_1 B), (((Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1)).card : ℚ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∑ p ∈ (S_1 B), (((Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1)).card : ℚ) ≤
      ∑ p ∈ (S_1 B), ((N : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) + 2) := by
    apply Finset.sum_le_sum
    intro p hp
    rcases mem_S_1.mp hp with ⟨_, hp_prime, hp13, _⟩
    have hp2 : p ≠ 2 := by omega
    rcases sq_add_one_mod_prime_sq hp_prime hp2 with ⟨r, _, hr⟩
    have hsub : (Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1) ⊆
        (Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (p * p) = r) ∪
        (Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (p * p) = p * p - r) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
      rcases hr x hx.2.2 with hmod | hmod
      · left; exact ⟨hx.1, hx.2.1, hmod⟩
      · right; exact ⟨hx.1, hx.2.1, hmod⟩
    have hcard_le : (((Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1)).card : ℚ) ≤
        (((Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (p * p) = r)).card : ℚ) +
        (((Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (p * p) = p * p - r)).card : ℚ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcop2 : Nat.Coprime 2 p := by
      refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      rcases (by decide : Nat.Prime 2).eq_one_or_self_of_dvd p hd with h | h <;> omega
    have hcop : Nat.Coprime 2 (p * p) := hcop2.mul_right hcop2
    have hb1 := card_filter_mod_le_rat N (2 * (p * p))
      (mul_pos (by norm_num) (mul_pos hp_prime.pos hp_prime.pos))
      (fun x => x % 2 = 1 ∧ x % (p * p) = r)
      (fun x₁ x₂ h1 h2 => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨by dsimp [Nat.ModEq]; rw [h1.1, h2.1], by dsimp [Nat.ModEq]; rw [h1.2, h2.2]⟩)
    have hb2 := card_filter_mod_le_rat N (2 * (p * p))
      (mul_pos (by norm_num) (mul_pos hp_prime.pos hp_prime.pos))
      (fun x => x % 2 = 1 ∧ x % (p * p) = p * p - r)
      (fun x₁ x₂ h1 h2 => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨by dsimp [Nat.ModEq]; rw [h1.1, h2.1], by dsimp [Nat.ModEq]; rw [h1.2, h2.2]⟩)
    have hcast : (N : ℚ) / ((2 * (p * p) : ℕ) : ℚ) = (N : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) / 2 := by
      push_cast; ring
    rw [hcast] at hb1 hb2
    linarith
  have hsum_eq : ∑ p ∈ (S_1 B), ((N : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) + 2) =
      (N : ℚ) * (∑ p ∈ (S_1 B), (1 : ℚ) / (p : ℚ) ^ 2) + 2 * ((S_1 B).card : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum : ∑ p ∈ (S_1 B), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 156 / 10000 := by
    rw [S_1_eq B]; exact sum_prime_1mod4 B
  have hcard : ((S_1 B).card : ℚ) ≤ (B : ℚ) := by exact_mod_cast card_S_1_le B
  have hN0 : (0 : ℚ) ≤ (N : ℚ) := by positivity
  calc (((S_1 B).biUnion (fun p => (Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1))).card : ℚ)
      ≤ (N : ℚ) * (∑ p ∈ (S_1 B), (1 : ℚ) / (p : ℚ) ^ 2) + 2 * ((S_1 B).card : ℚ) := by
        linarith [le_trans hbiQ hterm, hsum_eq]
    _ ≤ (N : ℚ) * (156 / 10000) + 2 * (B : ℚ) := by gcongr

lemma lemCEq_card_le (N b B : ℕ) :
    (((S_1 B).biUnion (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * b + 1))).card : ℚ) ≤
      (N : ℚ) * (156 / 10000) + (B : ℚ) := by
  have hPrime : ∀ p ∈ S_1 B, p.Prime := fun p hp => (mem_S_1.mp hp).2.1
  have key := card_biUnion_filter_le N b (S_1 B) (fun a p => p * p ∣ a * b + 1)
    1 (by norm_num) (B : ℚ) (156 / 10000) hPrime
    (fun p hp a h => h)
    (fun p hp a₁ a₂ h1 h2 => by simpa using modEq_sq_dvd_mul_add_one (hPrime p hp) h1 h2)
    (by intro p hp; push_cast; ring)
    (by exact_mod_cast card_S_1_le B)
    (by rw [S_1_eq B]; exact sum_prime_1mod4 B)
  simpa [div_eq_mul_inv, one_mul] using key
lemma lemCNeq_card_le (N b B : ℕ) :
    (((((S_1 B) ×ˢ (S_2 B)).filter (fun q => q.1 ≠ q.2)).biUnion
      (fun q => (Icc 1 N).filter (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1))).card : ℚ) ≤
      2 * (N : ℚ) * (156 / 10000) * (211 / 1000) + 2 * (B : ℚ) * (B : ℚ) := by
  let Q := ((S_1 B) ×ˢ (S_2 B)).filter (fun q => q.1 ≠ q.2)
  have hbiQ : ((Q.biUnion (fun q => (Icc 1 N).filter
      (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1))).card : ℚ) ≤
      ∑ q ∈ Q, (((Icc 1 N).filter (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1)).card : ℚ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∑ q ∈ Q, (((Icc 1 N).filter
      (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1)).card : ℚ) ≤
      ∑ q ∈ Q, (2 * (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) + 2) := by
    apply Finset.sum_le_sum
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hp1_mem, hp2_mem⟩, hne⟩
    rcases mem_S_1.mp hp1_mem with ⟨_, hp1, _, _⟩
    rcases mem_S_2.mp hp2_mem with ⟨_, hp2, _⟩
    have hp1_2 : q.1 ≠ 2 := by omega
    by_cases hpb : q.2 ∣ b
    · have hemp : (Icc 1 N).filter (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨_, _, hd2⟩
        exact not_sq_dvd_of_dvd hp2 hpb hd2
      rw [hemp, Finset.card_empty]
      positivity
    · rcases sq_add_one_mod_prime_sq hp1 hp1_2 with ⟨r, _, hr⟩
      rcases prime_sq_dvd_mul_add_one_iff hp2 hpb with ⟨c, _, hc⟩
      have hcop12 : Nat.Coprime q.1 q.2 := (Nat.coprime_primes hp1 hp2).mpr hne
      have hcop : Nat.Coprime (q.1 * q.1) (q.2 * q.2) :=
        (hcop12.mul_left hcop12).mul_right (hcop12.mul_left hcop12)
      have hsub : (Icc 1 N).filter (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1) ⊆
          (Icc 1 N).filter (fun a => a % (q.1 * q.1) = r ∧ q.2 * q.2 ∣ a * b + 1) ∪
          (Icc 1 N).filter (fun a => a % (q.1 * q.1) = q.1 * q.1 - r ∧ q.2 * q.2 ∣ a * b + 1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
        rcases hr a ha.2.1 with hm | hm
        · left; exact ⟨ha.1, hm, ha.2.2⟩
        · right; exact ⟨ha.1, hm, ha.2.2⟩
      have hcard_le : (((Icc 1 N).filter
          (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1)).card : ℚ) ≤
          (((Icc 1 N).filter (fun a => a % (q.1 * q.1) = r ∧ q.2 * q.2 ∣ a * b + 1)).card : ℚ) +
          (((Icc 1 N).filter (fun a => a % (q.1 * q.1) = q.1 * q.1 - r ∧ q.2 * q.2 ∣ a * b + 1)).card : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hM : 0 < q.1 * q.1 * (q.2 * q.2) :=
        mul_pos (mul_pos hp1.pos hp1.pos) (mul_pos hp2.pos hp2.pos)
      have hb1 := card_filter_mod_le_rat N (q.1 * q.1 * (q.2 * q.2)) hM
        (fun a => a % (q.1 * q.1) = r ∧ q.2 * q.2 ∣ a * b + 1)
        (fun a₁ a₂ h1 h2 => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨by dsimp [Nat.ModEq]; rw [h1.1, h2.1],
           by dsimp [Nat.ModEq]; rw [(hc a₁).mp h1.2, (hc a₂).mp h2.2]⟩)
      have hb2 := card_filter_mod_le_rat N (q.1 * q.1 * (q.2 * q.2)) hM
        (fun a => a % (q.1 * q.1) = q.1 * q.1 - r ∧ q.2 * q.2 ∣ a * b + 1)
        (fun a₁ a₂ h1 h2 => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨by dsimp [Nat.ModEq]; rw [h1.1, h2.1],
           by dsimp [Nat.ModEq]; rw [(hc a₁).mp h1.2, (hc a₂).mp h2.2]⟩)
      have hcast : (N : ℚ) / ((q.1 * q.1 * (q.2 * q.2) : ℕ) : ℚ) =
          (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) := by
        push_cast; ring
      rw [hcast] at hb1 hb2
      linarith
  have hext : ∑ q ∈ Q, (2 * (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) + 2) ≤
      ∑ q ∈ (S_1 B) ×ˢ (S_2 B), (2 * (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) + 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro _ _ _; positivity
  have hsplit : ∑ q ∈ (S_1 B) ×ˢ (S_2 B), (2 * (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) + 2) =
      2 * (N : ℚ) * ((∑ p1 ∈ (S_1 B), (1 : ℚ) / (p1 : ℚ) ^ 2) * (∑ p2 ∈ (S_2 B), (1 : ℚ) / (p2 : ℚ) ^ 2)) +
      2 * (((S_1 B).card : ℚ) * ((S_2 B).card : ℚ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_product]
    rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    push_cast
    ring
  have h1 : ∑ p1 ∈ (S_1 B), (1 : ℚ) / (p1 : ℚ) ^ 2 ≤ 156 / 10000 := by
    rw [S_1_eq B]; exact sum_prime_1mod4 B
  have h2 : ∑ p2 ∈ (S_2 B), (1 : ℚ) / (p2 : ℚ) ^ 2 ≤ 211 / 1000 := by
    rw [S_2_eq B]; exact sum_prime_odd B
  have hsum1_nn : 0 ≤ ∑ p1 ∈ (S_1 B), (1 : ℚ) / (p1 : ℚ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsum2_nn : 0 ≤ ∑ p2 ∈ (S_2 B), (1 : ℚ) / (p2 : ℚ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hc1 : ((S_1 B).card : ℚ) ≤ (B : ℚ) := by exact_mod_cast card_S_1_le B
  have hc2 : ((S_2 B).card : ℚ) ≤ (B : ℚ) := by exact_mod_cast card_S_2_le B
  have hN0 : (0 : ℚ) ≤ 2 * (N : ℚ) := by positivity
  have hmul1 : (∑ p1 ∈ (S_1 B), (1 : ℚ) / (p1 : ℚ) ^ 2) * (∑ p2 ∈ (S_2 B), (1 : ℚ) / (p2 : ℚ) ^ 2) ≤
      (156 / 10000) * (211 / 1000) := by gcongr
  have hmul2 : 2 * (((S_1 B).card : ℚ) * ((S_2 B).card : ℚ)) ≤ 2 * (B : ℚ) * (B : ℚ) := by
    have : ((S_1 B).card : ℚ) * ((S_2 B).card : ℚ) ≤ (B : ℚ) * (B : ℚ) := by gcongr
    linarith
  calc ((Q.biUnion (fun q => (Icc 1 N).filter
          (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1))).card : ℚ)
      ≤ ∑ q ∈ (S_1 B) ×ˢ (S_2 B),
          (2 * (N : ℚ) * ((1 : ℚ) / (q.1 : ℚ) ^ 2 * ((1 : ℚ) / (q.2 : ℚ) ^ 2)) + 2) :=
        le_trans (le_trans hbiQ hterm) hext
    _ = 2 * (N : ℚ) * ((∑ p1 ∈ (S_1 B), (1 : ℚ) / (p1 : ℚ) ^ 2) *
          (∑ p2 ∈ (S_2 B), (1 : ℚ) / (p2 : ℚ) ^ 2)) + 2 * (((S_1 B).card : ℚ) * ((S_2 B).card : ℚ)) := hsplit
    _ ≤ 2 * (N : ℚ) * ((156 / 10000) * (211 / 1000)) + 2 * (B : ℚ) * (B : ℚ) := by gcongr
    _ = 2 * (N : ℚ) * (156 / 10000) * (211 / 1000) + 2 * (B : ℚ) * (B : ℚ) := by ring

/- Main theorem (H3) -/

lemma main_proof_at (B : ℕ) (hB : B = 2000) : open scoped Classical in ∀ N : ℕ, 2^2300 ≤ N →
    let IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
    let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
    let vCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*a+1))).card
    let lemCCount (b : ℕ) := ((Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*b+1))).card
    let Witness (b : ℕ) := b ∈ Icc 1 N ∧ ¬ Squarefree (b*b+1)
    let c7 := ((Icc 1 N).filter (fun a => a%25=7)).card
    (∀ b, Witness b → IsStar b → b % 2 = 0 →
      badCount (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount b ≤ c7) ∧
    (∀ b₁ b₃, Witness b₁ → IsStar b₁ → b₁ % 4 = 1 → Witness b₃ → IsStar b₃ → b₃ % 4 = 3 →
      badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
      badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ +
      vCount (fun x => IsStar x ∧ x % 2 = 1) ≤ c7) := by
  intro N hN IsStar badCount vCount lemCCount Witness c7
  have hBQ : (B : ℚ) = 2000 := by exact_mod_cast hB
  have hBsq : (B : ℚ) * (B : ℚ) = 4000000 := by rw [hBQ]; norm_num
  have hN1 : 1 ≤ N := le_trans (by norm_num) (le_trans two_pow_2300_ge hN)
  have hN13 : (10 ^ 13 : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast le_trans two_pow_2300_ge hN
  have hc7 : (N : ℚ) ≤ 25 * (c7 : ℚ) + 24 := by
    convert card_c7_lower N
  let LargeB (b : ℕ) := ((Nat.primesLE N).filter (2000 < ·)).biUnion
    (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * b + 1))
  let LargeA := ((Nat.primesLE N).filter (fun p => 2000 < p ∧ p % 4 = 1)).biUnion
    (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * a + 1))
  let SmallBad25 (r b : ℕ) := (S_no5 B).biUnion
    (fun p => (Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1))
  let SmallBad100 (r25 r4 b : ℕ) := (S_no5 B).biUnion
    (fun p => (Icc 1 N).filter (fun a => a % 25 = r25 ∧ a % 4 = r4 ∧ p * p ∣ a * b + 1))
  let SmallV_odd := (S_1 B).biUnion
    (fun p => (Icc 1 N).filter (fun x => x % 2 = 1 ∧ p * p ∣ x * x + 1))
  let LemCEq (b : ℕ) := (S_1 B).biUnion
    (fun p => (Icc 1 N).filter (fun a => p * p ∣ a * b + 1))
  let LemCNeq (b : ℕ) := (((S_1 B) ×ˢ (S_2 B)).filter (fun q => q.1 ≠ q.2)).biUnion
    (fun q => (Icc 1 N).filter (fun a => q.1 * q.1 ∣ a * a + 1 ∧ q.2 * q.2 ∣ a * b + 1))
  constructor
  · intro b hb hb_star hb_even
    have hb_le : b ≤ N := (Finset.mem_Icc.mp hb.1).2
    let Bad := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
    let LemC := (Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a * a + 1) ∧ ¬ Squarefree (a * b + 1))
    have hdisj : Disjoint Bad LemC := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Bad, LemC, IsStar, Finset.mem_filter] at ha1 ha2
      rcases ha1.2.1 with h7 | h18
      · exact ha2.2.1.1 h7
      · exact ha2.2.1.2 h18
    have hsub : Bad ∪ LemC ⊆
        LargeB b ∪ SmallBad25 7 b ∪ SmallBad25 18 b ∪ LargeA ∪ LemCEq b ∪ LemCNeq b := by
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with ⟨⟨ha1, haN⟩, ha_mod, ha_nsf⟩
        rcases exists_prime_sq_dvd ha_nsf with ⟨p, hp, hpd⟩
        have hp_le : p ≤ N := prime_le_N_of_sq_dvd hN1 haN hb_le hpd
        have hp2 : p ≠ 2 := by
          intro h2; subst h2; exact not_four_dvd_of_b_even hb_even hpd
        have hp5 : p ≠ 5 := by
          intro h5; subst h5; exact not_25_dvd_of_mod25_7_or_18 ha_mod hb_star hpd
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        by_cases hbig : 2000 < p
        · have hmem : a ∈ LargeB b := Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, hbig⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd⟩⟩
          simp only [Finset.mem_union]
          left; left; left; left; left; exact hmem
        · have hpS : p ∈ (S_no5 B) := mem_S_no5.mpr ⟨by omega, hp, hp3, hp5⟩
          rcases ha_mod with h7 | h18
          · have hmem : a ∈ SmallBad25 7 b := Finset.mem_biUnion.mpr
              ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h7, hpd⟩⟩
            simp only [Finset.mem_union]
            left; left; left; left; right; exact hmem
          · have hmem : a ∈ SmallBad25 18 b := Finset.mem_biUnion.mpr
              ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h18, hpd⟩⟩
            simp only [Finset.mem_union]
            left; left; left; right; exact hmem
      · simp only [LemC, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with ⟨⟨ha1, haN⟩, ha_star, ha_nsfa, ha_nsfb⟩
        rcases exists_prime_sq_dvd ha_nsfa with ⟨p₁, hp₁, hpd₁⟩
        rcases exists_prime_sq_dvd ha_nsfb with ⟨p₂, hp₂, hpd₂⟩
        have hp₁_le : p₁ ≤ N := prime_le_N_of_sq_dvd hN1 haN haN hpd₁
        have hp₂_le : p₂ ≤ N := prime_le_N_of_sq_dvd hN1 haN hb_le hpd₂
        have hp₁_2 : p₁ ≠ 2 := by
          intro h2; subst h2; exact not_four_dvd_sq_add_one a hpd₁
        have hp₁_5 : p₁ ≠ 5 := by
          intro h5; subst h5; exact not_25_dvd_sq_add_one_of_isStar ha_star hpd₁
        have hp₁_4 : p₁ % 4 = 1 :=
          prime_mod_four_eq_one_of_dvd_sq_add_one hp₁ hp₁_2 (dvd_trans (dvd_mul_left p₁ p₁) hpd₁)
        have hp₁_13 : 13 ≤ p₁ := prime_ge_13_of_mod4_eq_1_ne_5 hp₁ hp₁_4 hp₁_5
        have hp₂_2 : p₂ ≠ 2 := by
          intro h2; subst h2; exact not_four_dvd_of_b_even hb_even hpd₂
        have hp₂_3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
        by_cases hbig1 : 2000 < p₁
        · have hmem : a ∈ LargeA := Finset.mem_biUnion.mpr
            ⟨p₁, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₁_le, hp₁⟩, hbig1, hp₁_4⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd₁⟩⟩
          simp only [Finset.mem_union]
          left; left; right; exact hmem
        · by_cases hbig2 : 2000 < p₂
          · have hmem : a ∈ LargeB b := Finset.mem_biUnion.mpr
              ⟨p₂, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₂_le, hp₂⟩, hbig2⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd₂⟩⟩
            simp only [Finset.mem_union]
            left; left; left; left; left; exact hmem
          · have hp₁_S : p₁ ∈ (S_1 B) := mem_S_1.mpr ⟨by omega, hp₁, hp₁_13, hp₁_4⟩
            have hp₂_S : p₂ ∈ (S_2 B) := mem_S_2.mpr ⟨by omega, hp₂, hp₂_3⟩
            by_cases heq : p₁ = p₂
            · rw [← heq] at hpd₂
              have hmem : a ∈ LemCEq b := Finset.mem_biUnion.mpr
                ⟨p₁, hp₁_S, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd₂⟩⟩
              simp only [Finset.mem_union]
              left; right; exact hmem
            · have hq : (p₁, p₂) ∈ ((S_1 B) ×ˢ (S_2 B)).filter (fun q => q.1 ≠ q.2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁_S, hp₂_S⟩, heq⟩
              have hmem : a ∈ LemCNeq b := Finset.mem_biUnion.mpr
                ⟨(p₁, p₂), hq, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd₁, hpd₂⟩⟩
              simp only [Finset.mem_union]
              right; exact hmem
    have hcard_le : (Bad.card + LemC.card : ℚ) ≤
        (LargeB b).card + (SmallBad25 7 b).card + (SmallBad25 18 b).card +
        LargeA.card + (LemCEq b).card + (LemCNeq b).card := by
      have h1 : Bad.card + LemC.card = (Bad ∪ LemC).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      have h2 := Finset.card_le_card hsub
      have h3 : (LargeB b ∪ SmallBad25 7 b ∪ SmallBad25 18 b ∪ LargeA ∪ LemCEq b ∪ LemCNeq b).card ≤
          (LargeB b).card + (SmallBad25 7 b).card + (SmallBad25 18 b).card +
          LargeA.card + (LemCEq b).card + (LemCNeq b).card := by
        have u1 := Finset.card_union_le (LargeB b ∪ SmallBad25 7 b ∪ SmallBad25 18 b ∪ LargeA ∪ LemCEq b) (LemCNeq b)
        have u2 := Finset.card_union_le (LargeB b ∪ SmallBad25 7 b ∪ SmallBad25 18 b ∪ LargeA) (LemCEq b)
        have u3 := Finset.card_union_le (LargeB b ∪ SmallBad25 7 b ∪ SmallBad25 18 b) LargeA
        have u4 := Finset.card_union_le (LargeB b ∪ SmallBad25 7 b) (SmallBad25 18 b)
        have u5 := Finset.card_union_le (LargeB b) (SmallBad25 7 b)
        omega
      exact_mod_cast le_trans (h1 ▸ h2) h3
    have bLB := largeB_card_le N b hN
    have bSB7 := smallBad25_card_le N b 7 B
    have bSB18 := smallBad25_card_le N b 18 B
    have bLA := largeA_card_le N hN
    have bEq := lemCEq_card_le N b B
    have bNeq := lemCNeq_card_le N b B
    have hq : (Bad.card : ℚ) + (LemC.card : ℚ) ≤ (c7 : ℚ) := by linarith
    have hnat : Bad.card + LemC.card ≤ c7 := by exact_mod_cast hq
    convert hnat
  · intro b₁ b₃ hb₁ hb₁_star hb₁_4 hb₃ hb₃_star hb₃_4
    have hb₁_le : b₁ ≤ N := (Finset.mem_Icc.mp hb₁.1).2
    have hb₃_le : b₃ ≤ N := (Finset.mem_Icc.mp hb₃.1).2
    let Bad₁ := (Icc 1 N).filter
      (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))
    let Bad₃ := (Icc 1 N).filter
      (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1))
    let V_odd := (Icc 1 N).filter
      (fun x => (IsStar x ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))
    have hsub1 : Bad₁ ⊆ LargeB b₁ ∪
        SmallBad100 7 0 b₁ ∪ SmallBad100 7 1 b₁ ∪ SmallBad100 7 2 b₁ ∪
        SmallBad100 18 0 b₁ ∪ SmallBad100 18 1 b₁ ∪ SmallBad100 18 2 b₁ := by
      intro a ha
      simp only [Bad₁, Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha with ⟨⟨ha1, haN⟩, ⟨ha25, ha4⟩, ha_nsf⟩
      rcases exists_prime_sq_dvd ha_nsf with ⟨p, hp, hpd⟩
      have hp_le : p ≤ N := prime_le_N_of_sq_dvd hN1 haN hb₁_le hpd
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; exact not_four_dvd_of_mod4_1 hb₁_4 ha4 hpd
      have hp5 : p ≠ 5 := by
        intro h5; subst h5; exact not_25_dvd_of_mod25_7_or_18 ha25 hb₁_star hpd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hbig : 2000 < p
      · have hmem : a ∈ LargeB b₁ := Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, hbig⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd⟩⟩
        simp only [Finset.mem_union]
        left; left; left; left; left; left; exact hmem
      · have hpS : p ∈ (S_no5 B) := mem_S_no5.mpr ⟨by omega, hp, hp3, hp5⟩
        have ha4_cases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
        rcases ha25 with h7 | h18 <;> rcases ha4_cases with h0 | h1 | h2
        · have hmem : a ∈ SmallBad100 7 0 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h7, h0, hpd⟩⟩
          simp only [Finset.mem_union]; left; left; left; left; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 7 1 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h7, h1, hpd⟩⟩
          simp only [Finset.mem_union]; left; left; left; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 7 2 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h7, h2, hpd⟩⟩
          simp only [Finset.mem_union]; left; left; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 18 0 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h18, h0, hpd⟩⟩
          simp only [Finset.mem_union]; left; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 18 1 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h18, h1, hpd⟩⟩
          simp only [Finset.mem_union]; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 18 2 b₁ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h18, h2, hpd⟩⟩
          simp only [Finset.mem_union]; right; exact hmem
    have hsub3 : Bad₃ ⊆ LargeB b₃ ∪ SmallBad100 7 3 b₃ ∪ SmallBad100 18 3 b₃ := by
      intro a ha
      simp only [Bad₃, Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha with ⟨⟨ha1, haN⟩, ⟨ha25, ha4⟩, ha_nsf⟩
      rcases exists_prime_sq_dvd ha_nsf with ⟨p, hp, hpd⟩
      have hp_le : p ≤ N := prime_le_N_of_sq_dvd hN1 haN hb₃_le hpd
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; exact not_four_dvd_of_mod4_3 hb₃_4 ha4 hpd
      have hp5 : p ≠ 5 := by
        intro h5; subst h5; exact not_25_dvd_of_mod25_7_or_18 ha25 hb₃_star hpd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hbig : 2000 < p
      · have hmem : a ∈ LargeB b₃ := Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, hbig⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hpd⟩⟩
        simp only [Finset.mem_union]; left; left; exact hmem
      · have hpS : p ∈ (S_no5 B) := mem_S_no5.mpr ⟨by omega, hp, hp3, hp5⟩
        rcases ha25 with h7 | h18
        · have hmem : a ∈ SmallBad100 7 3 b₃ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h7, ha4, hpd⟩⟩
          simp only [Finset.mem_union]; left; right; exact hmem
        · have hmem : a ∈ SmallBad100 18 3 b₃ := Finset.mem_biUnion.mpr
            ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, h18, ha4, hpd⟩⟩
          simp only [Finset.mem_union]; right; exact hmem
    have hsubV : V_odd ⊆ LargeA ∪ SmallV_odd := by
      intro x hx
      simp only [V_odd, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hxN⟩, ⟨hx_star, hx_odd⟩, hx_nsf⟩
      rcases exists_prime_sq_dvd hx_nsf with ⟨p, hp, hpd⟩
      have hp_le : p ≤ N := prime_le_N_of_sq_dvd hN1 hxN hxN hpd
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; exact not_four_dvd_sq_add_one x hpd
      have hp5 : p ≠ 5 := by
        intro h5; subst h5; exact not_25_dvd_sq_add_one_of_isStar hx_star hpd
      have hp4 : p % 4 = 1 :=
        prime_mod_four_eq_one_of_dvd_sq_add_one hp hp2 (dvd_trans (dvd_mul_left p p) hpd)
      have hp13 : 13 ≤ p := prime_ge_13_of_mod4_eq_1_ne_5 hp hp4 hp5
      by_cases hbig : 2000 < p
      · have hmem : x ∈ LargeA := Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, hbig, hp4⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, hpd⟩⟩
        exact Finset.mem_union_left _ hmem
      · have hpS : p ∈ (S_1 B) := mem_S_1.mpr ⟨by omega, hp, hp13, hp4⟩
        have hmem : x ∈ SmallV_odd := Finset.mem_biUnion.mpr
          ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, hx_odd, hpd⟩⟩
        exact Finset.mem_union_right _ hmem
    have hcard1 : (Bad₁.card : ℚ) ≤ (LargeB b₁).card +
        (SmallBad100 7 0 b₁).card + (SmallBad100 7 1 b₁).card + (SmallBad100 7 2 b₁).card +
        (SmallBad100 18 0 b₁).card + (SmallBad100 18 1 b₁).card + (SmallBad100 18 2 b₁).card := by
      have hc := Finset.card_le_card hsub1
      have u1 := Finset.card_union_le (LargeB b₁ ∪ SmallBad100 7 0 b₁ ∪ SmallBad100 7 1 b₁ ∪ SmallBad100 7 2 b₁ ∪ SmallBad100 18 0 b₁ ∪ SmallBad100 18 1 b₁) (SmallBad100 18 2 b₁)
      have u2 := Finset.card_union_le (LargeB b₁ ∪ SmallBad100 7 0 b₁ ∪ SmallBad100 7 1 b₁ ∪ SmallBad100 7 2 b₁ ∪ SmallBad100 18 0 b₁) (SmallBad100 18 1 b₁)
      have u3 := Finset.card_union_le (LargeB b₁ ∪ SmallBad100 7 0 b₁ ∪ SmallBad100 7 1 b₁ ∪ SmallBad100 7 2 b₁) (SmallBad100 18 0 b₁)
      have u4 := Finset.card_union_le (LargeB b₁ ∪ SmallBad100 7 0 b₁ ∪ SmallBad100 7 1 b₁) (SmallBad100 7 2 b₁)
      have u5 := Finset.card_union_le (LargeB b₁ ∪ SmallBad100 7 0 b₁) (SmallBad100 7 1 b₁)
      have u6 := Finset.card_union_le (LargeB b₁) (SmallBad100 7 0 b₁)
      exact_mod_cast (by omega : Bad₁.card ≤ (LargeB b₁).card +
        (SmallBad100 7 0 b₁).card + (SmallBad100 7 1 b₁).card + (SmallBad100 7 2 b₁).card +
        (SmallBad100 18 0 b₁).card + (SmallBad100 18 1 b₁).card + (SmallBad100 18 2 b₁).card)
    have hcard3 : (Bad₃.card : ℚ) ≤ (LargeB b₃).card +
        (SmallBad100 7 3 b₃).card + (SmallBad100 18 3 b₃).card := by
      have hc := Finset.card_le_card hsub3
      have u1 := Finset.card_union_le (LargeB b₃ ∪ SmallBad100 7 3 b₃) (SmallBad100 18 3 b₃)
      have u2 := Finset.card_union_le (LargeB b₃) (SmallBad100 7 3 b₃)
      exact_mod_cast (by omega : Bad₃.card ≤ (LargeB b₃).card +
        (SmallBad100 7 3 b₃).card + (SmallBad100 18 3 b₃).card)
    have hcardV : (V_odd.card : ℚ) ≤ LargeA.card + SmallV_odd.card := by
      exact_mod_cast le_trans (Finset.card_le_card hsubV) (Finset.card_union_le _ _)
    have bLB1 := largeB_card_le N b₁ hN
    have bLB3 := largeB_card_le N b₃ hN
    have bLA := largeA_card_le N hN
    have bSV := smallV_odd_card_le N B
    have s1 := smallBad100_card_le N b₁ 7 0 B
    have s2 := smallBad100_card_le N b₁ 7 1 B
    have s3 := smallBad100_card_le N b₁ 7 2 B
    have s4 := smallBad100_card_le N b₁ 18 0 B
    have s5 := smallBad100_card_le N b₁ 18 1 B
    have s6 := smallBad100_card_le N b₁ 18 2 B
    have s7 := smallBad100_card_le N b₃ 7 3 B
    have s8 := smallBad100_card_le N b₃ 18 3 B
    have hq : (Bad₁.card : ℚ) + (Bad₃.card : ℚ) + (V_odd.card : ℚ) ≤ (c7 : ℚ) := by linarith
    have hnat : Bad₁.card + Bad₃.card + V_odd.card ≤ c7 := by exact_mod_cast hq
    convert hnat


theorem main_proof : open scoped Classical in ∀ N : ℕ, 2^2300 ≤ N →
    let IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
    let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
    let vCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*a+1))).card
    let lemCCount (b : ℕ) := ((Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*b+1))).card
    let Witness (b : ℕ) := b ∈ Icc 1 N ∧ ¬ Squarefree (b*b+1)
    let c7 := ((Icc 1 N).filter (fun a => a%25=7)).card
    (∀ b, Witness b → IsStar b → b % 2 = 0 →
      badCount (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount b ≤ c7) ∧
    (∀ b₁ b₃, Witness b₁ → IsStar b₁ → b₁ % 4 = 1 → Witness b₃ → IsStar b₃ → b₃ % 4 = 3 →
      badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
      badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ +
      vCount (fun x => IsStar x ∧ x % 2 = 1) ≤ c7) :=
  main_proof_at 2000 rfl
end OMA.E848H3

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.E848H3.main_proof
