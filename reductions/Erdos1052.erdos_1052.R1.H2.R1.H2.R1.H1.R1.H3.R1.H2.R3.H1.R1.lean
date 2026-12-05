import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H1
-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund K_pos facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (big_notMem adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
  (setup607 prod7_succ prod7_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3 (m_ge_48_223)

def H1 : Prop :=
  ∀ t : Fin 1100221, (t : ℕ).Prime → 2100 ≤ (t : ℕ) → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∣ 2 ^ padicValNat 2 n + 1 →
    48 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 65537 ∈ S →
    2593 ≤ p ∧ p % 96 = 1 ∧ 2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ p - 1 → p ≤ B

def H2 : Prop :=
  ∀ t : Fin 1100221, (t : ℕ).Prime → 2100 ≤ (t : ℕ) → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∣ 2 ^ padicValNat 2 n + 1 →
    48 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    64 ∣ padicValNat 2 n →
    (∃ s m : ℕ, 6 ≤ s ∧ Odd m ∧ padicValNat 2 n = 2 ^ s * m ∧ (s = 6 → ¬ 3 ∣ m) ∧
      ∃ r ∈ S, r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧ ∃ b, r = b * 2 ^ (s + 2) + 1) →
    2593 ≤ p ∧ p % 96 = 1 ∧ 2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ p - 1 → p ≤ B

lemma lift_odd_multiple {p d a : ℕ} (hd : p ∣ 2 ^ d + 1) (ha : a % (2 * d) = d) :
    p ∣ 2 ^ a + 1 := by
  let k := a / (2 * d)
  have hk : 2 * d * k + a % (2 * d) = a := Nat.div_add_mod a (2 * d)
  have ea : a = d * (2 * k + 1) := by rw [ha] at hk; nlinarith
  rw [ea, pow_mul]
  exact hd.trans (by simpa using (show Odd (2 * k + 1) from ⟨k, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ d) 1)

lemma mod48 {a : ℕ} (ha : a % 32 = 16) (hd : 3 ∣ a) : a % 96 = 48 := by
  let x : Fin 96 := ⟨a % 96, Nat.mod_lt _ (by decide)⟩
  have x32 : x.val % 32 = 16 := (Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 96)).trans ha
  have xq : x.val % 3 = 0 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 96)).trans
    (Nat.mod_eq_zero_of_dvd hd)
  exact (by decide : ∀ y : Fin 96, y.val % 32 = 16 → y.val % 3 = 0 → y.val = 48) x x32 xq

set_option maxRecDepth 4096 in
lemma mod112 {a : ℕ} (ha : a % 32 = 16) (hd : 7 ∣ a) : a % 224 = 112 := by
  let x : Fin 224 := ⟨a % 224, Nat.mod_lt _ (by decide)⟩
  have x32 : x.val % 32 = 16 := (Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 224)).trans ha
  have xq : x.val % 7 = 0 := (Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 224)).trans
    (Nat.mod_eq_zero_of_dvd hd)
  exact (by decide : ∀ y : Fin 224, y.val % 32 = 16 → y.val % 7 = 0 → y.val = 112) x x32 xq

lemma two_pow_dvd_sub_one {a p : ℕ} (_ha : 0 < a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : p ∣ 2 ^ a + 1) : 2 ^ (padicValNat 2 a + 1) ∣ p - 1 := by
  let k := padicValNat 2 a
  let t := Nat.divMaxPow a 2
  have hat : 2 ^ k * t = a := Nat.pow_padicValNat_mul_divMaxPow 2 a
  let : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2p |>.resolve_left hp.ne_one)
  have hneg1 : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by norm_num
        _ = 1 - 1 := by rw [heq]
        _ = 0 := sub_self 1
    exact h2ne0 h20
  let y : ZMod p := (2 : ZMod p) ^ t
  have hy2k : y ^ (2 ^ k) = -1 := by
    dsimp [y]
    rw [← pow_mul, mul_comm, hat]
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hy2k1 : y ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hy2k]
    norm_num
  let d := orderOf y
  have hd_dvd : d ∣ 2 ^ (k + 1) := orderOf_dvd_iff_pow_eq_one.mpr hy2k1
  have hd_ndvd : ¬ d ∣ 2 ^ k := by
    intro hdvd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [hy2k] at h1
    exact hneg1 h1
  obtain ⟨j, hjle, hdj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
  have hj_eq : j = k + 1 := by
    by_contra hjne
    exact hd_ndvd (hdj ▸ Nat.pow_dvd_pow 2 (by omega))
  have hd_eq : d = 2 ^ (k + 1) := hdj.trans (congrArg (2 ^ ·) hj_eq)
  have hyne0 : y ≠ 0 := pow_ne_zero t h2ne0
  rw [← hd_eq]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hyne0)

lemma prime_ge_2593_of_mod_96 {p : ℕ} (hpp : p.Prime) (hp2223 : 2223 ≤ p) (hp96 : p % 96 = 1) :
    2593 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ : ∃ k, p = 96 * k + 1 := ⟨p / 96, by omega⟩
  have hk_lo : 23 ≤ k := by omega
  have hk_hi : k ≤ 26 := by omega
  interval_cases k <;> norm_num at hk <;> subst hk <;> norm_num at hpp

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3.H1 := by
  intro h₁ h₂ t
  by_cases htgood : (t : ℕ).Prime ∧ 2100 ≤ (t : ℕ)
  · obtain ⟨B₁, hB₁⟩ := h₁ t htgood.1 htgood.2
    obtain ⟨B₂, hB₂⟩ := h₂ t htgood.1 htgood.2
    refine ⟨max B₁ B₂, ?_⟩
    intro n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small
      h607 h223 n433 n991 n1213 n1783 n3967 htS hScard p hp hp2 hpS hpdvd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases setup607 h hS adm weight h5 h19 h16 small with zero |
      ⟨K, K', P, hP, hNS, hK, hKK, _, hNb, _, E, hm, mem, T3, _, _, hdvd⟩
    · rw [zero] at hpdvd
      have hp_dvd2 : p ∣ 2 := by simpa using hpdvd
      exact absurd ((Nat.dvd_prime Nat.prime_two).mp hp_dvd2 |>.resolve_left hpp.ne_one) hp2
    let a := padicValNat 2 n
    change 16 ≤ a at hm
    change 16 ∣ a at h16
    change a % 64 ≠ 32 at h64
    change p ∣ 2 ^ a + 1 at hpdvd
    have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
    have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
    have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
    have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
    have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
    have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
    have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
    let C : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
    have core : C ⊆ P := by
      simp only [C, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨m3, m5, m7, m19, m31, m223, m607⟩
    have h48 : 48 ≤ a := m_ge_48_223 hP hK (big_notMem hNb (by norm_num)) E
      (show ({3, 5, 7, 19, 31, 223} : Finset ℕ) ⊆ P by
        simp [Finset.insert_subset_iff, m3, m5, m7, m19, m31, m223])
      h16 h64
    have gap (q : ℕ) (hq : q ∈ P) (hc : q ∉ C) : 2223 ≤ q := by
      have ins : insert q C ⊆ P := Finset.insert_subset hq core
      have ab := S_abund hP (K_pos hNS hK) hKK E ins
      rw [Finset.prod_insert hc, Finset.prod_insert hc] at ab
      change (q + 1) * (∏ r ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (r + 1)) <
        2 * (q * ∏ r ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), r) at ab
      rw [prod7_succ, prod7_self] at ab
      exact (by omega : ∀ x : ℕ, (x + 1) * (4 * 6 * 8 * 20 * 32 * 224 * 608) <
        2 * (x * (3 * 5 * 7 * 19 * 31 * 223 * 607)) → 2223 ≤ x) q ab
    have smallN : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ C := by
      intro q hq hd hl
      by_cases q2 : q = 2
      · exact Or.inl q2
      right
      by_contra hc
      exact (Nat.not_le_of_lt hl) ((by decide : 2100 ≤ 2223).trans (gap q (mem q hq hd hl q2) hc))
    have fromTwo := (facts hP hK E).2.1
    have forbid {q : ℕ} (hq : q.Prime) (ql : q < 2100) (q2 : q ≠ 2) (hc : q ∉ C) :
        ¬ q ∣ 2 ^ a + 1 := by
      intro hd
      have ns : q ∉ S := fun hs => (Nat.not_le_of_lt ql) (hNb q hs)
      exact (Nat.not_le_of_lt ql) ((by decide : 2100 ≤ 2223).trans (gap q (fromTwo q hq q2 ns hd) hc))
    have rep {q : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (qr : q % 3 = 2)
        (hd : q ∣ 2 ^ a + 1) : q ∈ S := by
      by_contra ns
      exact q5 (T3 q (fromTwo q hq q2 ns hd) (by clear * - qr; omega))
    have hpow_dvd : 2 ^ (padicValNat 2 a + 1) ∣ p - 1 :=
      two_pow_dvd_sub_one (by omega) hpp hp2 hpdvd
    have hval4 : 4 ≤ padicValNat 2 a := by
      have ha0 : a ≠ 0 := by clear * - h48; omega
      exact (padicValNat_dvd_iff_le (p := 2) (n := 4) ha0).mp (show 2 ^ 4 ∣ a from h16)
    have h32 : 32 ∣ p - 1 :=
      (Nat.pow_dvd_pow 2 (Nat.succ_le_succ hval4)).trans hpow_dvd
    have hpC : p ∉ C := by
      intro hpC
      have hbad : ∀ x ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), ¬ 32 ∣ x - 1 := by decide
      exact hbad p hpC h32
    have hpP : p ∈ P := fromTwo p hpp hp2 hpS hpdvd
    have hp2223 : 2223 ≤ p := gap p hpP hpC
    have hp3neq0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : p = 3 := (((Nat.dvd_prime hpp).mp h3p).resolve_left (by decide)).symm
      exact hpC (by subst this; simp [C])
    have hp3neq2 : p % 3 ≠ 2 := by
      intro h2
      have h5p : p ≠ 5 := fun h => hpC (by subst h; simp [C])
      exact h5p (T3 p hpP (by clear * - h2; omega))
    have hp96 : p % 96 = 1 := by
      have hp32 : p % 32 = 1 := by
        obtain ⟨k, hk⟩ := h32
        have hp1 : 1 ≤ p := hpp.pos
        clear * - hk hp1
        omega
      have hp3 : p % 3 = 1 := by clear * - hp3neq0 hp3neq2; omega
      clear * - hp32 hp3
      omega
    have hp2593 : 2593 ≤ p := prime_ge_2593_of_mod_96 hpp hp2223 hp96
    have hpcond : 2593 ≤ p ∧ p % 96 = 1 ∧ 2 ^ (padicValNat 2 a + 1) ∣ p - 1 :=
      ⟨hp2593, hp96, hpow_dvd⟩
    by_cases low : a % 32 = 16
    · have m3 : ¬ 3 ∣ a := by
        intro dvd
        exact forbid (q := 193) (by decide) (by decide) (by decide) (by decide)
          (lift_odd_multiple (d := 48) (by decide) (mod48 low dvd))
      have m7 : ¬ 7 ∣ a := by
        intro dvd
        exact forbid (q := 449) (by decide) (by decide) (by decide) (by decide)
          (lift_odd_multiple (d := 112) (by decide) (mod112 low dvd))
      have big := rep (q := 65537) (by norm_num) (by decide) (by decide) (by decide)
        (lift_odd_multiple (d := 16) (by decide) low)
      exact (hB₁ n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223
        n433 n991 n1213 n1783 n3967 htS hScard p hp hp2 hpS hpdvd h48 smallN low m3 m7 big
        hpcond).trans (le_max_left _ _)
    · obtain ⟨s, m, hmOdd, eq⟩ :=
        Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 16) hm))
      have hs : 6 ≤ s := by
        clear * - h16 h64 low hmOdd eq
        by_contra! hlt
        obtain ⟨j, hj⟩ := hmOdd
        interval_cases s <;> simp [hj] at eq <;> omega
      have ha64 : 64 ∣ a := by
        rw [eq]
        have h64s : 64 ∣ 2 ^ s := by
          have : 64 = 2 ^ 6 := by decide
          rw [this]
          exact Nat.pow_dvd_pow 2 hs
        exact dvd_mul_of_dvd_left h64s m
      have powerEven : Even (2 ^ s : ℕ) := even_two.pow_of_ne_zero (by clear * - hs; omega)
      have mod3 : Nat.fermatNumber s % 3 = 2 := by
        clear * - powerEven
        obtain ⟨k, hk⟩ := powerEven
        change (2 ^ (2 ^ s) + 1) % 3 = 2
        rw [show 2 ^ s = 2 * k by omega, pow_mul]
        have val : (2 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
        omega
      obtain ⟨r, hr, hd, rm⟩ := exists_prime_mod3 _ mod3
      have r2 : r ≠ 2 := by
        rintro rfl
        exact (Nat.odd_fermatNumber s).not_two_dvd_nat hd
      obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s r (by clear * - hs; omega) hr hd
      have r5 : r ≠ 5 := by
        clear * - hs hr hb
        have p8 : 8 ≤ 2 ^ (s + 2) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have rp := hr.two_le
        intro eq5
        by_cases b0 : b = 0
        · simp [b0] at hb; omega
        · have := Nat.le_mul_of_pos_left (2 ^ (s + 2)) (Nat.pos_of_ne_zero b0)
          omega
      have hdFull : r ∣ 2 ^ a + 1 := by
        rw [eq, pow_mul]
        exact hd.trans (by simpa [Nat.fermatNumber] using hmOdd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1)
      have m3 : s = 6 → ¬ 3 ∣ m := by
        rintro rfl dvd
        obtain ⟨k, hk⟩ := hmOdd
        norm_num at eq
        exact forbid (q := 769) (by decide) (by decide) (by decide) (by decide)
          (lift_odd_multiple (d := 192) (by decide) (by clear * - eq hk dvd; omega))
      exact (hB₂ n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223
        n433 n991 n1213 n1783 n3967 htS hScard p hp hp2 hpS hpdvd h48 smallN ha64
        ⟨s, m, hs, hmOdd, eq, m3, r, rep hr r2 r5 rm hdFull, rm, hd, b, hb⟩
        hpcond).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro n _ _ S hS adm weight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htS _ _ _ _ _ _
    exfalso
    apply htgood
    have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
      ⟨((hS z).mp hz).1, adm z hz⟩
    exact ⟨((hS t).mp htS).1, adm_ge_2100 hNS weight t htS⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1
