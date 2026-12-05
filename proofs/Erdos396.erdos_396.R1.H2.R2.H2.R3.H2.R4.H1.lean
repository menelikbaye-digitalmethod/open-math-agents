import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4
import Mathlib

/-!
# Natural density zero of central binomial coefficients with bounded `p`-adic valuation

By Kummer's theorem (`carry_sum`), every base-`p` digit `d_j = (n / p^j) % p` with
`d_j ≥ b := (p + 1) / 2` forces a carry at position `j + 1`, contributing at least `1` to
`v_p(C(2n, n))`. Splitting the first `L * m` base-`p` digits into `L` disjoint blocks of length
`m`, any `n` with `v_p(C(2n, n)) < L` has at least one block whose digits are all `< b`.
Since `b < p`, choosing `m` so that `2 * A * L * b^m ≤ p^m` and `N = p^(L * m)` yields
`A * bad(X) ≤ X` for all `X ≥ N`.
-/

namespace OMA.E396_R1_R2_R3_R4_H1

open Finset

private lemma digit_mod_pow {p k j n : ℕ} (hp : 0 < p) (hjk : j < k) :
    (n / p ^ j) % p = ((n % p ^ k) / p ^ j) % p := by
  have hk : k = j + (k - j) := (Nat.add_sub_of_le (le_of_lt hjk)).symm
  have hdvd : p ^ j * p ∣ p ^ k := by
    have h1 : 1 ≤ k - j := by omega
    calc p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      _ ∣ p ^ k := pow_dvd_pow p (by omega)
  obtain ⟨r, hr⟩ := hdvd
  have hdm := Nat.div_add_mod n (p ^ k)
  have hdiv : n / p ^ j = p * (r * (n / p ^ k)) + (n % p ^ k) / p ^ j := by
    have heq : n = p ^ j * (p * (r * (n / p ^ k))) + n % p ^ k := by
      have : p ^ k * (n / p ^ k) = p ^ j * (p * (r * (n / p ^ k))) := by rw [hr]; ring
      linarith
    conv_lhs => rw [heq]
    rw [Nat.mul_add_div (pow_pos hp j)]
  rw [hdiv, Nat.mul_add_mod]

private lemma carry_of_large_digit {p n j : ℕ} (hp : p.Prime)
    (hd : (p + 1) / 2 ≤ (n / p ^ j) % p) :
    j + 1 ∈ Finset.Icc 1 (Nat.log p (2 * n)) ∧
      1 ≤ (2 * n) / p ^ (j + 1) - 2 * (n / p ^ (j + 1)) := by
  set d := (n / p ^ j) % p
  have hp2 : 2 ≤ p := hp.two_le
  have h2d : p ≤ 2 * d := by omega
  have hd_pos : 1 ≤ d := by omega
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hpj1_pos : 0 < p ^ (j + 1) := pow_pos hp.pos (j + 1)
  have hrem_ge : d * p ^ j ≤ n % p ^ (j + 1) := by
    have hq : n % p ^ (j + 1) / p ^ j = d := by
      have hlt : n % p ^ (j + 1) / p ^ j < p := by
        rw [Nat.div_lt_iff_lt_mul hpj_pos]
        calc n % p ^ (j + 1) < p ^ (j + 1) := Nat.mod_lt n hpj1_pos
          _ = p * p ^ j := pow_succ' p j
      rw [← Nat.mod_eq_of_lt hlt, ← digit_mod_pow hp.pos (Nat.lt_succ_self j)]
    have hmul := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
    rwa [hq] at hmul
  have h2rem_ge : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    calc p ^ (j + 1) = p * p ^ j := pow_succ' p j
      _ ≤ (2 * d) * p ^ j := Nat.mul_le_mul_right (p ^ j) h2d
      _ = 2 * (d * p ^ j) := by ring
      _ ≤ 2 * (n % p ^ (j + 1)) := Nat.mul_le_mul_left 2 hrem_ge
  have hlog : j + 1 ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hle : n % p ^ (j + 1) ≤ n := Nat.mod_le n _
    omega
  have hdiv_ge : 2 * (n / p ^ (j + 1)) + 1 ≤ (2 * n) / p ^ (j + 1) := by
    rw [Nat.le_div_iff_mul_le hpj1_pos]
    have hdm := Nat.div_add_mod n (p ^ (j + 1))
    calc (2 * (n / p ^ (j + 1)) + 1) * p ^ (j + 1)
        = 2 * (p ^ (j + 1) * (n / p ^ (j + 1))) + p ^ (j + 1) := by ring
      _ ≤ 2 * (p ^ (j + 1) * (n / p ^ (j + 1))) + 2 * (n % p ^ (j + 1)) := by omega
      _ = 2 * (p ^ (j + 1) * (n / p ^ (j + 1)) + n % p ^ (j + 1)) := by ring
      _ = 2 * n := by rw [hdm]
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, by omega⟩

private lemma large_digits_le_factorization {p n K : ℕ} (hp : p.Prime) :
    ((Finset.range K).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)).card ≤
      (Nat.centralBinom n).factorization p := by
  rw [OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4.carry_sum p n hp]
  let S := (Finset.range K).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)
  let T := S.image (fun j => j + 1)
  have hT_card : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => Nat.succ.inj h)
  have hT_sub : T ⊆ Finset.Icc 1 (Nat.log p (2 * n)) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (carry_of_large_digit hp (Finset.mem_filter.mp hj).2).1
  calc S.card = T.card := hT_card.symm
    _ = ∑ _u ∈ T, 1 := by simp
    _ ≤ ∑ u ∈ T, ((2 * n) / p ^ u - 2 * (n / p ^ u)) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        exact (carry_of_large_digit hp (Finset.mem_filter.mp hj).2).2
    _ ≤ ∑ u ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ u - 2 * (n / p ^ u)) :=
        Finset.sum_le_sum_of_subset hT_sub

private lemma card_restricted_digits (p b : ℕ) (hp : 0 < p) (hb : b ≤ p) :
    ∀ (k : ℕ) (I : Finset ℕ), I ⊆ Finset.range k →
      ((Finset.range (p ^ k)).filter (fun c => ∀ j ∈ I, (c / p ^ j) % p < b)).card =
        b ^ I.card * p ^ (k - I.card) := by
  intro k
  induction k with
  | zero =>
    intro I hI
    have hIe : I = ∅ := Finset.subset_empty.mp (by simpa using hI)
    subst hIe; simp
  | succ k ih =>
    intro I hI
    let I' := I.erase k
    have hI'_sub : I' ⊆ Finset.range k := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hjr : j < k + 1 := Finset.mem_range.mp (hI (Finset.mem_erase.mp hj).2)
      exact Finset.mem_range.mpr (by omega)
    let GoodLo := (Finset.range (p ^ k)).filter (fun c => ∀ j ∈ I', (c / p ^ j) % p < b)
    let GoodTop := if k ∈ I then Finset.range b else Finset.range p
    let f : ℕ × ℕ → ℕ := fun x => x.1 * p ^ k + x.2
    have hS_eq : (Finset.range (p ^ (k + 1))).filter (fun c => ∀ j ∈ I, (c / p ^ j) % p < b) =
        (GoodTop ×ˢ GoodLo).image f := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
        GoodTop, GoodLo, f]
      constructor
      · rintro ⟨hc, hdig⟩
        refine ⟨(c / p ^ k, c % p ^ k), ⟨?_, ?_, ?_⟩, ?_⟩
        · have hq_lt : c / p ^ k < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp k)]
            rwa [pow_succ'] at hc
          split_ifs with hkI
          · have h := hdig k hkI
            rw [Nat.mod_eq_of_lt hq_lt] at h
            exact Finset.mem_range.mpr h
          · exact Finset.mem_range.mpr hq_lt
        · exact Nat.mod_lt c (pow_pos hp k)
        · intro j hj'
          have hjk : j < k := Finset.mem_range.mp (hI'_sub hj')
          rw [← digit_mod_pow hp hjk]
          exact hdig j (Finset.mem_erase.mp hj').2
        · have := Nat.div_add_mod c (p ^ k)
          rw [mul_comm] at this
          exact this
      · rintro ⟨⟨d, lo⟩, ⟨hd, hlo_lt, hlo_dig⟩, rfl⟩
        have hd_lt : d < p := by
          split_ifs at hd with hkI
          · exact lt_of_lt_of_le (Finset.mem_range.mp hd) hb
          · exact Finset.mem_range.mp hd
        have hlt_pow : d * p ^ k + lo < p ^ (k + 1) := by
          have h1 : (d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hd_lt
          rw [pow_succ']
          linarith
        refine ⟨hlt_pow, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          have hdiv : (d * p ^ j + lo) / p ^ j = d := by
            rw [mul_comm, Nat.mul_add_div (pow_pos hp j), Nat.div_eq_of_lt hlo_lt, add_zero]
          rw [hdiv, Nat.mod_eq_of_lt hd_lt]
          simpa [hj] using hd
        · have hj' : j ∈ I' := Finset.mem_erase.mpr ⟨hjk, hj⟩
          have hj_lt : j < k := Finset.mem_range.mp (hI'_sub hj')
          have hmod : (d * p ^ k + lo) % p ^ k = lo := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt]
          rw [digit_mod_pow hp hj_lt, hmod]
          exact hlo_dig j hj'
    have hinj : Set.InjOn f ((GoodTop ×ˢ GoodLo : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨d1, lo1⟩ h1 ⟨d2, lo2⟩ h2 heq
      have hlo1 : lo1 < p ^ k :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2).1
      have hlo2 : lo2 < p ^ k :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2).1
      dsimp only [f] at heq
      have hq : d1 = d2 := by
        have h1' : (d1 * p ^ k + lo1) / p ^ k = d1 := by
          rw [mul_comm, Nat.mul_add_div (pow_pos hp k), Nat.div_eq_of_lt hlo1, add_zero]
        have h2' : (d2 * p ^ k + lo2) / p ^ k = d2 := by
          rw [mul_comm, Nat.mul_add_div (pow_pos hp k), Nat.div_eq_of_lt hlo2, add_zero]
        rw [← h1', ← h2', heq]
      have hr : lo1 = lo2 := by rw [hq] at heq; exact Nat.add_left_cancel heq
      exact Prod.ext hq hr
    rw [hS_eq, Finset.card_image_of_injOn hinj, Finset.card_product, ih I' hI'_sub]
    have hI'_card_le : I'.card ≤ k := by
      calc I'.card ≤ (Finset.range k).card := Finset.card_le_card hI'_sub
        _ = k := Finset.card_range k
    by_cases hkI : k ∈ I
    · have hcardI : I'.card + 1 = I.card := Finset.card_erase_add_one hkI
      have hsub_eq : k - I'.card = k + 1 - I.card := by omega
      simp only [GoodTop, hkI, ↓reduceIte, Finset.card_range]
      rw [hsub_eq, ← hcardI, pow_succ']
      ring
    · have hI'_eq : I' = I := Finset.erase_eq_of_notMem hkI
      simp only [GoodTop, hkI, ↓reduceIte, Finset.card_range, hI'_eq]
      have hI_le : I.card ≤ k := by rwa [← hI'_eq]
      have hsub_eq : k + 1 - I.card = (k - I.card) + 1 := by omega
      rw [hsub_eq, pow_succ']
      ring

private lemma mod_class_card_le (X M c : ℕ) (hM : 0 < M) :
    ((Finset.range X).filter (fun n => n % M = c)).card ≤ X / M + 1 := by
  rw [← Finset.card_range (X / M + 1)]
  apply Finset.card_le_card_of_injOn (fun n => n / M)
  · intro n hn
    have hnX : n < X := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hnX))))
  · intro n1 h1 n2 h2 hq
    have hm1 : n1 % M = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have hm2 : n2 % M = c := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have hd1 := Nat.div_add_mod n1 M
    have hd2 := Nat.div_add_mod n2 M
    dsimp only at hq
    rw [hq, hm1] at hd1
    rw [hm2] at hd2
    linarith

theorem density_zero_small_val : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4.H1 := by
  classical
  intro p hp L A
  by_cases hA : A = 0
  · refine ⟨0, fun X _ => by simp [hA]⟩
  by_cases hL : L = 0
  · refine ⟨0, fun X _ => by simp [hL]⟩
  have hApos : 0 < A := Nat.pos_of_ne_zero hA
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  set b := (p + 1) / 2
  have hb_lt : b < p := by have := hp.two_le; omega
  have hratio_lt : ((b : ℝ) / (p : ℝ)) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ))]
    exact_mod_cast hb_lt
  have htarget_pos : (0 : ℝ) < 1 / (2 * (A : ℝ) * (L : ℝ)) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one htarget_pos hratio_lt
  have hbm_le : 2 * A * L * b ^ m ≤ p ^ m := by
    rw [div_pow] at hm
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
    have h2AL_pos : (0 : ℝ) < 2 * (A : ℝ) * (L : ℝ) := by positivity
    have h1 : (b : ℝ) ^ m * (2 * (A : ℝ) * (L : ℝ)) < 1 * (p : ℝ) ^ m :=
      (div_lt_div_iff₀ hpm_pos h2AL_pos).mp hm
    have h1' : ((2 * A * L * b ^ m : ℕ) : ℝ) < ((p ^ m : ℕ) : ℝ) := by
      push_cast; linarith
    exact le_of_lt (by exact_mod_cast h1')
  set M := p ^ (L * m)
  have hM_pos : 0 < M := pow_pos hp.pos (L * m)
  refine ⟨M, fun X hXM => ?_⟩
  let BadRes := (Finset.range L).biUnion fun r =>
    (Finset.range M).filter (fun c => ∀ t ∈ Finset.range m, (c / p ^ (r * m + t)) % p < b)
  have hBadRes_card : BadRes.card ≤ L * b ^ m * p ^ ((L - 1) * m) := by
    calc BadRes.card
        ≤ ∑ r ∈ Finset.range L,
            ((Finset.range M).filter (fun c => ∀ t ∈ Finset.range m, (c / p ^ (r * m + t)) % p < b)).card :=
          Finset.card_biUnion_le
      _ = ∑ _r ∈ Finset.range L, b ^ m * p ^ ((L - 1) * m) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrL : r < L := Finset.mem_range.mp hr
          let Ir := (Finset.range m).image (fun t => r * m + t)
          have hIr_sub : Ir ⊆ Finset.range (L * m) := by
            intro j hj
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
            have htm : t < m := Finset.mem_range.mp ht
            have h1 : (r + 1) * m ≤ L * m := Nat.mul_le_mul_right m hrL
            exact Finset.mem_range.mpr (by nlinarith)
          have hIr_card : Ir.card = m := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
                Finset.card_range]
          have hfeq : (Finset.range M).filter (fun c => ∀ t ∈ Finset.range m, (c / p ^ (r * m + t)) % p < b) =
              (Finset.range (p ^ (L * m))).filter (fun c => ∀ j ∈ Ir, (c / p ^ j) % p < b) := by
            ext c
            simp only [Finset.mem_filter, Ir, Finset.mem_image]
            constructor
            · rintro ⟨hc, h⟩; exact ⟨hc, fun j ⟨t, ht, hjt⟩ => hjt ▸ h t ht⟩
            · rintro ⟨hc, h⟩; exact ⟨hc, fun t ht => h (r * m + t) ⟨t, ht, rfl⟩⟩
          rw [hfeq, card_restricted_digits p b hp.pos (le_of_lt hb_lt) (L * m) Ir hIr_sub, hIr_card]
          have hsub : L * m - m = (L - 1) * m := by
            rw [Nat.sub_mul, one_mul]
          rw [hsub]
      _ = L * b ^ m * p ^ ((L - 1) * m) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  let BadX := (Finset.range X).filter (fun n => (Nat.centralBinom n).factorization p < L)
  have hmaps : ∀ n ∈ BadX, n % M ∈ BadRes := by
    intro n hn
    have hval_lt : (Nat.centralBinom n).factorization p < L := (Finset.mem_filter.mp hn).2
    have hdig_lt : ((Finset.range (L * m)).filter (fun j => b ≤ (n / p ^ j) % p)).card < L :=
      lt_of_le_of_lt (large_digits_le_factorization hp) hval_lt
    have hex_block : ∃ r ∈ Finset.range L, ∀ t ∈ Finset.range m, (n / p ^ (r * m + t)) % p < b := by
      by_contra hall
      push Not at hall
      choose t ht_mem ht_ge using hall
      let g : ℕ → ℕ := fun r => if h : r ∈ Finset.range L then r * m + t r h else 0
      have hg_maps : ∀ r ∈ Finset.range L, g r ∈ (Finset.range (L * m)).filter (fun j => b ≤ (n / p ^ j) % p) := by
        intro r hr
        have htm : t r hr < m := Finset.mem_range.mp (ht_mem r hr)
        have hrL : r < L := Finset.mem_range.mp hr
        have h1 : (r + 1) * m ≤ L * m := Nat.mul_le_mul_right m hrL
        have hgr : g r = r * m + t r hr := dif_pos hr
        rw [hgr, Finset.mem_filter, Finset.mem_range]
        exact ⟨by nlinarith, ht_ge r hr⟩
      have hg_inj : Set.InjOn g (Finset.range L : Set ℕ) := by
        intro r1 hr1 r2 hr2 heq
        have h1 : r1 ∈ Finset.range L := Finset.mem_coe.mp hr1
        have h2 : r2 ∈ Finset.range L := Finset.mem_coe.mp hr2
        have hg1 : g r1 = r1 * m + t r1 h1 := dif_pos h1
        have hg2 : g r2 = r2 * m + t r2 h2 := dif_pos h2
        rw [hg1, hg2] at heq
        have ht1 : t r1 h1 < m := Finset.mem_range.mp (ht_mem r1 h1)
        have ht2 : t r2 h2 < m := Finset.mem_range.mp (ht_mem r2 h2)
        rcases lt_trichotomy r1 r2 with hlt | hEq | hgt
        · have : (r1 + 1) * m ≤ r2 * m := Nat.mul_le_mul_right m hlt
          nlinarith
        · exact hEq
        · have : (r2 + 1) * m ≤ r1 * m := Nat.mul_le_mul_right m hgt
          nlinarith
      have hL_le : L ≤ ((Finset.range (L * m)).filter (fun j => b ≤ (n / p ^ j) % p)).card := by
        calc L = (Finset.range L).card := (Finset.card_range L).symm
          _ ≤ _ := Finset.card_le_card_of_injOn g (fun r hr => Finset.mem_coe.mpr (hg_maps r (Finset.mem_coe.mp hr))) hg_inj
      omega
    obtain ⟨r, hr, hblock⟩ := hex_block
    refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM_pos), ?_⟩⟩
    intro t ht
    have hrL : r < L := Finset.mem_range.mp hr
    have htm : t < m := Finset.mem_range.mp ht
    have hidx : r * m + t < L * m := by
      have h1 : (r + 1) * m ≤ L * m := Nat.mul_le_mul_right m hrL
      nlinarith
    rw [← digit_mod_pow hp.pos hidx]
    exact hblock t ht
  have hBadX_le : BadX.card ≤ BadRes.card * (X / M + 1) := by
    have hsub : BadX ⊆ BadRes.biUnion (fun c => (Finset.range X).filter (fun n => n % M = c)) := by
      intro n hn
      exact Finset.mem_biUnion.mpr ⟨n % M, hmaps n hn,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, rfl⟩⟩
    calc BadX.card
        ≤ (BadRes.biUnion (fun c => (Finset.range X).filter (fun n => n % M = c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ BadRes, ((Finset.range X).filter (fun n => n % M = c)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ BadRes, (X / M + 1) := Finset.sum_le_sum fun c _ => mod_class_card_le X M c hM_pos
      _ = BadRes.card * (X / M + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h2ABad : 2 * A * BadRes.card ≤ M := by
    calc 2 * A * BadRes.card
        ≤ 2 * A * (L * b ^ m * p ^ ((L - 1) * m)) := Nat.mul_le_mul_left (2 * A) hBadRes_card
      _ = (2 * A * L * b ^ m) * p ^ ((L - 1) * m) := by ring
      _ ≤ p ^ m * p ^ ((L - 1) * m) := Nat.mul_le_mul_right _ hbm_le
      _ = p ^ (m + (L - 1) * m) := (pow_add p m ((L - 1) * m)).symm
      _ = M := by
          have h1 : m + (L - 1) * m = L * m := by
            cases L with
            | zero => omega
            | succ L' => simp [Nat.succ_mul, add_comm]
          rw [h1]
  have h2AX : 2 * (A * BadX.card) ≤ 2 * X := by
    have h1 : 2 * (A * BadX.card) ≤ (2 * A * BadRes.card) * (X / M + 1) := by
      calc 2 * (A * BadX.card) = (2 * A) * BadX.card := by ring
        _ ≤ (2 * A) * (BadRes.card * (X / M + 1)) := Nat.mul_le_mul_left (2 * A) hBadX_le
        _ = (2 * A * BadRes.card) * (X / M + 1) := by ring
    have h2 : (2 * A * BadRes.card) * (X / M + 1) ≤ M * (X / M + 1) :=
      Nat.mul_le_mul_right (X / M + 1) h2ABad
    have h3 : M * (X / M) ≤ X := Nat.mul_div_le X M
    have h4 : M * (X / M + 1) = M * (X / M) + M := by ring
    omega
  change A * BadX.card ≤ X
  omega

end OMA.E396_R1_R2_R3_R4_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4.H1 :=
  OMA.E396_R1_R2_R3_R4_H1.density_zero_small_val
