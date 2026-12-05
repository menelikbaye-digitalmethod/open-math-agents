import OMAReductions.R_oeis_a251360_R1

namespace OMA.R_oeis_a251360_R1_H2_R1

open Finset OMA.S_oeis_a251360

theorem primeCounting_add_lipschitz (x t : ℕ) :
    Nat.primeCounting (x + t) ≤ Nat.primeCounting x + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step (a : ℕ) : Nat.primeCounting (a + 1) ≤ Nat.primeCounting a + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
      split <;> omega
    exact (step (x + t)).trans (Nat.add_le_add_right ih 1)

theorem primeCounting_sub_lipschitz {x y : ℕ} (hxy : x ≤ y) :
    Nat.primeCounting y ≤ Nat.primeCounting x + (y - x) := by
  simpa only [Nat.add_sub_cancel' hxy] using primeCounting_add_lipschitz x (y - x)

theorem endpoint_excludes {base q₀ q c : ℕ} (hq : q₀ ≤ q) (hc : 0 < c)
    (hstart : Nat.primeCounting (base + q₀) < c * q₀) :
    Nat.primeCounting (base + q) < c * q := by
  have hcount := primeCounting_sub_lipschitz (x := base + q₀) (y := base + q) (by omega)
  rw [show base + q - (base + q₀) = q - q₀ by omega] at hcount
  have hgap : q - q₀ ≤ c * (q - q₀) := by
    simpa using Nat.mul_le_mul_right (q - q₀) hc
  have hsum : c * q = c * q₀ + c * (q - q₀) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
  omega

theorem coprimeCount_split {a p : ℕ} (hp : p.Prime) (ha : a.Coprime p) (x : ℕ) :
    (#{n ∈ Icc 1 x | (a * p).Coprime n}) + (#{n ∈ Icc 1 (x / p) | a.Coprime n}) = (#{n ∈ Icc 1 x | a.Coprime n}) := by
  have hcard :
      (#{n ∈ Icc 1 (x / p) | a.Coprime n}) = #{n ∈ Icc 1 x | a.Coprime n ∧ p ∣ n} := by
    refine Finset.card_bij (fun n _ => p * n) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      exact ⟨⟨Nat.mul_pos hp.pos hn.1.1,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).1 hn.1.2⟩,
        (Nat.coprime_mul_iff_right.2 ⟨ha, hn.2⟩), dvd_mul_right p n⟩
    · intro n hn m hm h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨m, rfl⟩ := hn.2.2
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [mul_comm] using hn.1.2)⟩,
        (Nat.coprime_mul_iff_right.1 hn.2.1).2⟩
      by_contra h
      have hm : m = 0 := by omega
      simp [hm] at hn
  rw [hcard]
  have hunion :
      (Icc 1 x).filter (a.Coprime ·) =
        ((Icc 1 x).filter ((a * p).Coprime ·)) ∪
          ((Icc 1 x).filter (fun n => a.Coprime n ∧ p ∣ n)) := by
    ext n
    simp only [mem_filter, mem_union, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    constructor
    · rintro ⟨hn, hcop⟩
      by_cases hd : p ∣ n
      · exact Or.inr ⟨hn, hcop, hd⟩
      · exact Or.inl ⟨hn, hcop, hd⟩
    · rintro (⟨hn, hcop, _⟩ | ⟨hn, hcop, _⟩) <;> exact ⟨hn, hcop⟩
  have hdisjoint : Disjoint
      ((Icc 1 x).filter ((a * p).Coprime ·))
      ((Icc 1 x).filter (fun n => a.Coprime n ∧ p ∣ n)) := by
    refine Finset.disjoint_left.2 ?_
    intro n hn hnd
    have hnp := (Nat.coprime_mul_iff_left.1 (mem_filter.1 hn).2).2
    exact (hp.coprime_iff_not_dvd.1 hnp) (mem_filter.1 hnd).2.2
  rw [hunion]
  exact (card_union_of_disjoint hdisjoint).symm

theorem primeCounting_coprime_510510 (x : ℕ) :
    Nat.primeCounting x ≤ 7 + (#{n ∈ Icc 1 x | (510510 : ℕ).Coprime n}) := by
  have hsubset : Nat.primesLE x ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) ∪
      ((Icc 1 x).filter ((510510 : ℕ).Coprime ·)) := by
    intro p hp
    obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.1 hp
    by_cases h : p ∣ 510510
    · apply mem_union_left
      rw [show (510510 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 * 17 by decide] at h
      simp only [hprime.dvd_mul] at h
      simp only [mem_insert, mem_singleton]
      have h2 := (show Nat.Prime 2 by decide)
      have h3 := (show Nat.Prime 3 by decide)
      have h5 := (show Nat.Prime 5 by decide)
      have h7 := (show Nat.Prime 7 by decide)
      have h11 := (show Nat.Prime 11 by decide)
      have h13 := (show Nat.Prime 13 by decide)
      have h17 := (show Nat.Prime 17 by decide)
      simpa only [Nat.prime_dvd_prime_iff_eq hprime h2, Nat.prime_dvd_prime_iff_eq hprime h3,
        Nat.prime_dvd_prime_iff_eq hprime h5, Nat.prime_dvd_prime_iff_eq hprime h7,
        Nat.prime_dvd_prime_iff_eq hprime h11, Nat.prime_dvd_prime_iff_eq hprime h13,
        Nat.prime_dvd_prime_iff_eq hprime h17, or_assoc] using h
    · exact mem_union_right _ (mem_filter.2
        ⟨mem_Icc.2 ⟨hprime.pos, hpx⟩, (hprime.coprime_iff_not_dvd.2 h).symm⟩)
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card hsubset).trans (by
    simpa only [show ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ).card = 7 by decide]
      using Finset.card_union_le ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ)
        ((Icc 1 x).filter ((510510 : ℕ).Coprime ·)))

theorem coprimeCount_one (x : ℕ) : (#{n ∈ Icc 1 x | (1 : ℕ).Coprime n}) = x := by
  simp [Nat.card_Icc]

theorem coprimeCount_diff {a p : ℕ} (hp : p.Prime) (ha : a.Coprime p) (x : ℕ) :
    (#{n ∈ Icc 1 x | (a * p).Coprime n}) = (#{n ∈ Icc 1 x | a.Coprime n}) - (#{n ∈ Icc 1 (x / p) | a.Coprime n}) := by
  have h := coprimeCount_split hp ha x
  omega

theorem wheel_count_small (x : ℕ) :
    (#{n ∈ Icc 1 x | (510510 : ℕ).Coprime n}) =
      (#{n ∈ Icc 1 x | (30030 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 17) | (30030 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 30030) (p := 17) (by decide) (by decide) x

theorem coprimeCount_30030 (x : ℕ) :
    (#{n ∈ Icc 1 x | (30030 : ℕ).Coprime n}) = (#{n ∈ Icc 1 x | (2310 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 13) | (2310 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 2310) (p := 13) (by decide) (by decide) x

theorem coprimeCount_2310 (x : ℕ) :
    (#{n ∈ Icc 1 x | (2310 : ℕ).Coprime n}) = (#{n ∈ Icc 1 x | (210 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 11) | (210 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 210) (p := 11) (by decide) (by decide) x

theorem coprimeCount_210 (x : ℕ) :
    (#{n ∈ Icc 1 x | (210 : ℕ).Coprime n}) = (#{n ∈ Icc 1 x | (30 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 7) | (30 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 30) (p := 7) (by decide) (by decide) x

theorem coprimeCount_30 (x : ℕ) :
    (#{n ∈ Icc 1 x | (30 : ℕ).Coprime n}) = (#{n ∈ Icc 1 x | (6 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 5) | (6 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 6) (p := 5) (by decide) (by decide) x

theorem coprimeCount_6 (x : ℕ) :
    (#{n ∈ Icc 1 x | (6 : ℕ).Coprime n}) = (#{n ∈ Icc 1 x | (2 : ℕ).Coprime n}) - (#{n ∈ Icc 1 (x / 3) | (2 : ℕ).Coprime n}) := by
  exact coprimeCount_diff (a := 2) (p := 3) (by decide) (by decide) x

theorem coprimeCount_2 (x : ℕ) : (#{n ∈ Icc 1 x | (2 : ℕ).Coprime n}) = x - x / 2 := by
  simpa only [Nat.one_mul, coprimeCount_one] using
    coprimeCount_diff (a := 1) (p := 2) (by decide) (by decide) x

theorem totient_510510 : Nat.totient 510510 = 92160 := by
  have h17 : Nat.totient 510510 = Nat.totient 30030 * Nat.totient 17 := by
    rw [show (510510 : ℕ) = 30030 * 17 by decide,
      Nat.totient_mul (by decide : Nat.Coprime 30030 17)]
  have h13 : Nat.totient 30030 = Nat.totient 2310 * Nat.totient 13 := by
    rw [show (30030 : ℕ) = 2310 * 13 by decide,
      Nat.totient_mul (by decide : Nat.Coprime 2310 13)]
  have h11 : Nat.totient 2310 = Nat.totient 210 * Nat.totient 11 := by
    rw [show (2310 : ℕ) = 210 * 11 by decide,
      Nat.totient_mul (by decide : Nat.Coprime 210 11)]
  have h7 : Nat.totient 210 = Nat.totient 30 * Nat.totient 7 := by
    rw [show (210 : ℕ) = 30 * 7 by decide,
      Nat.totient_mul (by decide : Nat.Coprime 30 7)]
  have h5 : Nat.totient 30 = Nat.totient 6 * Nat.totient 5 := by
    rw [show (30 : ℕ) = 6 * 5 by decide,
      Nat.totient_mul (by decide : Nat.Coprime 6 5)]
  rw [h17, h13, h11, h7, h5,
    show Nat.totient 6 = 2 by decide,
    show Nat.totient 5 = 4 by decide,
    show Nat.totient 7 = 6 by decide,
    show Nat.totient 11 = 10 by decide,
    show Nat.totient 13 = 12 by decide,
    show Nat.totient 17 = 16 by decide]

theorem primeCounting_wheel_block (x : ℕ) :
    Nat.primeCounting x ≤ 7 + 92160 * (x / 510510 + 1) := by
  have h := Nat.Ico_filter_coprime_le (a := 510510) 1 x (by decide)
  rw [totient_510510, add_comm 1 x, Finset.Ico_add_one_right_eq_Icc] at h
  exact (primeCounting_coprime_510510 x).trans (Nat.add_le_add_left h 7)

theorem two_endpoint {d : ℕ} (hd : 2 ≤ d) :
    Nat.primeCounting (21 * 10 ^ d) < 4 * 10 ^ d := by
  by_cases hbig : 6 ≤ d
  · have hs : 1000000 ≤ 10 ^ d := calc
      1000000 = 10 ^ 6 := by decide
      _ ≤ 10 ^ d := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hbig
    have h := primeCounting_wheel_block (21 * 10 ^ d)
    omega
  have h := primeCounting_coprime_510510 (21 * 10 ^ d)
  interval_cases d <;>
    simp only [wheel_count_small, coprimeCount_30030, coprimeCount_2310, coprimeCount_210,
      coprimeCount_30, coprimeCount_6, coprimeCount_2] at h <;> omega

theorem pi_213 : Nat.primeCounting 213 < 52 := by
  have h := primeCounting_coprime_510510 213
  simp only [wheel_count_small, coprimeCount_30030, coprimeCount_2310, coprimeCount_210,
    coprimeCount_30, coprimeCount_6, coprimeCount_2] at h
  omega

theorem pi_310 : Nat.primeCounting 310 < 90 := by
  have h := primeCounting_coprime_510510 310
  simp only [wheel_count_small, coprimeCount_30030, coprimeCount_2310, coprimeCount_210,
    coprimeCount_30, coprimeCount_6, coprimeCount_2] at h
  omega

theorem primeCounting_half (k : ℕ) : Nat.primeCounting k ≤ k / 2 + 1 := by
  by_cases hk : 2 ≤ k
  · have h := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide) (by decide) (k - 2)
    rw [Nat.add_sub_cancel' hk, show Nat.primeCounting 2 = 1 by decide,
      show Nat.totient 2 = 1 by decide] at h
    omega
  · interval_cases k <;> decide

theorem primeCounting_third {k : ℕ} (hk : 6 ≤ k) : Nat.primeCounting k ≤ k / 3 + 3 := by
  have h := Nat.primeCounting_add_le (a := 6) (k := 6) (by decide) (by decide) (k - 6)
  rw [Nat.add_sub_cancel' hk, show Nat.primeCounting 6 = 3 by decide,
    show Nat.totient 6 = 2 by decide] at h
  omega

theorem primeCounting_lt_self_of_two_le {k : ℕ} (hk : 2 ≤ k) : Nat.primeCounting k < k := by
  by_cases h : k = 2
  · subst k
    decide
  have ht := primeCounting_half k
  omega

theorem place_decompose {q : ℕ} (hq : 0 < q) :
    ∃ d : ℕ, 10 ^ (Nat.digits 10 q).length = 10 * 10 ^ d ∧ 10 ^ d ≤ q := by
  refine ⟨Nat.log 10 q, ?_, ?_⟩
  · rw [Nat.length_digits 10 q (by decide) hq.ne', pow_succ']
  · exact Nat.pow_log_le_self 10 hq.ne'

theorem twoCat_le (p : ℕ) {q : ℕ} (hq : q.Prime) : (p * 10 ^ (Nat.digits 10 q).length + q) ≤ (10 * p + 1) * q := by
  have hplace := Nat.base_pow_length_digits_le 10 q (by decide) hq.ne_zero
  have h := Nat.mul_le_mul_left p hplace
  nlinarith

theorem pi_twoCat_pos (p : ℕ) {q : ℕ} (hq : q.Prime) :
    0 < Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) := by
  have h := hq.two_le
  have hle : q ≤ (p * 10 ^ (Nat.digits 10 q).length + q) := by simp
  by_contra hn
  have hz : Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) = 0 := by omega
  have := Nat.primeCounting_eq_zero_iff.1 hz
  omega

theorem three_endpoint_large {s : ℕ} (hs : 100 ≤ s) :
    Nat.primeCounting (31 * s) < 9 * s := by
  have h : 30 ≤ 31 * s := by omega
  have hb := Nat.primeCounting_add_le (a := 30) (k := 30) (by decide) (by decide) (31 * s - 30)
  rw [Nat.add_sub_cancel' h, show Nat.primeCounting 30 = 10 by decide,
    show Nat.totient 30 = 8 by decide] at hb
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem two_square_does_not_divide {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    ¬ 4 * q ∣ Nat.primeCounting ((2 * 10 ^ (Nat.digits 10 q).length + q)) := by
  obtain ⟨d, hd, hlow⟩ := place_decompose hq.pos
  by_cases hsmall : d = 1 ∧ q < 13
  · rcases hsmall with ⟨rfl, hq13⟩
    have hq10 : 10 ≤ q := by simpa using hlow
    interval_cases q <;> first | (exfalso; exact (by decide : ¬ Nat.Prime _) hq) | decide
  suffices hbound : Nat.primeCounting ((2 * 10 ^ (Nat.digits 10 q).length + q)) < 4 * q by
    exact fun h => (not_le_of_gt hbound) (Nat.le_of_dvd (pi_twoCat_pos 2 hq) h)
  rw [hd]
  by_cases hbig : 2 ≤ d
  · apply endpoint_excludes hlow (by decide)
    convert two_endpoint hbig using 2 <;> ring
  interval_cases d
  · norm_num
    exact endpoint_excludes (base := 20) (q₀ := 3) (c := 4) (by omega) (by decide) (by decide)
  · norm_num
    exact endpoint_excludes (base := 200) (q₀ := 13) (c := 4) (by omega) (by decide) pi_213

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem pi_threeCat_lt {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    Nat.primeCounting ((3 * 10 ^ (Nat.digits 10 q).length + q)) < 9 * q := by
  obtain ⟨d, hd, hlow⟩ := place_decompose hq.pos
  rw [hd]
  by_cases hbig : 2 ≤ d
  · have hs : 100 ≤ 10 ^ d := by
      calc
        100 = 10 ^ 2 := by decide
        _ ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hbig
    apply endpoint_excludes hlow (by decide)
    convert three_endpoint_large hs using 2 <;> ring
  interval_cases d
  · norm_num
    exact endpoint_excludes (base := 30) (q₀ := 4) (c := 9) (by omega) (by decide) (by decide)
  · norm_num
    have hq10 : 10 ≤ q := by simpa using hlow
    exact endpoint_excludes (base := 300) (q₀ := 10) (c := 9) hq10 (by decide) pi_310

theorem left_square_does_not_divide {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ¬ p * p * q ∣ Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  by_cases hp5 : 5 ≤ p
  · have hmul := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p hp5)
    have hqk : q ≤ (p * 10 ^ (Nat.digits 10 q).length + q) := by simp
    have hthird := primeCounting_third (show 6 ≤ (p * 10 ^ (Nat.digits 10 q).length + q) by omega)
    have hthird' : 3 * Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) ≤ (p * 10 ^ (Nat.digits 10 q).length + q) + 9 := by omega
    have hbound := twoCat_le p hq
    have hprod : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
    have hlt : Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) < p * p * q := by
      nlinarith only [hmul, hthird', hbound, hprod, hq2]
    exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (pi_twoCat_pos p hq) h)
  interval_cases p
  · exact two_square_does_not_divide hq hpq
  · exact fun h => (not_le_of_gt (pi_threeCat_lt hq hpq)) (Nat.le_of_dvd (pi_twoCat_pos 3 hq) h)
  · exact ((by decide : ¬ Nat.Prime 4) hp).elim

theorem right_square_does_not_divide {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ¬ p * (q * q) ∣ Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  by_cases hq5 : 5 ≤ q
  · have hmul := Nat.mul_le_mul_left p (Nat.mul_le_mul_right q hq5)
    have hpq' : 0 < p * 10 ^ (Nat.digits 10 q).length := Nat.mul_pos hp.pos (by positivity)
    have hqk : q + 1 ≤ (p * 10 ^ (Nat.digits 10 q).length + q) := by omega
    have hthird := primeCounting_third (show 6 ≤ (p * 10 ^ (Nat.digits 10 q).length + q) by omega)
    have hthird' : 3 * Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) ≤ (p * 10 ^ (Nat.digits 10 q).length + q) + 9 := by omega
    have hbound := twoCat_le p hq
    have hprod : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
    have hlt : Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) < p * (q * q) := by
      nlinarith only [hmul, hthird', hbound, hprod, hq5]
    exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (pi_twoCat_pos p hq) h)
  interval_cases q <;> interval_cases p <;>
    first | (exfalso; exact (by decide : ¬ Nat.Prime _) hp) |
      (exfalso; exact (by decide : ¬ Nat.Prime _) hq) | decide

theorem squarefree_of_at_most_two {k : ℕ} (hk : 1 ≤ k)
    (hcat : k = distinctCat (Nat.primeCounting k)) (hcard : (Nat.primeCounting k).primeFactors.card ≤ 2) :
    Squarefree (Nat.primeCounting k) := by
  let n := Nat.primeCounting k
  change k = distinctCat n at hcat
  change n.primeFactors.card ≤ 2 at hcard
  change Squarefree n
  have hlen : (n.primeFactors.sort (· ≤ ·)).length ≤ 2 := by simpa using hcard
  cases hf : n.primeFactors.sort (· ≤ ·) with
  | nil =>
    simp [distinctCat, hf, catList] at hcat
    omega
  | cons p tail =>
    have hpMem : p ∈ n.primeFactors := by
      have hm : p ∈ n.primeFactors.sort (· ≤ ·) := by rw [hf]; simp
      simpa using hm
    obtain ⟨hp, hpd, hn⟩ := Nat.mem_primeFactors.1 hpMem
    cases tail with
    | nil =>
      have heq : k = p := by simpa [distinctCat, hf, catList] using hcat
      have hprimeCount : n < p := by
        dsimp [n]
        rw [heq]
        exact primeCounting_lt_self_of_two_le hp.two_le
      exact (not_le_of_gt hprimeCount (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpd)).elim
    | cons q tail =>
      have htail : tail = [] := by
        have hsmall : (p :: q :: tail).length ≤ 2 := by simpa [hf] using hlen
        simpa using hsmall
      subst tail
      have hqMem : q ∈ n.primeFactors := by
        have hm : q ∈ n.primeFactors.sort (· ≤ ·) := by rw [hf]; simp
        simpa using hm
      obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.1 hqMem
      have hord := n.primeFactors.sortedLT_sort
      rw [hf] at hord
      have hpq : p < q := by simpa [List.sortedLT_iff_pairwise] using hord
      have hkcat : k = (p * 10 ^ (Nat.digits 10 q).length + q) := by simpa [distinctCat, hf, catList] using hcat
      have hπ : n = Nat.primeCounting ((p * 10 ^ (Nat.digits 10 q).length + q)) := congrArg Nat.primeCounting hkcat
      have hcop : p.Coprime q := hp.coprime_iff_not_dvd.2 fun h =>
        hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hrr
      have hrd : r ∣ n := (dvd_mul_right r r).trans hrr
      have hrMem := Nat.mem_primeFactors.2 ⟨hr, hrd, hn⟩
      have hm : r ∈ n.primeFactors.sort (· ≤ ·) := by simpa using hrMem
      rw [hf] at hm
      have hrpq : r = p ∨ r = q := by simpa using hm
      rcases hrpq with hrp | hrq
      · subst r
        have hd := (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd
          (show p ^ 2 ∣ n by simpa [pow_two] using hrr) hqd
        exact left_square_does_not_divide hp hq hpq (by simpa [pow_two, hπ] using hd)
      · subst r
        have hd := (hcop.pow_right 2).mul_dvd_of_dvd_of_dvd hpd
          (show q ^ 2 ∣ n by simpa [pow_two] using hrr)
        exact right_square_does_not_divide hp hq hpq (by simpa [pow_two, hπ] using hd)

/-- A fixed point of prime counting after distinct concatenation with support of size three. -/
def H1 : Prop := ∀ n : ℕ, n.primeFactors.card = 3 →
  Nat.primeCounting (distinctCat n) = n → Squarefree n

/-- The same fixed point condition with at least four distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n.primeFactors.card →
  Nat.primeCounting (distinctCat n) = n → Squarefree n

theorem main : H1 → H2 → OMA.R_oeis_a251360_R1.H2 := by
  intro hthree hlarge k hk hcat
  let n := Nat.primeCounting k
  have hfix : Nat.primeCounting (distinctCat n) = n :=
    congrArg Nat.primeCounting hcat.symm
  by_cases hsmall : n.primeFactors.card ≤ 2
  · exact squarefree_of_at_most_two hk hcat hsmall
  by_cases hcard : n.primeFactors.card = 3
  · exact hthree n hcard hfix
  · exact hlarge n (by omega) hfix

end OMA.R_oeis_a251360_R1_H2_R1
