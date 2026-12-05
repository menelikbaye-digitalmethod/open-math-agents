import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R2_H3_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R2_H3_R1_H2_R2

open Finset
open scoped BigOperators

/-- A positive proportion of indices pass the digit tests above the cube-root cutoff
in arbitrarily long initial segments. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ U : ℕ, ∃ T : ℕ, U ≤ T ∧
    let B := 2 * k + 2
    let n := fun t : ℕ => B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
    T ≤ c * ((range T).filter (fun t =>
      ∀ i p : ℕ, i ≤ k → p.Prime → B < p → 2 * n t < p ^ 3 →
        p ∣ n t - i → p ≤ 2 * (((n t - i) / p) % p))).card

/-- In sufficiently long segments with the indicated proportion of indices
passing the upper-range tests, one such index has enough quotient carries
at the primes in the lower range. -/
def H2 : Prop := by
  classical
  exact ∀ k c : ℕ, 0 < c → ∃ U : ℕ, ∀ T : ℕ, U ≤ T →
    let B := 2 * k + 2
    let n := fun t : ℕ => B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
    let S := (range T).filter (fun t =>
      ∀ i p : ℕ, i ≤ k → p.Prime → B < p → 2 * n t < p ^ 3 →
        p ∣ n t - i → p ≤ 2 * (((n t - i) / p) % p))
    T ≤ c * S.card →
    ∃ t ∈ S, ∀ i p : ℕ, i ≤ k → p.Prime → B < p → p ^ 3 ≤ 2 * n t →
      p ∣ n t - i →
      let e := padicValNat p (n t - i)
      let q := (n t - i) / p ^ e
      e ≤ ((Icc 1 (Nat.log p (2 * q))).filter
        (fun j => p ^ j ≤ 2 * (q % p ^ j))).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R2_H3_R1.H2 := by
  classical
  intro h1 h2 _ _ hSmall _ k
  have hpow : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, j < p ^ j := by
    intro p hp j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hle := Nat.mul_le_mul_left (p ^ j) hp.two_le
      omega
  have hmem : ∀ {p n j : ℕ}, p.Prime → 1 ≤ j →
      p ^ j ≤ 2 * (n % p ^ j) →
      j ∈ (Ico 1 (2 * n + 1)).filter (fun l => p ^ l ≤ 2 * (n % p ^ l)) := by
    intro p n j hp hj hc
    have hjp := hpow hp j
    have hm := Nat.mod_le n (p ^ j)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, hc⟩
  have shift : ∀ {n i p e : ℕ}, p.Prime → i ≤ n → i < p ^ e →
      p ^ e ∣ n - i → ∀ J : Finset ℕ,
      (∀ j ∈ J, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p ^ e) % p ^ j)) →
      J.card ≤ ((Ico 1 (2 * n + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    intro n i p e hp hi hia hd J hJ
    refine Finset.card_le_card_of_injOn (fun j : ℕ => e + j) ?_ ?_
    · intro j hj
      obtain ⟨hj₁, hjc⟩ := hJ j hj
      let a := p ^ e
      let b := p ^ j
      let q := (n - i) / a
      have hx : q * a = n - i := Nat.div_mul_cancel hd
      have hnq : n = a * q + i := by
        rw [Nat.mul_comm a q, hx, Nat.sub_add_cancel hi]
      have hr : a * (q % b) + i < a * b := by
        have hb : 0 < b := pow_pos hp.pos _
        have hle := Nat.mul_le_mul_left a
          (show q % b + 1 ≤ b from Nat.mod_lt q hb)
        rw [Nat.mul_add, Nat.mul_one] at hle
        change i < a at hia
        omega
      have hdecomp : n = a * (q % b) + i + (a * b) * (q / b) := calc
        n = a * q + i := hnq
        _ = a * (q % b + b * (q / b)) + i := by rw [Nat.mod_add_div]
        _ = _ := by ring
      have hres : n % (a * b) = a * (q % b) + i := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      refine hmem hp (show 1 ≤ e + j by omega) ?_
      rw [pow_add]
      change a * b ≤ 2 * (n % (a * b))
      rw [hres]
      calc
        a * b ≤ a * (2 * (q % b)) := Nat.mul_le_mul_left a hjc
        _ = 2 * (a * (q % b)) := by ring
        _ ≤ 2 * (a * (q % b) + i) := by omega
    · intro j _ j' _ hj
      exact Nat.add_left_cancel hj
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨c, hc, hWindows⟩ := h1 k
  obtain ⟨U, hJoint⟩ := h2 k c hc
  obtain ⟨T, hUT, hDensity⟩ := hWindows (U + 1)
  let B := 2 * k + 2
  let L := (k + 1) ^ 2
  let M := B.factorial ^ L
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter (fun t =>
    ∀ i p : ℕ, i ≤ k → p.Prime → B < p → 2 * n t < p ^ 3 →
      p ∣ n t - i → p ≤ 2 * (((n t - i) / p) % p))
  change T ≤ c * S.card at hDensity
  obtain ⟨t, ht, hBulk⟩ := hJoint T (by omega) hDensity
  have htS : t ∈ S := ht
  have hTail := (mem_filter.mp htS).2
  have hL : k + 1 ≤ L := by
    change k + 1 ≤ (k + 1) ^ 2
    rw [pow_two]
    simpa only [mul_one] using
      Nat.mul_le_mul_left (k + 1) (show 1 ≤ k + 1 by omega)
  have hM : B ≤ M := by
    refine (Nat.self_le_factorial B).trans ?_
    simpa only [pow_one] using
      Nat.pow_le_pow_right (Nat.factorial_pos B) (show 1 ≤ L by omega)
  have hN : n t + 1 = M * (t + 1) := by
    have hpos : 0 < M * (t + 1) :=
      Nat.mul_pos (pow_pos (Nat.factorial_pos B) _) (by omega)
    change M * (t + 1) - 1 + 1 = M * (t + 1)
    omega
  have hMN : M ≤ M * (t + 1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left M (show 1 ≤ t + 1 by omega)
  have hkn : k < n t := by
    change 2 * k + 2 ≤ M at hM
    omega
  refine ⟨n t, hkn, fun p hp => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hpB : p ≤ B
  · have hd : p ^ L ∣ n t + 1 := by
      rw [hN]
      exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) L).trans
        (Nat.dvd_mul_right M (t + 1))
    have hd' : p ^ (k + 1) ∣ n t + 1 := (pow_dvd_pow p hL).trans hd
    have hsum : ∑ i ∈ range (k + 1), padicValNat p (n t - i) ≤ L := by
      calc
        _ ≤ ∑ _i ∈ range (k + 1), (k + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik := mem_range.mp hi
          have hx : n t - i ≠ 0 := by omega
          by_contra hbad
          have hv : p ^ (k + 1) ∣ n t - i :=
            (padicValNat_dvd_iff_le hx).2 (by omega)
          have hdiff := Nat.dvd_sub hd' hv
          have heq : n t + 1 - (n t - i) = i + 1 := by omega
          rw [heq] at hdiff
          have hle := Nat.le_of_dvd (show 0 < i + 1 by omega) hdiff
          have hlt := hpow hp (k + 1)
          omega
        _ = L := by simp [L, pow_two]
    refine hsum.trans ((hSmall p (n t) L hp (by omega) hd).trans
      (Finset.card_le_card ?_))
    intro j hj
    obtain ⟨hjI, hjc⟩ := mem_filter.mp hj
    exact hmem hp (mem_Icc.mp hjI).1 hjc
  · have hBp : B < p := lt_of_not_ge hpB
    have hres : ∀ j ≤ k, p ∣ n t - j → n t % p = j := by
      intro j hj hjd
      have hjp : j < p := by
        change 2 * k + 2 < p at hBp
        omega
      obtain ⟨m, hm⟩ := hjd
      have hdecomp : n t = j + p * m := by omega
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjp]
    by_cases hex : ∃ i ∈ range (k + 1), p ∣ n t - i
    · obtain ⟨i, hi, hid⟩ := hex
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hsum : ∑ j ∈ range (k + 1), padicValNat p (n t - j) =
          padicValNat p (n t - i) := by
        refine Finset.sum_eq_single_of_mem i hi ?_
        intro j hj hji
        apply padicValNat.eq_zero_of_not_dvd
        intro hjd
        apply hji
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact (hres j hjk hjd).symm.trans (hres i hik hid)
      rw [hsum]
      let x := n t - i
      let e := padicValNat p x
      change e ≤ _
      have hx : x ≠ 0 := by
        change n t - i ≠ 0
        omega
      have he : 1 ≤ e :=
        (padicValNat_dvd_iff_le hx).1 (by simpa only [pow_one] using hid)
      have hie : i < p ^ e := by
        have hpe : p ≤ p ^ e := by
          simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
        change 2 * k + 2 < p at hBp
        omega
      have hed : p ^ e ∣ n t - i := (padicValNat_dvd_iff_le hx).2 le_rfl
      have hin : i ≤ n t := by omega
      by_cases hcut : p ^ 3 ≤ 2 * n t
      · exact (hBulk i p hik hp hBp hcut hid).trans
          (shift hp hin hie hed _ (by
            intro j hj
            obtain ⟨hjI, hjc⟩ := mem_filter.mp hj
            exact ⟨(mem_Icc.mp hjI).1, hjc⟩))
      · have hDigit := hTail i p hik hp hBp (lt_of_not_ge hcut) hid
        have he₁ : e = 1 := by
          by_contra hne
          have hd₂ : p ^ 2 ∣ x :=
            (padicValNat_dvd_iff_le hx).2 (show 2 ≤ e by omega)
          obtain ⟨m, hm⟩ := hd₂
          have hmul : x = p * (p * m) := calc
            x = p ^ 2 * m := hm
            _ = _ := by ring
          have hq : x / p = p * m := by
            rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
          have hzero : (p * m) % p = 0 :=
            Nat.mod_eq_zero_of_dvd ⟨m, rfl⟩
          change p ≤ 2 * ((x / p) % p) at hDigit
          rw [hq, hzero] at hDigit
          omega
        have hSingle : p ^ 1 ≤ 2 * (((n t - i) / p ^ e) % p ^ 1) := by
          simpa only [he₁, pow_one] using hDigit
        have hcard := shift hp hin hie hed {1} (by
          intro j hj
          have hj₁ : j = 1 := mem_singleton.mp hj
          subst j
          exact ⟨le_rfl, hSingle⟩)
        simpa only [he₁, Finset.card_singleton] using hcard
    · have hsum : ∑ i ∈ range (k + 1), padicValNat p (n t - i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨i, hi, hd⟩)
      rw [hsum]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R2_H3_R1_H2_R2
