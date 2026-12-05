import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2

/-!
# A uniform tail bound for the medium-prime carry test

For p ≥ 11 the two-state count of digit continuations with too few carries
has relative size at most 2^h (17/22)^R. Three more digit positions therefore
buy at least one bit of decay. Choose R(p)=log_p(T)-2 and group primes by digit length. A polynomial
scale Y^m ≤ T then covers the entire medium-prime sum with one quarter
of the density allowance, with m independent of Y. The
remaining witness tests only primes above Y. The carry count is the recurrence
in the parent reduction, including the incoming carry at the first digit.
-/

-- Credit: @e-zl

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset

private abbrev count (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0<h then 1 else 0)
    (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))

def H1 : Prop :=
  ∀ p R c h : ℕ, 11 ≤ p →
    let F := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0<h then 1 else 0)
      (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))
    22^R * F R c h ≤ 2^h * (17*p)^R

private lemma count_zero (p R c : ℕ) : count p R c 0 = 0 := by
  induction R generalizing c with
  | zero => rfl
  | succ R ih => change _ * count p R 0 0 + _ * count p R 1 0 = 0; simp [ih]

/-- The carry digit receives half the weight of a digit producing no carry. -/
theorem exponential_tail : H1 := by
  intro p R c h hp
  change 22^R * count p R c h ≤ 2^h * (17*p)^R
  induction R generalizing c h with
  | zero =>
    by_cases pos : 0<h
    · simpa [count,pos] using (Nat.one_le_pow h 2 (by decide))
    · simp [count,pos]
  | succ R ih =>
    cases h with
    | zero => rw [count_zero]; simp
    | succ h =>
      let z := (p+1-c)/2
      have hz : z ≤ p := by dsimp [z]; omega
      have split : z + (p-z) = p := Nat.add_sub_of_le hz
      have weighted : 22*z + 11*(p-z) ≤ 17*p := by dsimp [z] at *; omega
      change 22^(R+1)*(z*count p R 0 (h+1)+(p-z)*count p R 1 h) ≤ _
      calc
        _ = 22*z*(22^R*count p R 0 (h+1)) + 22*(p-z)*(22^R*count p R 1 h) := by ring
        _ ≤ 22*z*(2^(h+1)*(17*p)^R) + 22*(p-z)*(2^h*(17*p)^R) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih 0 (h+1))) (Nat.mul_le_mul_left _ (ih 1 h))
        _ = (22*z+11*(p-z))*(2^(h+1)*(17*p)^R) := by ring
        _ ≤ (17*p)*(2^(h+1)*(17*p)^R) := Nat.mul_le_mul_right _ weighted
        _ = _ := by ring

/- The dyadic reciprocal-prime estimate and the grouping by log_p(T) adapt
the work of Cameron-Lyons (#84081) and Rexarrior (#97439). Here the geometric
tail is for arbitrary multiplicities and both carry states. -/
private lemma prime_dvd_centralBinom {n p : ℕ} (hp : p.Prime) (hgt : n < p) (hle : p ≤ 2 * n) :
    p ∣ n.centralBinom := by
  have h1 : p ∣ (2 * n).factorial := hp.dvd_factorial.mpr hle
  have h2 : ¬ p ∣ n.factorial := fun h => by
    have := hp.dvd_factorial.mp h
    omega
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    simpa [mul_assoc] using hc
  have hdvd : p ∣ (2 * n).choose n * (n.factorial * n.factorial) := by
    rw [hmul]; exact h1
  rcases hp.dvd_mul.mp hdvd with h | h
  · simpa [Nat.centralBinom] using h
  · rcases hp.dvd_mul.mp h with h' | h' <;> exact absurd h' h2

private lemma dyadic_prime_recip_le (j : ℕ) (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (2 : ℝ) / (j : ℝ) := by
  set Q := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  set n := 2 ^ j
  have h2n : 2 ^ (j + 1) = 2 * n := by ring
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n.centralBinom := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hIoc := Finset.mem_Ioc.mp hmem.1
      rw [h2n] at hIoc
      exact prime_dvd_centralBinom hmem.2 hIoc.1 hIoc.2
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hprod_le : (∏ p ∈ Q, p) ≤ 2 ^ (2 * n) := by
    calc ∏ p ∈ Q, p ≤ n.centralBinom := Nat.le_of_dvd hcb_pos hprod_dvd
      _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
      _ = 2 ^ (2 * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow_le : (2 ^ j) ^ Q.card ≤ ∏ p ∈ Q, p := by
    calc (2 ^ j) ^ Q.card = ∏ _p ∈ Q, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        omega
  have hcard_mul : j * Q.card ≤ 2 * n := by
    have hpow : 2 ^ (j * Q.card) ≤ 2 ^ (2 * n) := by
      rw [pow_mul]
      exact hpow_le.trans hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ Q, (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_gt : (n : ℝ) < (p : ℝ) := by exact_mod_cast hIoc.1
        exact one_div_le_one_div_of_le hn_pos (le_of_lt hp_gt)
    _ = (Q.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hj_pos]
        have hR : (j : ℝ) * (Q.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_mul
        linarith

private lemma band_sum_le_three (L m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1)),
      (2 : ℝ) / (j : ℝ)) ≤ 3 := by
  set S := (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have ha_prop := (Finset.mem_filter.mp ha_mem).2
    have hb_prop := (Finset.mem_filter.mp hb_mem).2
    set S1 := S.filter (fun j => j ≤ a + 1)
    set S2 := S.filter (fun j => a + 2 ≤ j)
    have hS_split : (∑ j ∈ S, (2 : ℝ) / (j : ℝ)) =
        (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) + (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      have hunion : S1 ∪ S2 = S := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : j ≤ a + 1 <;> [left; right] <;> exact ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hS1_sub : S1 ⊆ {a, a + 1} := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).1
      have hjle := (Finset.mem_filter.mp hj).2
      have hja : a ≤ j := Finset.min'_le S j hjS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hS1_card : S1.card ≤ 2 := (Finset.card_le_card hS1_sub).trans Finset.card_le_two
    have hS1_le : (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) ≤ 2 := by
      calc ∑ j ∈ S1, (2 : ℝ) / (j : ℝ)
          ≤ ∑ _j ∈ S1, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj2 : 2 ≤ j := ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).1
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            rw [div_le_one (by linarith)]
            exact hjR
        _ = (S1.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hS1_card
    have hS2_le : (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) ≤ 1 := by
      by_cases hS2ne : S2.Nonempty
      · have hab : a + 2 ≤ b := by
          obtain ⟨j, hj⟩ := hS2ne
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          have hjb : j ≤ b := Finset.le_max' S j hjS
          omega
        have hS2_sub : S2 ⊆ Finset.Icc (a + 2) b := by
          intro j hj
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨hj2, Finset.le_max' S j hjS⟩
        have hS2_card : S2.card ≤ b - (a + 1) := by
          have hc := Finset.card_le_card hS2_sub
          rw [Nat.card_Icc] at hc
          omega
        have hL_pos : 0 < L := by
          have := hb_prop.2.1
          have := ha_prop.1
          nlinarith
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        have hdiff_mul : (b - (a + 1)) * (m * (m + 1)) ≤ L := by
          have h1 : (a + 1) * (m + 1) ≥ L + 1 := ha_prop.2.2
          have h2 : b * m ≤ L := hb_prop.2.1
          have h3 : (b - (a + 1)) * (m * (m + 1)) + (a + 1) * (m + 1) * m = b * m * (m + 1) := by
            zify [show a + 1 ≤ b by omega]
            ring
          nlinarith
        have hterm : ∀ j ∈ S2, (2 : ℝ) / (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := by
          intro j hj
          have hj_ge : a + 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          rw [div_le_div_iff₀ hj_pos hL_posR]
          have hnat : L ≤ j * (m + 1) := by
            have := ha_prop.2.2
            nlinarith
          have hR : (L : ℝ) ≤ (j : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        calc ∑ j ∈ S2, (2 : ℝ) / (j : ℝ)
            ≤ ∑ _j ∈ S2, 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := Finset.sum_le_sum hterm
          _ = (S2.card : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b - (a + 1) : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hS2_card
              · positivity
          _ ≤ 1 := by
              rw [mul_div_assoc', div_le_one hL_posR]
              have hR : ((b - (a + 1) : ℕ) : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ (L : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr hdiff_mul
                push_cast at this ⊢
                linarith
              have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hnonneg : 0 ≤ ((b - (a + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
              nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS2ne, Finset.sum_empty]
        norm_num
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

private lemma weighted_tail_bound {u B T Y : ℕ} (hu : 2 ≤ u)
    (hB : 3 ≤ B) (hT : 1 ≤ T) (hYT : Y ^ (u + 2) ≤ T) :
    (∑ p ∈ (Ioc B Y).filter Nat.Prime,
      (17 / 22 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ 15 * (17 / 22 : ℝ) ^ u := by
  set P := (Finset.Ioc B Y).filter Nat.Prime
  set L := Nat.log 2 T
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  let Q : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hmaps : ∀ p ∈ P,
      Nat.log p T ∈ Finset.Icc (u + 2) L ∧
      Nat.log 2 (p - 1) ∈ S (Nat.log p T) ∧
      p ∈ Q (Nat.log 2 (p - 1)) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp5 : 5 ≤ p := by
      have hp4 : 4 ≤ p := by omega
      have hne4 : p ≠ 4 := fun h => by rw [h] at hpP; norm_num at hpP
      omega
    set m := Nat.log p T
    set j := Nat.log 2 (p - 1)
    have hm_ge : u + 2 ≤ m := by
      have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hIoc.2 (u + 2)).trans hYT
      exact Nat.le_log_of_pow_le hpP.one_lt hpow
    have hm_le : m ≤ L := by
      have h2m : 2 ^ m < 2 ^ (L + 1) := by
        calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hpP.two_le m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m
      omega
    have hj_ge : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p - 1)
    have h2j_lt : 2 ^ j < p := by
      have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      omega
    have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
      have h1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      omega
    have hjm_le : j * m ≤ L := by
      have hpow : 2 ^ (j * m) < 2 ^ (L + 1) := by
        calc 2 ^ (j * m) = (2 ^ j) ^ m := pow_mul 2 j m
          _ ≤ p ^ m := Nat.pow_le_pow_left (le_of_lt h2j_lt) m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      omega
    have hj_le_L : j < L + 1 := by
      have : 2 ≤ m := by omega
      nlinarith
    have hL_lt : L < (j + 1) * (m + 1) := by
      have hpow : 2 ^ L < 2 ^ ((j + 1) * (m + 1)) := by
        calc 2 ^ L ≤ T := h2L_le
          _ < p ^ (m + 1) := Nat.lt_pow_succ_log_self hpP.one_lt T
          _ ≤ (2 ^ (j + 1)) ^ (m + 1) := Nat.pow_le_pow_left hp_le_2j1 (m + 1)
          _ = 2 ^ ((j + 1) * (m + 1)) := (pow_mul 2 (j + 1) (m + 1)).symm
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    refine ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_L, hj_ge, hjm_le, hL_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hpP⟩
  -- Group P by m = Nat.log p T, then by j = Nat.log 2 (p - 1)
  have hstep1 :
      (∑ p ∈ P, (17 / 22 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (17 / 22 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) := by
    have hfiber :
        (∑ p ∈ P, (17 / 22 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) =
        ∑ m ∈ Finset.Icc (u + 2) L,
          ∑ p ∈ P.filter (fun p => Nat.log p T = m), (17 / 22 : ℝ) ^ (m - 2) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log p T)
        (fun p hp => (hmaps p hp).1)]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro m _
    set Pm := P.filter (fun p => Nat.log p T = m)
    have hfactor :
        (∑ p ∈ Pm, (17 / 22 : ℝ) ^ (m - 2) / (p : ℝ)) =
        (17 / 22 : ℝ) ^ (m - 2) * ∑ p ∈ Pm, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfiber2 :
        (∑ p ∈ Pm, (1 : ℝ) / (p : ℝ)) =
        ∑ j ∈ S m, ∑ p ∈ Pm.filter (fun p => Nat.log 2 (p - 1) = j), (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 (p - 1))]
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog := (Finset.mem_filter.mp hp).2
      rw [← hlog]
      exact (hmaps p hpP).2.1
    rw [hfiber2]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpPm := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hpP := (Finset.mem_filter.mp hpPm).1
      rw [← hj]
      exact (hmaps p hpP).2.2
    · intro p _ _; positivity
  have hstep2 :
      (∑ m ∈ Finset.Icc (u + 2) L, (17 / 22 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (17 / 22 : ℝ) ^ (m - 2) * 3 := by
    apply Finset.sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm2 : 2 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    calc ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ S m, (2 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := by
            have := ((Finset.mem_filter.mp hj).2).1
            omega
          exact dyadic_prime_recip_le j hj1
      _ ≤ 3 := band_sum_le_three L m hm2
  have hstep3 :
      (∑ m ∈ Finset.Icc (u + 2) L, (17 / 22 : ℝ) ^ (m - 2) * 3) ≤ (15 : ℝ) * (17 / 22 : ℝ) ^ u := by
    by_cases hLu : u + 2 ≤ L
    · set K := L - (u + 2) + 1
      have hreindex :
          (∑ m ∈ Finset.Icc (u + 2) L, (17 / 22 : ℝ) ^ (m - 2) * 3) =
          3 * (17 / 22 : ℝ) ^ u * ∑ r ∈ Finset.range K, (17 / 22 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - (u + 2)) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m1 hm1 m2 hm2 h
          have := Finset.mem_Icc.mp hm1
          have := Finset.mem_Icc.mp hm2
          omega
        · intro r hr
          refine ⟨u + 2 + r, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
          have := Finset.mem_range.mp hr
          omega
        · intro m hm
          have := Finset.mem_Icc.mp hm
          rw [show m - 2 = u + (m - (u + 2)) by omega, pow_add]
          ring
      rw [hreindex]
      have hgeom : (∑ r ∈ Finset.range K, (17 / 22 : ℝ) ^ r) ≤ 5 := by
        rw [geom_sum_eq (by norm_num : (17 / 22 : ℝ) ≠ 1)]
        have heq : ((17 / 22 : ℝ) ^ K - 1) / (17 / 22 - 1) = (22/5) * (1 - (17 / 22 : ℝ) ^ K) := by ring
        rw [heq]
        have hnn : (0 : ℝ) ≤ (17 / 22 : ℝ) ^ K := by positivity
        linarith
      nlinarith [show (0 : ℝ) ≤ (17 / 22 : ℝ) ^ u by positivity]
    · have hempty : Finset.Icc (u + 2) L = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  exact hstep1.trans (hstep2.trans hstep3)

private abbrev depth (k s D : ℕ) := 3*Nat.clog 2 (120*D*(k+1)*(s+1)*2^(s+1))

private abbrev entry (T p e i : ℕ) :=
  let R := Nat.log p T-2
  let δ := if p≤2*i then 1 else 0
  ((T-1)/p^(e+R)+1) * count p R (if e=1 then δ else 0) (e-δ)

private lemma real_moment (v R p t : ℕ) (h : 22^R*v ≤ 2^t*(17*p)^R) :
    (v : ℝ) ≤ (2:ℝ)^t*(17/22)^R*(p:ℝ)^R := by
  have m : (22:ℝ)^R*(v:ℝ) ≤ 2^t*(17*(p:ℝ))^R := by exact_mod_cast h
  rw [div_pow, mul_div_assoc', div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_pow] at m
  linarith only [m]

private lemma entry_real (moment : H1) {T p e s : ℕ} (hp : 11≤p) (hT : 0<T)
    (hle : 2≤Nat.log p T) (lo : 1≤e) (hi : e ≤ s+1) (i : ℕ) :
    (entry T p e i : ℝ) ≤ 2*(T:ℝ)*2^(s+1)*((17/22 : ℝ)^(Nat.log p T-2)/(p:ℝ)) := by
  let R := Nat.log p T-2
  let δ := if p≤2*i then 1 else 0
  let C : ℕ := count p R (if e=1 then δ else 0) (e-δ)
  have pp : 0<p := by omega
  have pR : 0<(p:ℝ) := by exact_mod_cast pp
  have m : 22^R*C ≤ 2^(e-δ)*(17*p)^R := moment p R _ _ hp
  have m' := m.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    ((Nat.sub_le e δ).trans hi)))
  have countBound := real_moment C R p (s+1) m'
  have prT : p^(R+1) ≤ T := (Nat.pow_le_pow_right pp (by dsimp [R]; omega)).trans
    (Nat.pow_log_le_self p (by omega))
  have den : p^(R+1) ≤ p^(e+R) := Nat.pow_le_pow_right pp (by omega)
  have blocks : ((T-1)/p^(e+R)+1)*p^(R+1) ≤ 2*T := by
    have h := (Nat.mul_le_mul_left ((T-1)/p^(e+R)) den).trans (Nat.div_mul_le_self (T-1) _)
    rw [Nat.add_mul,one_mul]; omega
  let N : ℕ := (T-1)/p^(e+R)+1
  have br : (↑N : ℝ)*(p:ℝ)^(R+1) ≤ 2*(T:ℝ) := by exact_mod_cast blocks
  have budget := mul_le_mul_of_nonneg_right br (show (0:ℝ) ≤ 2^(s+1)*(17/22)^R by positivity)
  change ((N*C : ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left countBound (by positivity : (0:ℝ)≤N)).trans
  change _ ≤ 2*(T:ℝ)*2^(s+1)*((17/22 : ℝ)^R/(p:ℝ))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ pR).2
  rw [pow_succ] at budget
  nlinarith only [budget]

private lemma all_entries (moment : H1) {k B s Y D T : ℕ} (hk : 8≤k) (hB : k+1≤B)
    (hD : 0<D) (hT : 0<T) (scale : Y^(depth k s D+2) ≤ T) :
    4*D*(∑ p ∈ (Ioc B Y).filter Nat.Prime, ∑ e ∈ Icc 1 (s+1),
      ∑ i ∈ range (k+1), entry T p e i) ≤ T := by
  let P := (Ioc B Y).filter Nat.Prime
  let W (p : ℕ) := (17/22 : ℝ)^(Nat.log p T-2)/(p:ℝ)
  let b := Nat.clog 2 (120*D*(k+1)*(s+1)*2^(s+1))
  let u := 3*b
  have ceil : 120*D*(k+1)*(s+1)*2^(s+1) ≤ 2^b := Nat.le_pow_clog (by decide) _
  have bpos : 0<b := by
    by_contra! h
    have eq : b=0 := by omega
    rw [eq,pow_zero] at ceil
    have aa : 0<2^(s+1) := by positivity
    nlinarith only [Nat.mul_le_mul_right (k+1) (show 120 ≤ 120*D by omega),
      Nat.mul_le_mul_right (s+1) (show 120 ≤ 120*D*(k+1) by nlinarith),
      Nat.le_mul_of_pos_right (120*D*(k+1)*(s+1)) aa,ceil]
  have ub : 2≤u := by dsimp [u]; omega
  have bit : 2^b * 17^u ≤ 22^u := by
    simpa only [u,mul_pow,← pow_mul] using Nat.pow_le_pow_left (by decide : 2*17^3 ≤ 22^3) b
  have ar : 120*D*(k+1)*(s+1)*2^(s+1)*17^u ≤ 22^u := (Nat.mul_le_mul_right _ ceil).trans bit
  have er : (120:ℝ)*D*((k:ℝ)+1)*((s:ℝ)+1)*2^(s+1)*(17/22)^u ≤ 1 := by
    rw [div_pow]
    have v : (120:ℝ)*D*((k:ℝ)+1)*((s:ℝ)+1)*2^(s+1)*17^u ≤ 22^u := by exact_mod_cast ar
    field_simp
    linarith
  have wt : (∑ p ∈ P, W p) ≤ 15*(17/22 : ℝ)^u := weighted_tail_bound ub (by omega : 3≤B) hT scale
  let A : ℝ := 2*(T:ℝ)*2^(s+1)
  have one (p : ℕ) (hp : p∈P) (e : ℕ) (he : e ∈ Icc 1 (s+1)) (i : ℕ) :
      (entry T p e i : ℝ) ≤ A*W p := by
    obtain ⟨interval,prime⟩ := mem_filter.mp hp
    obtain ⟨gt,le⟩ := mem_Ioc.mp interval
    have prime11 : 11≤p := by
      by_contra! low
      have eq : p=10 := by omega
      exact (by decide : ¬ Nat.Prime 10) (eq ▸ prime)
    have p2 : p^2 ≤ T := ((Nat.pow_le_pow_right (by omega : 0<p) (by omega : 2 ≤ u+2)).trans
      (Nat.pow_le_pow_left le _)).trans scale
    exact entry_real moment prime11 hT (Nat.le_log_of_pow_le (by omega) p2)
      (mem_Icc.mp he).1 (mem_Icc.mp he).2 i
  have sum' : (∑ p ∈ P, ∑ e ∈ Icc 1 (s+1), ∑ i ∈ range (k+1), (entry T p e i : ℝ))
      ≤ ((k:ℝ)+1)*((s:ℝ)+1)*A * ∑ p ∈ P, W p := by
    calc
      _ ≤ ∑ p ∈ P, ∑ _e ∈ Icc 1 (s+1), ∑ _i ∈ range (k+1), A*W p :=
        sum_le_sum (fun p hp => sum_le_sum (fun e he => sum_le_sum (fun i _ => one p hp e he i)))
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        simp [Nat.card_Icc]
        ring
  have weighted := sum'.trans (mul_le_mul_of_nonneg_left wt
    (show (0:ℝ)≤((k:ℝ)+1)*((s:ℝ)+1)*A by dsimp [A]; positivity))
  have total := mul_le_mul_of_nonneg_left weighted (show (0:ℝ)≤4*D by positivity)
  have final := mul_le_mul_of_nonneg_left er (show (0:ℝ)≤T by positivity)
  dsimp only [A] at total
  have realBound : (4:ℝ)*D*(∑ p ∈ P, ∑ e ∈ Icc 1 (s+1),
      ∑ i ∈ range (k+1), (entry T p e i : ℝ)) ≤ (T:ℝ) := total.trans (by nlinarith only [final])
  exact_mod_cast realBound

/-- At a single scale, positive density among parameters passing the tests
above Y suffices if the search interval contains the prescribed periods. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ B A s T Y D : ℕ,
    k+1 ≤ B ∧ k+2 ≤ A ∧ (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧ 2*B ≤ Y ∧ 0<D ∧
    8*D*(k+1) ≤ B^(s+1) ∧ (8*D*(k+1))^2*A ≤ T ∧
    Y^(3*Nat.clog 2 (120*D*(k+1)*(s+1)*2^(s+1))+2) ≤ T ∧
    ∃ S : Finset ℕ, S ⊆ range T ∧ T ≤ D*S.card ∧
      ∀ u ∈ S, let n := A*(u+1)-1
        ∀ p : ℕ, p.Prime → Y<p → p≤n → ∀ e∈Icc 1 (s+1), n%p^e≤k →
          e≤((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j≤2*(n%p^j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro moment high k hk
  obtain ⟨B,A,s,T,Y,D,hB,hA,primeA,powerA,hY,hD,cutoff,large,scale,S,sub,density,test⟩ := high k hk
  let U := Nat.sqrt (A*T)
  let V := 8*D*(k+1)
  have hU : A*T < (U+1)^(s+2) := by
    have sq : A*T < (U+1)^2 := by simpa only [pow_two] using Nat.lt_succ_sqrt (A*T)
    exact sq.trans_le (Nat.pow_le_pow_right (by omega : 0<U+1) (by omega))
  have posA : 0<A := by omega
  have posT : 0<T := (show 0<(8*D*(k+1))^2*A by positivity).trans_le large
  have trunc : V*(T/B^s/B) ≤ T := by
    have least : V ≤ B^s*B := by simpa only [pow_succ] using cutoff
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.mul_le_mul_right _ least).trans (Nat.mul_div_le T _)
  have sqrtBound : V*(U-B) ≤ T := by
    have sq : (V*U)^2 ≤ T^2 := by
      calc
        (V*U)^2 = V^2*(U*U) := by ring
        _ ≤ V^2*(A*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (V^2*A)*T := by ring
        _ ≤ T*T := Nat.mul_le_mul_right _ large
        _ = _ := (pow_two T).symm
    have small : V*U ≤ T := by nlinarith only [sq]
    exact (Nat.mul_le_mul_left V (Nat.sub_le U B)).trans small
  have truncSum : 4*D*((k+1)*(T/B^s/B+(U-B))) ≤ T := by
    dsimp [V] at trunc sqrtBound
    nlinarith only [trunc,sqrtBound]
  have localSum := all_entries moment hk hB hD posT scale
  refine ⟨B,A,s,T,U,Y,fun p _ => Nat.log p T-2,hB,hA,primeA,powerA,hU,hY,S,sub,?_,test⟩
  change (k+1)*(T/B^s/B+(U-B)) +
    (∑ p ∈ (Ioc B Y).filter Nat.Prime, ∑ e ∈ Icc 1 (s+1),
      ∑ i ∈ range (k+1), entry T p e i) < S.card
  by_contra! bad
  have contradiction := Nat.mul_le_mul_left D bad
  nlinarith only [contradiction,density,posT,truncSum,localSum]

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1
