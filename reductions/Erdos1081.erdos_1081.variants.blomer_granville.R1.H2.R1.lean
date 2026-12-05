import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1
import Mathlib

/-!
Core-truncation and square/non-square discriminant reduction for the Blomer--Granville (2006)
upper bound on sums of two squarefull numbers.

Every positive squarefull (`Nat.Powerful`) integer factors as `u ^ 2 * v ^ 3` with `u ≥ 1, v ≥ 1`.
Splitting `n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 ≤ x` at the core cutoff `T(x) = ⌊(log x) ^ 2⌋`:
- The large-core tail (`v₁ > T(x)` or `v₂ > T(x)`) has cardinality at most `6 * x / √T(x) = O(x / log x)`,
  which is absorbed into `x / (log x) ^ alpha` (proved completely inside `theorem main`).
- `H1` bounds the small-core forms with `IsSquare (v₁ * v₂)` (which reduce to scaled sums of two squares).
- `H2` bounds the small-core forms with `¬ IsSquare (v₁ * v₂)` (the non-square discriminant core of [BlGr06]).
-/

namespace OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1

open Filter

private lemma powerful_prime_dvd_div_pow {m p q e : ℕ} (hm0 : 0 < m) (hpow : m.Powerful)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hdvd : p ^ e ∣ m) (hqdiv : q ∣ m / p ^ e) :
    q ^ 2 ∣ m / p ^ e := by
  have hmul : m / p ^ e * p ^ e = m := Nat.div_mul_cancel hdvd
  have hqm : q ∣ m := hmul ▸ dvd_mul_of_dvd_left hqdiv (p ^ e)
  have hq2m : q ^ 2 ∣ m := hpow q (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0.ne'⟩)
  have hcop : Nat.Coprime (q ^ 2) (p ^ e) := ((Nat.coprime_primes hq hp).mpr hqp).pow 2 e
  rw [← hmul] at hq2m
  exact hcop.dvd_of_dvd_mul_right hq2m

private lemma powerful_exists_sq_mul_cube :
    ∀ m : ℕ, 0 < m → m.Powerful → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m = u ^ 2 * v ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0 hpow
    by_cases hm1 : m = 1
    · exact ⟨1, 1, one_pos, one_pos, by omega⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ^ 2 ∣ m := hpow p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩)
      have hp2_ge : 2 ≤ p := hp.two_le
      have hp2_gt1 : 1 < p ^ 2 := by nlinarith
      by_cases h3 : p ^ 3 ∣ m
      · by_cases h4 : p ^ 4 ∣ m
        · set m' := m / p ^ 2
          have hmul : m' * p ^ 2 = m := Nat.div_mul_cancel hp2
          have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
          have hm'lt : m' < m := by
            rw [← hmul]
            exact lt_mul_of_one_lt_right hm'0 hp2_gt1
          have hpow' : m'.Powerful := by
            intro q hqmem
            rw [Nat.mem_primeFactors] at hqmem
            rcases hqmem with ⟨hq, hqm', _⟩
            by_cases hqp : q = p
            · subst hqp
              rcases h4 with ⟨r, hr⟩
              have hm'eq : m' = p ^ 2 * r := by
                have hpos : 0 < p ^ 2 := by positivity
                apply Nat.eq_of_mul_eq_mul_right hpos
                rw [hmul, hr]
                ring
              exact ⟨r, hm'eq⟩
            · exact powerful_prime_dvd_div_pow hm0 hpow hp hq hqp hp2 hqm'
          rcases ih m' hm'lt hm'0 hpow' with ⟨u, v, hu, hv, hm'eq⟩
          refine ⟨p * u, v, Nat.mul_pos hp.pos hu, hv, ?_⟩
          rw [← hmul, hm'eq]
          ring
        · set m' := m / p ^ 3
          have hmul : m' * p ^ 3 = m := Nat.div_mul_cancel h3
          have hp3_gt1 : 1 < p ^ 3 := by
            rw [pow_succ]
            nlinarith
          have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
          have hm'lt : m' < m := by
            rw [← hmul]
            exact lt_mul_of_one_lt_right hm'0 hp3_gt1
          have hpow' : m'.Powerful := by
            intro q hqmem
            rw [Nat.mem_primeFactors] at hqmem
            rcases hqmem with ⟨hq, hqm', _⟩
            by_cases hqp : q = p
            · subst hqp
              exfalso
              apply h4
              rcases hqm' with ⟨r, hr⟩
              refine ⟨r, ?_⟩
              rw [← hmul, hr]
              ring
            · exact powerful_prime_dvd_div_pow hm0 hpow hp hq hqp h3 hqm'
          rcases ih m' hm'lt hm'0 hpow' with ⟨u, v, hu, hv, hm'eq⟩
          refine ⟨u, p * v, hu, Nat.mul_pos hp.pos hv, ?_⟩
          rw [← hmul, hm'eq]
          ring
      · set m' := m / p ^ 2
        have hmul : m' * p ^ 2 = m := Nat.div_mul_cancel hp2
        have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
        have hm'lt : m' < m := by
          rw [← hmul]
          exact lt_mul_of_one_lt_right hm'0 hp2_gt1
        have hpow' : m'.Powerful := by
          intro q hqmem
          rw [Nat.mem_primeFactors] at hqmem
          rcases hqmem with ⟨hq, hqm', _⟩
          by_cases hqp : q = p
          · subst hqp
            exfalso
            apply h3
            rcases hqm' with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            rw [← hmul, hr]
            ring
          · exact powerful_prime_dvd_div_pow hm0 hpow hp hq hqp hp2 hqm'
        rcases ih m' hm'lt hm'0 hpow' with ⟨u, v, hu, hv, hm'eq⟩
        refine ⟨p * u, v, Nat.mul_pos hp.pos hu, hv, ?_⟩
        rw [← hmul, hm'eq]
        ring

private lemma inv_mul_sqrt_le_two_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  set a := Real.sqrt (k : ℝ)
  set b := Real.sqrt ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hkpos
  have hb : 0 < b := Real.sqrt_pos.mpr hk1pos
  have ha2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
  have hb2 : b ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1pos.le
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (b - a) * (b + a) = 1 := by nlinarith
  have hbound : a * (b + a) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by nlinarith
  have hmain : a ≤ 2 * ((k + 1 : ℕ) : ℝ) * (b - a) := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    calc a = (a * (b + a)) * (b - a) := by linear_combination -a * hdiff
      _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * (b - a) := mul_le_mul_of_nonneg_right hbound hba
  rw [← sub_nonneg]
  have hrewrite :
      2 / a - 2 / b - 1 / (((k + 1 : ℕ) : ℝ) * b) =
        (2 * ((k + 1 : ℕ) : ℝ) * (b - a) - a) / (((k + 1 : ℕ) : ℝ) * b * a) := by
    field_simp
  rw [hrewrite]
  exact div_nonneg (by linarith) (by positivity)

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) :
    ∀ a b : ℕ, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    rw [Finset.sum_Ico_succ_top hle, ih]
    ring

private lemma u_le_sqrt_div {x : ℝ} (hx : 0 ≤ x) {u v : ℕ} (hv : 0 < v)
    (huv : ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ x) :
    (u : ℝ) ≤ Real.sqrt x / ((v : ℝ) * Real.sqrt (v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hden : 0 < (v : ℝ) * Real.sqrt (v : ℝ) := by positivity
  rw [le_div_iff₀ hden]
  have hsq : ((u : ℝ) * ((v : ℝ) * Real.sqrt (v : ℝ))) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
    rw [Real.sq_sqrt hx]
    have hvs : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
    have hcast : ((u ^ 2 * v ^ 3 : ℕ) : ℝ) = (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by push_cast; ring
    have hmul : ((u : ℝ) * ((v : ℝ) * Real.sqrt (v : ℝ))) ^ 2 = (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by
      calc ((u : ℝ) * ((v : ℝ) * Real.sqrt (v : ℝ))) ^ 2
          = (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (Real.sqrt (v : ℝ)) ^ 2 := by ring
        _ = (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (v : ℝ) := by rw [hvs]
        _ = (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by ring
    linarith
  have hnonneg1 : 0 ≤ (u : ℝ) * ((v : ℝ) * Real.sqrt (v : ℝ)) := by positivity
  have hnonneg2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  by_contra h
  have hlt : Real.sqrt x < (u : ℝ) * ((v : ℝ) * Real.sqrt (v : ℝ)) := lt_of_not_ge h
  nlinarith

private lemma exists_finset_cube_gt (x : ℝ) (hx : 0 ≤ x) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ F : Finset ℕ,
      (∀ u v : ℕ, 0 < u → a < v → v ≤ b → ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ x → u ^ 2 * v ^ 3 ∈ F) ∧
      (F.card : ℝ) ≤ 2 * Real.sqrt x / Real.sqrt (a : ℝ) := by
  let F : Finset ℕ :=
    (Finset.Ico a b).biUnion fun k =>
      (Finset.Icc 1 (Nat.floor (Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))))).image
        fun u => u ^ 2 * (k + 1) ^ 3
  refine ⟨F, ?_, ?_⟩
  · intro u v hu hav hvb huv
    rw [Finset.mem_biUnion]
    refine ⟨v - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Finset.mem_image]
    have hv1 : v - 1 + 1 = v := by omega
    refine ⟨u, Finset.mem_Icc.mpr ⟨hu, ?_⟩, by rw [hv1]⟩
    rw [hv1]
    exact Nat.le_floor (u_le_sqrt_div hx (by omega) huv)
  · have h1 : F.card ≤ ∑ k ∈ Finset.Ico a b,
        Nat.floor (Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
      calc F.card
          ≤ ∑ k ∈ Finset.Ico a b,
              ((Finset.Icc 1 (Nat.floor (Real.sqrt x /
                (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))))).image
                fun u => u ^ 2 * (k + 1) ^ 3).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.Ico a b,
              (Finset.Icc 1 (Nat.floor (Real.sqrt x /
                (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))))).card :=
            Finset.sum_le_sum fun k _ => Finset.card_image_le
        _ = ∑ k ∈ Finset.Ico a b,
              Nat.floor (Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h2 : (F.card : ℝ) ≤ ∑ k ∈ Finset.Ico a b,
        Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
      calc (F.card : ℝ)
          ≤ ((∑ k ∈ Finset.Ico a b,
              Nat.floor (Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ = ∑ k ∈ Finset.Ico a b,
              (Nat.floor (Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) : ℝ) := by
            push_cast; rfl
        _ ≤ ∑ k ∈ Finset.Ico a b,
              Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Nat.floor_le (by positivity)
    have h3 : ∑ k ∈ Finset.Ico a b,
        Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        Real.sqrt x * ∑ k ∈ Finset.Ico a b,
          (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hka : 1 ≤ k := le_trans ha (Finset.mem_Ico.mp hk).1
      calc Real.sqrt x / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
          = Real.sqrt x * (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ Real.sqrt x * (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_sub hka) (Real.sqrt_nonneg x)
    have h4 : ∑ k ∈ Finset.Ico a b,
        (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
        2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt (b : ℝ) :=
      sum_Ico_sub_succ (fun k => 2 / Real.sqrt (k : ℝ)) a b hab
    rw [h4] at h3
    have hbnonneg : 0 ≤ 2 / Real.sqrt (b : ℝ) := by positivity
    calc (F.card : ℝ)
        ≤ Real.sqrt x * (2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt (b : ℝ)) := by linarith
      _ ≤ Real.sqrt x * (2 / Real.sqrt (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg x)
      _ = 2 * Real.sqrt x / Real.sqrt (a : ℝ) := by ring

private lemma tail_ncard_le (x : ℝ) (hx : 0 ≤ x) (T : ℕ) (hT : 1 ≤ T) :
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ) ≤
      6 * x / Real.sqrt (T : ℝ) := by
  let B : ℕ := max T (Nat.floor x)
  have hTB : T ≤ B := le_max_left T _
  have h1B : 1 ≤ B := le_trans hT hTB
  rcases exists_finset_cube_gt x hx 1 B le_rfl h1B with ⟨F_gt1, hF_gt1_mem, hF_gt1_card⟩
  rcases exists_finset_cube_gt x hx T B hT hTB with ⟨F_big, hF_big_mem, hF_big_card⟩
  let F_sq : Finset ℕ := (Finset.Icc 1 (Nat.floor (Real.sqrt x))).image fun u => u ^ 2
  let F_all : Finset ℕ := F_sq ∪ F_gt1
  let F_sum : Finset ℕ := (F_big ×ˢ F_all).image fun p => p.1 + p.2
  have hv_le_B : ∀ u v : ℕ, 0 < u → 0 < v → ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ x → v ≤ B := by
    intro u v hu hv huv
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have hv2 : 1 ≤ v ^ 2 := by nlinarith
    have hv3 : v ≤ v ^ 3 := by
      calc v = v * 1 := (mul_one v).symm
        _ ≤ v * v ^ 2 := Nat.mul_le_mul_left v hv2
        _ = v ^ 3 := by ring
    have hvle : v ≤ u ^ 2 * v ^ 3 := by
      calc v = 1 * v := (one_mul v).symm
        _ ≤ u ^ 2 * v ^ 3 := Nat.mul_le_mul hu2 hv3
    have hvr : (v : ℝ) ≤ x := le_trans (by exact_mod_cast hvle) huv
    exact le_trans (Nat.le_floor hvr) (le_max_right T _)
  have hF_all_mem : ∀ u v : ℕ, 0 < u → 0 < v → ((u ^ 2 * v ^ 3 : ℕ) : ℝ) ≤ x →
      u ^ 2 * v ^ 3 ∈ F_all := by
    intro u v hu hv huv
    by_cases hv1 : v = 1
    · subst hv1
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨u, Finset.mem_Icc.mpr ⟨hu, ?_⟩, by ring⟩
      have hu_le : (u : ℝ) ≤ Real.sqrt x := by
        have h := u_le_sqrt_div hx one_pos huv
        simpa using h
      exact Nat.le_floor hu_le
    · apply Finset.mem_union_right
      exact hF_gt1_mem u v hu (by omega) (hv_le_B u v hu hv huv) huv
  have hsub : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3} ⊆ (F_sum : Set ℕ) := by
    rintro n ⟨_, hnx, u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, hbig, rfl⟩
    have ha_le : ((u₁ ^ 2 * v₁ ^ 3 : ℕ) : ℝ) ≤ x := by
      have : u₁ ^ 2 * v₁ ^ 3 ≤ u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 := Nat.le_add_right _ _
      exact le_trans (by exact_mod_cast this) hnx
    have hb_le : ((u₂ ^ 2 * v₂ ^ 3 : ℕ) : ℝ) ≤ x := by
      have : u₂ ^ 2 * v₂ ^ 3 ≤ u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 := Nat.le_add_left _ _
      exact le_trans (by exact_mod_cast this) hnx
    rw [Finset.mem_coe, Finset.mem_image]
    rcases hbig with hv₁big | hv₂big
    · refine ⟨(u₁ ^ 2 * v₁ ^ 3, u₂ ^ 2 * v₂ ^ 3), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hF_big_mem u₁ v₁ hu₁ hv₁big (hv_le_B u₁ v₁ hu₁ hv₁ ha_le) ha_le
      · exact hF_all_mem u₂ v₂ hu₂ hv₂ hb_le
    · refine ⟨(u₂ ^ 2 * v₂ ^ 3, u₁ ^ 2 * v₁ ^ 3), Finset.mem_product.mpr ⟨?_, ?_⟩, add_comm _ _⟩
      · exact hF_big_mem u₂ v₂ hu₂ hv₂big (hv_le_B u₂ v₂ hu₂ hv₂ hb_le) hb_le
      · exact hF_all_mem u₁ v₁ hu₁ hv₁ ha_le
  have hF_sq_card : (F_sq.card : ℝ) ≤ Real.sqrt x := by
    have hle : F_sq.card ≤ Nat.floor (Real.sqrt x) := by
      calc F_sq.card
          ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt x))).card := Finset.card_image_le
        _ = Nat.floor (Real.sqrt x) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le (Real.sqrt_nonneg x))
  have hF_all_card : (F_all.card : ℝ) ≤ 3 * Real.sqrt x := by
    have hu : F_all.card ≤ F_sq.card + F_gt1.card := Finset.card_union_le F_sq F_gt1
    have hgt1' : (F_gt1.card : ℝ) ≤ 2 * Real.sqrt x := by simpa using hF_gt1_card
    have hur : (F_all.card : ℝ) ≤ (F_sq.card : ℝ) + (F_gt1.card : ℝ) := by exact_mod_cast hu
    linarith
  have hncard : ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ) ≤
      (F_big.card : ℝ) * (F_all.card : ℝ) := by
    have hc1 : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
        ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
          (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard ≤ F_sum.card := by
      calc _ ≤ (F_sum : Set ℕ).ncard := Set.ncard_le_ncard hsub F_sum.finite_toSet
        _ = F_sum.card := Set.ncard_coe_finset F_sum
    have hc2 : F_sum.card ≤ F_big.card * F_all.card := by
      calc F_sum.card
          ≤ (F_big ×ˢ F_all).card := Finset.card_image_le
        _ = F_big.card * F_all.card := Finset.card_product F_big F_all
    exact_mod_cast le_trans hc1 hc2
  calc ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
        ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
          (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ)
      ≤ (F_big.card : ℝ) * (F_all.card : ℝ) := hncard
    _ ≤ (2 * Real.sqrt x / Real.sqrt (T : ℝ)) * (3 * Real.sqrt x) :=
        mul_le_mul hF_big_card hF_all_card (Nat.cast_nonneg _) (by positivity)
    _ = 6 * (Real.sqrt x * Real.sqrt x) / Real.sqrt (T : ℝ) := by ring
    _ = 6 * x / Real.sqrt (T : ℝ) := by rw [Real.mul_self_sqrt hx]

/-- Numbers up to `x` representable as `u₁² v₁³ + u₂² v₂³` with `1 ≤ v₁, v₂ ≤ ⌊(log x)²⌋`
and `IsSquare (v₁ * v₂)` (these reduce to scaled sums of two squares, hence `≪ x / √(log x)`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        v₁ ≤ Nat.floor (Real.log x ^ 2) ∧ v₂ ≤ Nat.floor (Real.log x ^ 2) ∧
        IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ) ≤
      x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ C

/-- Numbers up to `x` representable as `u₁² v₁³ + u₂² v₂³` with `1 ≤ v₁, v₂ ≤ ⌊(log x)²⌋`
and `¬ IsSquare (v₁ * v₂)` (the non-square discriminant core of Blomer--Granville 2006). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        v₁ ≤ Nat.floor (Real.log x ^ 2) ∧ v₂ ≤ Nat.floor (Real.log x ^ 2) ∧
        ¬ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}.ncard : ℝ) ≤
      x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ C

theorem main : H1 → H2 → OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1.H2 := by
  rintro ⟨C₁, hC₁, hsq⟩ ⟨C₂, hC₂, hnsq⟩
  refine ⟨max C₁ C₂ + 1, by positivity, ?_⟩
  have hβpos : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))
  have hloglog3 : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (3 : ℝ))
  have hlogβ : ∀ᶠ x : ℝ in atTop, (12 : ℝ) ≤ Real.log x ^ (2 ^ (-(1 : ℝ) / 3) : ℝ) :=
    ((tendsto_rpow_atTop hβpos).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (12 : ℝ))
  have hxpos : ∀ᶠ x : ℝ in atTop, (0 : ℝ) < x := eventually_gt_atTop (0 : ℝ)
  filter_upwards [hsq, hnsq, hlog2, hloglog3, hlogβ, hxpos] with
    x hsq hnsq hlog2 hloglog3 hlogβ hxpos
  set T : ℕ := Nat.floor (Real.log x ^ 2)
  set S_A : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ Erdos1081.IsSumOfTwoSquarefull n}
  set S_sq : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
    ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
      v₁ ≤ T ∧ v₂ ≤ T ∧ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}
  set S_nsq : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
    ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
      v₁ ≤ T ∧ v₂ ≤ T ∧ ¬ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}
  set S_tail : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
    ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
      (T < v₁ ∨ T < v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}
  have hsub : S_A ⊆ (S_sq ∪ S_nsq) ∪ S_tail := by
    rintro n ⟨hn0, hnx, a, b, ha0, hb0, hapow, hbpow, rfl⟩
    rcases powerful_exists_sq_mul_cube a ha0 hapow with ⟨u₁, v₁, hu₁, hv₁, rfl⟩
    rcases powerful_exists_sq_mul_cube b hb0 hbpow with ⟨u₂, v₂, hu₂, hv₂, rfl⟩
    by_cases hsmall : v₁ ≤ T ∧ v₂ ≤ T
    · apply Set.mem_union_left
      by_cases hsqv : IsSquare (v₁ * v₂)
      · exact Set.mem_union_left _ ⟨hn0, hnx, u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂,
          hsmall.1, hsmall.2, hsqv, rfl⟩
      · exact Set.mem_union_right _ ⟨hn0, hnx, u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂,
          hsmall.1, hsmall.2, hsqv, rfl⟩
    · apply Set.mem_union_right
      have hbig : T < v₁ ∨ T < v₂ := by omega
      exact ⟨hn0, hnx, u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, hbig, rfl⟩
  have hfin_Iic : (Set.Iic (Nat.floor x)).Finite := Set.finite_Iic (Nat.floor x)
  have hfin_sq : S_sq.Finite := hfin_Iic.subset fun n hn => Nat.le_floor hn.2.1
  have hfin_nsq : S_nsq.Finite := hfin_Iic.subset fun n hn => Nat.le_floor hn.2.1
  have hfin_tail : S_tail.Finite := hfin_Iic.subset fun n hn => Nat.le_floor hn.2.1
  have hcard : S_A.ncard ≤ S_sq.ncard + S_nsq.ncard + S_tail.ncard := by
    calc S_A.ncard
        ≤ ((S_sq ∪ S_nsq) ∪ S_tail).ncard :=
          Set.ncard_le_ncard hsub ((hfin_sq.union hfin_nsq).union hfin_tail)
      _ ≤ (S_sq ∪ S_nsq).ncard + S_tail.ncard := Set.ncard_union_le _ _
      _ ≤ S_sq.ncard + S_nsq.ncard + S_tail.ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hT1 : 1 ≤ T := by
    apply Nat.le_floor
    norm_cast
    nlinarith
  have hsqrtT : Real.log x / 2 ≤ Real.sqrt (T : ℝ) := by
    have hTlb : (Real.log x / 2) ^ 2 ≤ (T : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (Real.log x ^ 2)
      nlinarith
    calc Real.log x / 2
        = Real.sqrt ((Real.log x / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hTlb
  have hlogpos : 0 < Real.log x := by linarith
  have hLαpos : 0 < Real.log x ^ Erdos1081.alpha := Real.rpow_pos_of_pos hlogpos _
  have htail_bound : (S_tail.ncard : ℝ) ≤ x / Real.log x ^ Erdos1081.alpha := by
    have ht1 : (S_tail.ncard : ℝ) ≤ 6 * x / Real.sqrt (T : ℝ) :=
      tail_ncard_le x hxpos.le T hT1
    have ht2 : 6 * x / Real.sqrt (T : ℝ) ≤ 12 * x / Real.log x := by
      have hdiv : 6 * x / Real.sqrt (T : ℝ) ≤ 6 * x / (Real.log x / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hsqrtT
      have heq : 6 * x / (Real.log x / 2) = 12 * x / Real.log x := by
        field_simp
        ring
      linarith
    have ht3 : 12 * x / Real.log x ≤ x / Real.log x ^ Erdos1081.alpha := by
      have hprod : 12 * Real.log x ^ Erdos1081.alpha ≤ Real.log x := by
        calc 12 * Real.log x ^ Erdos1081.alpha
            ≤ Real.log x ^ (2 ^ (-(1 : ℝ) / 3) : ℝ) * Real.log x ^ Erdos1081.alpha :=
              mul_le_mul_of_nonneg_right hlogβ hLαpos.le
          _ = Real.log x ^ ((2 ^ (-(1 : ℝ) / 3) : ℝ) + Erdos1081.alpha) :=
              (Real.rpow_add hlogpos _ _).symm
          _ = Real.log x ^ (1 : ℝ) := by
              congr 1
              unfold Erdos1081.alpha
              ring
          _ = Real.log x := Real.rpow_one _
      rw [div_le_div_iff₀ hlogpos hLαpos]
      nlinarith
    exact le_trans ht1 (le_trans ht2 ht3)
  set M : ℝ := max C₁ C₂
  have hMpos : 0 < M := lt_max_of_lt_left hC₁
  have hll1 : 1 ≤ Real.log (Real.log x) := by linarith
  have hllpos : 0 < Real.log (Real.log x) := by linarith
  have hbase : 0 ≤ x / Real.log x ^ Erdos1081.alpha := (div_pos hxpos hLαpos).le
  have h1 : (S_sq.ncard : ℝ) ≤ x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M :=
    le_trans hsq (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hll1 (le_max_left C₁ C₂)) hbase)
  have h2 : (S_nsq.ncard : ℝ) ≤ x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M :=
    le_trans hnsq (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hll1 (le_max_right C₁ C₂)) hbase)
  have h3 : (S_tail.ncard : ℝ) ≤ x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M := by
    have hpow1 : (1 : ℝ) ≤ Real.log (Real.log x) ^ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le hll1 hMpos.le
    calc (S_tail.ncard : ℝ)
        ≤ x / Real.log x ^ Erdos1081.alpha := htail_bound
      _ = x / Real.log x ^ Erdos1081.alpha * 1 := (mul_one _).symm
      _ ≤ x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M :=
          mul_le_mul_of_nonneg_left hpow1 hbase
  have hsum : (Erdos1081.A x : ℝ) ≤
      3 * (x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M) := by
    have hcardr : (Erdos1081.A x : ℝ) ≤
        (S_sq.ncard : ℝ) + (S_nsq.ncard : ℝ) + (S_tail.ncard : ℝ) := by
      change (S_A.ncard : ℝ) ≤ _
      exact_mod_cast hcard
    linarith
  have hterm_nonneg : 0 ≤ x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M :=
    mul_nonneg hbase (Real.rpow_nonneg hllpos.le M)
  calc (Erdos1081.A x : ℝ)
      ≤ 3 * (x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M) := hsum
    _ ≤ Real.log (Real.log x) * (x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ M) :=
        mul_le_mul_of_nonneg_right hloglog3 hterm_nonneg
    _ = x / Real.log x ^ Erdos1081.alpha *
          (Real.log (Real.log x) ^ M * Real.log (Real.log x) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
    _ = x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ (M + 1) := by
        rw [Real.rpow_add hllpos]

end OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1
