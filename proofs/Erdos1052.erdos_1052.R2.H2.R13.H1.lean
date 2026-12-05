import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R13.H1
namespace E1052R13H1

lemma stepA (a k : ℕ) (ha : 5 ≤ a) (hk : 2 ≤ k) :
    (1 + 1 / ((a ^ k : ℕ) : ℚ)) * (4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 2 + 1)))
      ≤ 4 * (2 * a + 1) / (7 * (a + 1)) := by
  have ha' : (5 : ℚ) ≤ a := by exact_mod_cast ha
  push_cast
  have h2 : (a : ℚ) ^ 2 ≤ (a : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hp : (0 : ℚ) < (a : ℚ) ^ 2 := by positivity
  have h3 : 1 / (a : ℚ) ^ k ≤ 1 / (a : ℚ) ^ 2 := one_div_le_one_div_of_le hp h2
  have h4 : (0 : ℚ) ≤ 4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 2 + 1)) := by
    apply div_nonneg <;> nlinarith
  calc (1 + 1 / (a : ℚ) ^ k) * (4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 2 + 1)))
      ≤ (1 + 1 / (a : ℚ) ^ 2) * (4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 2 + 1))) := by gcongr
    _ ≤ 4 * (2 * a + 1) / (7 * (a + 1)) := by
      have ha0 : (a : ℚ) ≠ 0 := by positivity
      have ha1 : (a : ℚ) - 1 ≠ 0 := by intro h; linarith
      rw [show (a : ℚ) - 2 + 1 = a - 1 by ring, show (1 + 1 / (a : ℚ) ^ 2) * (4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 1)))
          = 4 * ((a : ℚ) ^ 2 + 1) * (2 * a - 3) / (7 * a ^ 2 * (a - 1)) by
            field_simp; ring,
        div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith [sq_nonneg (a : ℚ)]

lemma boundA (R : Finset ℕ) (e : ℕ → ℕ) (h : ∀ q ∈ R, q % 2 = 1 ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∀ m : ℕ, 3 ≤ m → (∀ q ∈ R, q ≤ m) →
      (∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))) ≤ 4 * (2 * m + 1) / (7 * (m + 1)) := by
  induction R using Finset.induction_on_max with
  | empty =>
    intro m hm _
    have : (3 : ℚ) ≤ m := by exact_mod_cast hm
    rw [Finset.prod_empty, le_div_iff₀ (by positivity)]
    linarith
  | insert a s hlt ih =>
    intro m hm hle
    have ha := h a (Finset.mem_insert_self a s)
    have ham : a ≤ m := hle a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q % 2 = 1 ∧ 5 ≤ q ∧ 2 ≤ e q := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have ih' := ih hs (a - 2) (by omega) (fun q hq => by
      have := hlt q hq; have := (hs q hq).1; have := ha.1; omega)
    have hcast : ((a - 2 : ℕ) : ℚ) = (a : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at ih'
    rw [Finset.prod_insert (fun hm => lt_irrefl a (hlt a hm))]
    have hpos : (0 : ℚ) ≤ 1 + 1 / ((a ^ e a : ℕ) : ℚ) := by positivity
    calc (1 + 1 / ((a ^ e a : ℕ) : ℚ)) * ∏ q ∈ s, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
        ≤ (1 + 1 / ((a ^ e a : ℕ) : ℚ)) * (4 * (2 * ((a : ℚ) - 2) + 1) / (7 * ((a : ℚ) - 2 + 1))) :=
          mul_le_mul_of_nonneg_left ih' hpos
      _ ≤ 4 * (2 * a + 1) / (7 * (a + 1)) := stepA a (e a) ha.2.1 ha.2.2
      _ ≤ 4 * (2 * m + 1) / (7 * (m + 1)) := by
        have ham' : (a : ℚ) ≤ m := by exact_mod_cast ham
        have : (5 : ℚ) ≤ a := by exact_mod_cast ha.2.1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

lemma partA : ∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  intro R e h
  classical
  have h' : ∀ q ∈ R, q % 2 = 1 ∧ 5 ≤ q ∧ 2 ≤ e q := fun q hq => by
    obtain ⟨hp, h5, h2⟩ := h q hq
    exact ⟨Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)), h5, h2⟩
  let m := max 3 (R.sup id)
  have := boundA R e h' m (le_max_left _ _)
    (fun q hq => le_trans (Finset.le_sup (f := id) hq) (le_max_right _ _))
  refine this.trans ?_
  have : (0 : ℚ) ≤ m := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma vlow {p j : ℕ} (h : 2 ^ j ∣ 1 + p) : j ≤ (1 + p).factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h

lemma partB1 (p : ℕ) (hp : p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) :
    1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) := by
  obtain ⟨hpp, h7, h6⟩ := hp
  have hv1 : 1 ≤ (1 + p).factorization 2 := vlow (j := 1) (by omega)
  by_cases h7' : p = 7
  · subst h7'
    have hv3 : 3 ≤ (1 + 7).factorization 2 := vlow (j := 3) (by norm_num)
    calc 1 + 1 / ((7 : ℕ) : ℚ) ≤ (14 / 13 : ℚ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv3
  · have h13 : (13 : ℚ) ≤ p := by exact_mod_cast (show 13 ≤ p by omega)
    calc 1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ 1 := by
          rw [pow_one, show (14 / 13 : ℚ) = 1 + 1 / 13 by norm_num]
          gcongr
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv1

def kf (p : ℕ) : ℚ :=
  if p = 7 then (8 / 7) / (51 / 50) ^ 3 else if p = 13 then (14 / 13) / (51 / 50)
  else if p = 19 then (20 / 19) / (51 / 50) ^ 2 else if p = 37 then (38 / 37) / (51 / 50) else 1

lemma kf_ge (p : ℕ) : 1 ≤ kf p := by
  unfold kf; split_ifs <;> norm_num

lemma partB2 (p : ℕ) (hp : p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) :
    1 + 1 / (p : ℚ) ≤ (51 / 50 : ℚ) ^ ((1 + p).factorization 2) * kf p := by
  obtain ⟨hpp, h7, h6⟩ := hp
  have hv1 : 1 ≤ (1 + p).factorization 2 := vlow (j := 1) (by omega)
  have key : ∀ j : ℕ, j ≤ (1 + p).factorization 2 → 1 + 1 / (p : ℚ) ≤ (51 / 50 : ℚ) ^ j * kf p →
      1 + 1 / (p : ℚ) ≤ (51 / 50 : ℚ) ^ ((1 + p).factorization 2) * kf p := by
    intro j hj h
    refine h.trans ?_
    gcongr
    · exact le_trans (by norm_num) (kf_ge p)
    · norm_num
  by_cases hsmall : p < 50
  · interval_cases p <;> try omega
    all_goals try (norm_num at hpp; done)
    · exact key 3 (vlow (by norm_num)) (by norm_num [kf])
    · exact key 1 hv1 (by norm_num [kf])
    · exact key 2 (vlow (by norm_num)) (by norm_num [kf])
    · exact key 2 (vlow (by norm_num)) (by norm_num [kf])
    · exact key 1 hv1 (by norm_num [kf])
    · exact key 2 (vlow (by norm_num)) (by norm_num [kf])
  · have h50 : (50 : ℚ) ≤ p := by exact_mod_cast (show 50 ≤ p by omega)
    refine key 1 hv1 ?_
    have : (1 : ℚ) ≤ kf p := kf_ge p
    calc 1 + 1 / (p : ℚ) ≤ 51 / 50 := by
          rw [show (51 / 50 : ℚ) = 1 + 1 / 50 by norm_num]; gcongr
      _ ≤ (51 / 50 : ℚ) ^ 1 * kf p := by nlinarith

lemma kprod (S : Finset ℕ) : ∏ p ∈ S, kf p ≤ ∏ p ∈ ({7, 13, 19, 37} : Finset ℕ), kf p := by
  classical
  set T : Finset ℕ := {7, 13, 19, 37}
  have h1 : ∏ p ∈ S, kf p = ∏ p ∈ S ∩ T, kf p := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro x hxS hx
    have : x ∉ T := fun hT => hx (Finset.mem_inter.mpr ⟨hxS, hT⟩)
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    unfold kf; simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
  have h2 : ∏ p ∈ T, kf p = (∏ p ∈ S ∩ T, kf p) * ∏ p ∈ T \ (S ∩ T), kf p := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)), mul_comm]
  rw [h1, h2]
  have : 1 ≤ ∏ p ∈ T \ (S ∩ T), kf p := by
    simpa using Finset.prod_le_prod (s := T \ (S ∩ T)) (f := fun _ => (1 : ℚ)) (fun _ _ => zero_le_one) (fun p _ => kf_ge p)
  have : 0 ≤ ∏ p ∈ S ∩ T, kf p := Finset.prod_nonneg fun p _ => le_trans zero_le_one (kf_ge p)
  nlinarith

end E1052R13H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H1 := by
  refine ⟨E1052R13H1.partA, fun S hS => ⟨?_, fun hb => ?_⟩⟩
  · calc ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
          Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => E1052R13H1.partB1 p (hS p hp))
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  · calc ∏ p ∈ S, (1 + 1 / (p : ℚ))
        ≤ ∏ p ∈ S, ((51 / 50 : ℚ) ^ ((1 + p).factorization 2) * E1052R13H1.kf p) :=
          Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => E1052R13H1.partB2 p (hS p hp))
      _ = (51 / 50 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) * ∏ p ∈ S, E1052R13H1.kf p := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ (51 / 50 : ℚ) ^ 15 * ∏ p ∈ ({7, 13, 19, 37} : Finset ℕ), E1052R13H1.kf p := by
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) (E1052R13H1.kprod S)
            (Finset.prod_nonneg fun p _ => le_trans zero_le_one (E1052R13H1.kf_ge p)) (by positivity)
      _ < 7056 / 4225 := by
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_singleton]
          norm_num [E1052R13H1.kf]
