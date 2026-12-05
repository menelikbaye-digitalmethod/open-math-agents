import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41

/-! A product bound for unitary perfect numbers coprime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1
  (card_odd_primeFactors_le prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src fact_pos fact2_eq pmod_two_odd)

namespace FreiBound

def gain (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

lemma one_le_gain (q : ℕ) : 1 ≤ gain q := by
  unfold gain
  have : 0 ≤ (q : ℚ)⁻¹ := by positivity
  linarith

lemma gain_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : gain q ≤ gain p := by
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast hp : (0 : ℚ) < p)
    (by exact_mod_cast hpq : (p : ℚ) ≤ q)) _

/-- Product of the next k factors, starting at the candidate odd power 6j + 7. -/
def grid : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, j => gain (6 * j + 7) * grid k (j + 1)

lemma one_le_grid (k j : ℕ) : 1 ≤ grid k j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_gain _) (ih _)

lemma prod_le_grid (k j : ℕ) (S : Finset ℕ) (hc : S.card ≤ k)
    (hs : ∀ q ∈ S, 6 * j + 7 ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ S, gain q ≤ grid k j := by
  induction k generalizing j S with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, grid]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using one_le_grid (k + 1) j
    let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    obtain ⟨hl, hr⟩ := hs m hm
    rw [← Finset.mul_prod_erase S gain hm]
    apply mul_le_mul (gain_anti (by omega) hl) (ih (j + 1) (S.erase m) ?_ ?_)
    · exact le_trans zero_le_one (Finset.one_le_prod fun q _ => one_le_gain q)
    · exact le_trans zero_le_one (one_le_gain _)
    · rw [Finset.card_erase_of_mem hm]
      omega
    · intro q hq
      obtain ⟨hne', hq'⟩ := Finset.mem_erase.mp hq
      have hmle : m ≤ q := S.min'_le q hq'
      have hqr := (hs q hq').2
      exact ⟨by omega, hqr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma small_grid : ∀ d : Fin 25, d.val ≠ 0 →
    gain (2 ^ (2 * d.val)) * grid (2 * d.val + 1) 0 < 2 := by
  decide +kernel

lemma residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have := dvd_two_mul_of_src hn hp h
    omega
  omega

lemma prod_gain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, gain (p ^ n.factorization p) = 2 := by
  have hratio (q : ℕ) (hq : q ≠ 0) : gain q = ((1 + q : ℕ) : ℚ) / (q : ℚ) := by
    unfold gain
    push_cast
    field_simp
    ring
  have heq := Finset.prod_congr (s₁ := n.primeFactors) rfl (fun p hp =>
    hratio (p ^ n.factorization p) (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))
  rw [heq, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne']
  push_cast
  have hpos : 0 < (n : ℚ) := by exact_mod_cast hn.2
  field_simp

lemma odd_prod_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors.erase 2, gain (p ^ n.factorization p) ≤
      grid (padicValNat 2 n + 1) 0 := by
  let S := n.primeFactors.erase 2
  let f (p : ℕ) := p ^ n.factorization p
  have hcard : (S.image f).card ≤ padicValNat 2 n + 1 := by
    apply Finset.card_image_le.trans
    simpa only [S, Finset.filter_ne'] using card_odd_primeFactors_le hn
  have hinj : Set.InjOn f S := by
    intro p hp q hq heq
    have hp' := Finset.mem_of_mem_erase hp
    have hq' := Finset.mem_of_mem_erase hq
    have hsingle (r : ℕ) (hr : r ∈ n.primeFactors) : (f r).primeFactors = {r} :=
      Nat.primeFactors_prime_pow (by have := fact_pos hr; omega) (Nat.prime_of_mem_primeFactors hr)
    exact Finset.singleton_inj.mp ((hsingle p hp').symm.trans
      ((congrArg Nat.primeFactors heq).trans (hsingle q hq')))
  change ∏ p ∈ S, gain (f p) ≤ _
  rw [← Finset.prod_image hinj]
  apply prod_le_grid _ _ _ hcard
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hp'
  have hodd : f p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)
  have hr : f p % 3 = 1 := residue hn h3 hp'
  have hgt : 1 < f p := one_lt_pow' hprime.one_lt (by have := fact_pos hp'; omega)
  constructor <;> omega

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41.H1 := by
  intro n hn h3
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hfac := fact2_eq n
  have hpos := fact_pos htwo
  have he : Even (padicValNat 2 n) := by
    rw [Nat.even_iff]
    by_contra h
    have hodd : n.factorization 2 % 2 = 1 := by omega
    have hbad := pmod_two_odd (by decide : 2 % 3 = 2) hodd
    have hgood := residue hn h3 htwo
    omega
  refine ⟨he, ?_, fun p hp _ => residue hn h3 hp⟩
  by_contra hsmall
  obtain ⟨d, hd⟩ := he
  have hcheck := small_grid ⟨d, by omega⟩ (by dsimp; omega)
  change gain (2 ^ (2 * d)) * grid (2 * d + 1) 0 < 2 at hcheck
  rw [show 2 * d = padicValNat 2 n by omega] at hcheck
  have hprod := prod_gain hn
  rw [← Finset.mul_prod_erase _ _ htwo, hfac] at hprod
  have hle := mul_le_mul_of_nonneg_left (odd_prod_le hn h3)
    (le_trans zero_le_one (one_le_gain (2 ^ padicValNat 2 n)))
  linarith
