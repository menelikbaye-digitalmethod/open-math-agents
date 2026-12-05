import OMAReductions.R_Emirp_infinitude_question_R1

-- Reduction Emirp.infinitude_question.R1.H1.R1
-- of step Emirp.infinitude_question.R1.H1
-- Credit: @galkatz373

/-!
# Exact decimal-reversal involution and endpoint-digit decomposition for Emirp.infinitude_question.R1.H1

On the `(k + 1)`-digit block `Finset.Ico (10 ^ k) (10 ^ (k + 1))` (`k ≥ 2`):
1. **Exact decimal-reversal involution:** for any `p ∈ [10 ^ k, 10 ^ (k + 1))` with `p % 10 ≠ 0`,
   the digit list `Nat.digits 10 p` has length `k + 1` with nonzero first and last digits, so
   `m := Emirp.reverse10 p` satisfies `m ∈ [10 ^ k, 10 ^ (k + 1))`, `Emirp.reverse10 m = p`,
   `m % 10 = p / 10 ^ k`, `m / 10 ^ k = p % 10`, and `m % 3 = p % 3`.
2. **Automatic coprimality to 30 and strict-reversal forcing:** for any `(k + 1)`-digit prime `p`
   (`k ≥ 2`), `p % 10 ∈ {1, 3, 7, 9}` and `3 ∤ p` hold automatically; hence whenever
   `p / 10 ^ k ∈ {1, 3, 7, 9}`, the reversal `m = Emirp.reverse10 p` is automatically coprime to
   `30`, and whenever `p / 10 ^ k < p % 10` we obtain `p < Emirp.reverse10 p` automatically from
   comparing leading digits.
3. **Disjoint endpoint-digit decomposition (no loss of sieve constant):**
   - `H1` (**Strict endpoint inequality**, `p / 10 ^ k < p % 10`, asymptotic ~`0.180 * X / (k + 1) ^ 2`):
     for all sufficiently large `k`, count `≥ X / (6 * (k + 1) ^ 2)`.
   - `H2` (**Equal endpoints**, `p / 10 ^ k = p % 10` with `p < reverse10 p`, asymptotic
     ~`0.060 * X / (k + 1) ^ 2`): for all sufficiently large `k`, count `≥ X / (25 * (k + 1) ^ 2)`.
   Since `1 / 6 + 1 / 25 = 31 / 150 > 1 / 5`, combining the two disjoint subsets via the injective
   map `p ↦ Emirp.reverse10 p` strictly exceeds `X / (5 * (k + 1) ^ 2)` for all `k ≥ 4`.
-/

namespace OMA.R_Emirp_infinitude_question_R1_H1_R1

open Finset

private theorem digits_len_of_mem_Ico {k p : ℕ} (hlo : 10 ^ k ≤ p) (hhi : p < 10 ^ (k + 1)) :
    (Nat.digits 10 p).length = k + 1 := by
  have hp0 : p ≠ 0 := by
    have : 0 < 10 ^ k := pow_pos (by decide) k
    omega
  have h1 := Nat.length_digits (b := 10) (n := p) (by decide) hp0
  have hlog : Nat.log 10 p = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hp0).mpr hhi)
    · exact (Nat.le_log_iff_pow_le (by decide) hp0).mpr hlo
  omega

private theorem ofDigits_ge_mul_pow {l : List ℕ} (hl : l ≠ []) :
    l.getLast hl * 10 ^ (l.length - 1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp [Nat.ofDigits]
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hrec := ih hne
      simp only [List.getLast_cons hne, List.length_cons, Nat.add_sub_cancel, Nat.ofDigits]
      have hlen : (b :: t').length - 1 + 1 = (b :: t').length := by simp
      calc (b :: t').getLast hne * 10 ^ (b :: t').length
          = (b :: t').getLast hne * 10 ^ ((b :: t').length - 1 + 1) := by rw [hlen]
        _ = 10 * ((b :: t').getLast hne * 10 ^ ((b :: t').length - 1)) := by rw [pow_succ]; ring
        _ ≤ 10 * Nat.ofDigits 10 (b :: t') := Nat.mul_le_mul_left 10 hrec
        _ ≤ a + 10 * Nat.ofDigits 10 (b :: t') := Nat.le_add_left _ _

private theorem ofDigits_lt_pow_length {l : List ℕ} (hdig : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  exact Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hdig

private theorem reverse10_props {k p : ℕ} (hlo : 10 ^ k ≤ p) (hhi : p < 10 ^ (k + 1))
    (hlast : p % 10 ≠ 0) :
    10 ^ k ≤ Emirp.reverse10 p ∧ Emirp.reverse10 p < 10 ^ (k + 1) ∧
    Emirp.reverse10 (Emirp.reverse10 p) = p ∧
    (p % 10) * 10 ^ k ≤ Emirp.reverse10 p := by
  have hp0 : p ≠ 0 := by have : 0 < 10 ^ k := pow_pos (by decide) k; omega
  have hlen : (Nat.digits 10 p).length = k + 1 := digits_len_of_mem_Ico hlo hhi
  have hne : Nat.digits 10 p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hrev_ne : (Nat.digits 10 p).reverse ≠ [] := by simpa using hne
  have hhead : (Nat.digits 10 p).head hne = p % 10 := by
    have hdef := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hp0)
    simp [hdef]
  have hlast_rev : (Nat.digits 10 p).reverse.getLast hrev_ne = p % 10 := by
    rw [List.getLast_reverse]
    exact hhead
  have hrev_len : (Nat.digits 10 p).reverse.length = k + 1 := by
    rw [List.length_reverse, hlen]
  have hrev_lt : ∀ d ∈ (Nat.digits 10 p).reverse, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
  have hge_lead : (p % 10) * 10 ^ k ≤ Emirp.reverse10 p := by
    unfold Emirp.reverse10
    have := ofDigits_ge_mul_pow hrev_ne
    rw [hlast_rev, hrev_len, Nat.add_sub_cancel] at this
    exact this
  have hm_lo : 10 ^ k ≤ Emirp.reverse10 p := by
    have h1 : 1 ≤ p % 10 := by omega
    calc 10 ^ k = 1 * 10 ^ k := (one_mul _).symm
      _ ≤ (p % 10) * 10 ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ Emirp.reverse10 p := hge_lead
  have hm_hi : Emirp.reverse10 p < 10 ^ (k + 1) := by
    unfold Emirp.reverse10
    have := ofDigits_lt_pow_length hrev_lt
    rwa [hrev_len] at this
  have hdigits_rev : Nat.digits 10 (Emirp.reverse10 p) = (Nat.digits 10 p).reverse := by
    unfold Emirp.reverse10
    apply Nat.digits_ofDigits 10 (by decide) _ hrev_lt
    intro h
    rw [hlast_rev]
    exact hlast
  have hinv : Emirp.reverse10 (Emirp.reverse10 p) = p := by
    change Nat.ofDigits 10 (Nat.digits 10 (Emirp.reverse10 p)).reverse = p
    rw [hdigits_rev, List.reverse_reverse]
    exact Nat.ofDigits_digits 10 p
  exact ⟨hm_lo, hm_hi, hinv, hge_lead⟩

private theorem prime_mod_ten_and_three {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hlo : 10 ^ k ≤ p) : (p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) ∧ p % 3 ≠ 0 := by
  have hp100 : 100 ≤ p := le_trans (by decide : 100 ≤ 10 ^ 2)
    (le_trans (Nat.pow_le_pow_right (by decide) hk) hlo)
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega
  have h5 : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3 h5
  exact ⟨by omega, h3⟩

private theorem lt_reverse10_of_lead_lt_last {k p : ℕ}
    (hlo : 10 ^ k ≤ p) (hhi : p < 10 ^ (k + 1)) (hcmp : p / 10 ^ k < p % 10) :
    p < Emirp.reverse10 p := by
  have hlast : p % 10 ≠ 0 := fun h0 => Nat.not_lt_zero _ (h0 ▸ hcmp)
  have ⟨_, _, _, hge⟩ := reverse10_props hlo hhi hlast
  have hpos : 0 < 10 ^ k := pow_pos (by decide) k
  have hp_lt : p < (p / 10 ^ k + 1) * 10 ^ k := by
    have := Nat.div_add_mod p (10 ^ k)
    have := Nat.mod_lt p hpos
    nlinarith
  have hle : (p / 10 ^ k + 1) * 10 ^ k ≤ (p % 10) * 10 ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem pow_ten_ge_of_ge_four {k : ℕ} (hk : 4 ≤ k) :
    300 * (k + 1) ^ 2 ≤ 10 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsq : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
    calc 300 * (m + 1 + 1) ^ 2
        ≤ 300 * (2 * (m + 1) ^ 2) := Nat.mul_le_mul_left 300 hsq
      _ = 2 * (300 * (m + 1) ^ 2) := by ring
      _ ≤ 10 * 10 ^ (m + 1) := by omega
      _ = 10 ^ (m + 1 + 1) := by rw [pow_succ (10 : ℕ) (m + 1), mul_comm]

/-- Strict endpoint-digit sieve bound (`p / 10 ^ k < p % 10`, where `p < reverse10 p` and
`(reverse10 p).Coprime 30` hold automatically): asymptotic density is ~`0.180 * X / (k + 1) ^ 2`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10 ^ (k + 1)
    X / (6 * (k + 1) ^ 2) ≤
      ((Finset.Ico (10 ^ k) X).filter fun p =>
        p.Prime ∧ (p / 10 ^ k = 1 ∨ p / 10 ^ k = 3 ∨ p / 10 ^ k = 7 ∨ p / 10 ^ k = 9) ∧
        p / 10 ^ k < p % 10 ∧ X < (Emirp.reverse10 p).minFac ^ 3).card

/-- Matched endpoint-digit sieve bound (`p / 10 ^ k = p % 10` with `p < reverse10 p`, where
`(reverse10 p).Coprime 30` holds automatically): asymptotic density is ~`0.060 * X / (k + 1) ^ 2`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10 ^ (k + 1)
    X / (25 * (k + 1) ^ 2) ≤
      ((Finset.Ico (10 ^ k) X).filter fun p =>
        p.Prime ∧ p / 10 ^ k = p % 10 ∧ p < Emirp.reverse10 p ∧
        X < (Emirp.reverse10 p).minFac ^ 3).card

theorem main : H1 → H2 → OMA.R_Emirp_infinitude_question_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ K
  let k := max K (max K1 (max K2 4))
  have hkK : K ≤ k := le_max_left _ _
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hk4 : 4 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨k, hkK, ?_⟩
  let X := 10 ^ (k + 1)
  let A := (Finset.Ico (10 ^ k) X).filter fun p =>
    p.Prime ∧ (p / 10 ^ k = 1 ∨ p / 10 ^ k = 3 ∨ p / 10 ^ k = 7 ∨ p / 10 ^ k = 9) ∧
    p / 10 ^ k < p % 10 ∧ X < (Emirp.reverse10 p).minFac ^ 3
  let B := (Finset.Ico (10 ^ k) X).filter fun p =>
    p.Prime ∧ p / 10 ^ k = p % 10 ∧ p < Emirp.reverse10 p ∧
    X < (Emirp.reverse10 p).minFac ^ 3
  let S := (Finset.Ico (10 ^ k) X).filter fun m =>
    (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m ∧ X < m.minFac ^ 3
  have hA : X / (6 * (k + 1) ^ 2) ≤ A.card := h1 k hk1
  have hB : X / (25 * (k + 1) ^ 2) ≤ B.card := h2 k hk2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hlt := (Finset.mem_filter.mp hpA).2.2.2.1
    have heq := (Finset.mem_filter.mp hpB).2.2.1
    omega
  have hinj : Set.InjOn Emirp.reverse10 (A ∪ B : Finset ℕ) := by
    intro p hp q hq heq
    have hinv_of : ∀ x ∈ (A ∪ B : Finset ℕ), Emirp.reverse10 (Emirp.reverse10 x) = x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · have hxf := Finset.mem_filter.mp h
        have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hxf.1
        have ⟨hmod, _⟩ := prime_mod_ten_and_three (by omega) hxf.2.1 hlo
        exact (reverse10_props hlo hhi (by omega)).2.2.1
      · have hxf := Finset.mem_filter.mp h
        have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hxf.1
        have ⟨hmod, _⟩ := prime_mod_ten_and_three (by omega) hxf.2.1 hlo
        exact (reverse10_props hlo hhi (by omega)).2.2.1
    calc p = Emirp.reverse10 (Emirp.reverse10 p) := (hinv_of p hp).symm
      _ = Emirp.reverse10 (Emirp.reverse10 q) := by rw [heq]
      _ = q := hinv_of q hq
  have hsub : (A ∪ B).image Emirp.reverse10 ⊆ S := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    rcases Finset.mem_union.mp hp with hpA | hpB
    · have hpf := Finset.mem_filter.mp hpA
      have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hpf.1
      have ⟨hmod, _⟩ := prime_mod_ten_and_three (by omega) hpf.2.1 hlo
      have ⟨hmlo, hmhi, hinv, _⟩ := reverse10_props hlo hhi (by omega)
      have hplt := lt_reverse10_of_lead_lt_last hlo hhi hpf.2.2.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmlo, hmhi⟩,
        by rw [hinv]; exact hpf.2.1, by rw [hinv]; exact hplt, hpf.2.2.2.2⟩
    · have hpf := Finset.mem_filter.mp hpB
      have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hpf.1
      have ⟨hmod, _⟩ := prime_mod_ten_and_three (by omega) hpf.2.1 hlo
      have ⟨hmlo, hmhi, hinv, _⟩ := reverse10_props hlo hhi (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmlo, hmhi⟩,
        by rw [hinv]; exact hpf.2.1, by rw [hinv]; exact hpf.2.2.2.1, hpf.2.2.2.2⟩
  have hcard_le : A.card + B.card ≤ S.card := by
    calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = ((A ∪ B).image Emirp.reverse10).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hXge : 300 * (k + 1) ^ 2 ≤ X := pow_ten_ge_of_ge_four hk4
  have hstrict : X / (5 * (k + 1) ^ 2) < X / (6 * (k + 1) ^ 2) + X / (25 * (k + 1) ^ 2) := by
    set d := (k + 1) ^ 2
    have hd_pos : 0 < d := by positivity
    set q := X / d
    have hq300 : 300 ≤ q := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [d] using hXge)
    have hdiv5 : X / (5 * d) = q / 5 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have hdiv6 : X / (6 * d) = q / 6 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have hdiv25 : X / (25 * d) = q / 25 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    rw [hdiv5, hdiv6, hdiv25]
    omega
  exact lt_of_lt_of_le hstrict (le_trans (Nat.add_le_add hA hB) hcard_le)

end OMA.R_Emirp_infinitude_question_R1_H1_R1
