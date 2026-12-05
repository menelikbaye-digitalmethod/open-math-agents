import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3

/-!
# Exact prime-factorization split for two-step shifts of smaller fork children

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2` (bounding the number of smaller
fork children `r ∈ S` whose shift `1 + r` is supported entirely in `S` above a cutoff `T`).

Unconditionally proved below:
1. `one_add_eq_two_pow_mul_prod_children`: whenever every odd prime divisor `g` of `1 + r`
   satisfies `c < g` and `g ∈ S`, the exact balance equation forces `v_g(1 + r) = 1` for every
   such `g`, giving the exact factorization
   `1 + r = 2 ^ (1 + r).factorization 2 * ∏ g ∈ S.filter (fun g => g ∣ 1 + r), g`.
2. `val_two_one_add_pos`: for any odd prime `r ∈ S` (`3 ≤ r`), `1 ≤ (1 + r).factorization 2`.

Splitting on the cardinality of `D = S.filter (fun g => g ∣ 1 + r)` (`D.card = 1` vs.
`2 ≤ D.card`) reduces the target cleanly to:
- `H1`: single-grandchild dyadic-shift chain `1 + r = 2 ^ (1 + r).factorization 2 * g`
  with `g ∈ S` and `T < g < r`.
- `H2`: consecutive two-level fork cascade where `r` is a smaller fork child and also forks
  into `g₁ < g₂` in `S` above `T` with `2 * g₁ * g₂ ∣ 1 + r`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1

open scoped Classical

/-- Exact factorization of 1 + r when every odd prime divisor of 1 + r lies in S above c. -/
lemma one_add_eq_two_pow_mul_prod_children {c a r : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ q ∈ S, q.Prime) (hS3 : ∀ q ∈ S, 3 ≤ q)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S)
    (hall : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → c < g ∧ g ∈ S) :
    1 + r = 2 ^ (1 + r).factorization 2 * ∏ g ∈ S.filter (fun g => g ∣ 1 + r), g := by
  classical
  let D := S.filter (fun g => g ∣ 1 + r)
  have hD_prime : ∀ g ∈ D, g.Prime := fun g hg => hp g (Finset.mem_filter.mp hg).1
  have hprodD_ne : ∏ g ∈ D, g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg => (hD_prime g hg).ne_zero
  have hprodS_ne : ∏ q ∈ S, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).ne_zero
  refine Nat.eq_of_factorization_eq (by omega) (mul_ne_zero (by positivity) hprodD_ne) fun q => ?_
  rw [Nat.factorization_mul (by positivity) hprodD_ne, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_apply,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val hD_prime q]
  by_cases hqP : q.Prime
  · by_cases hq2 : q = 2
    · subst q
      have h2nD : 2 ∉ D := fun h => by
        have := hS3 2 (Finset.mem_filter.mp h).1
        omega
      simp [h2nD]
    · have h2q : 2 ≠ q := Ne.symm hq2
      by_cases hqd : q ∣ 1 + r
      · obtain ⟨hcq, hqS⟩ := hall q hqP hq2 hqd
        have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hqS, hqd⟩
        have hge1 : 1 ≤ (1 + r).factorization q :=
          (hqP.dvd_iff_one_le_factorization (by omega)).mp hqd
        have hdvd_rhs : 1 + r ∣ (2 * (2 ^ a * c)) * (∏ s ∈ S, s) := by
          rw [← hbal]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => 1 + p) hr) _
        have hle_rhs := (Nat.factorization_le_iff_dvd (by omega)
          (mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc.ne'))
            hprodS_ne)).mpr hdvd_rhs q
        have hqnc : ¬ q ∣ c := fun h => (Nat.le_of_dvd hc h).not_gt hcq
        have hcf : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnc
        rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc.ne'))
            hprodS_ne,
          Finsupp.add_apply,
          Nat.factorization_mul (by decide) (mul_ne_zero (by positivity) hc.ne'),
          Finsupp.add_apply,
          Nat.factorization_mul (by positivity) hc.ne',
          Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_apply, if_neg h2q,
          Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg h2q, hcf,
          OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val hp q,
          if_pos hqS] at hle_rhs
        simp only [if_neg h2q, if_pos hqD, zero_add]
        omega
      · have hqnD : q ∉ D := fun h => hqd (Finset.mem_filter.mp h).2
        simp [Nat.factorization_eq_zero_of_not_dvd hqd, h2q, hqnD]
  · have h2q : 2 ≠ q := fun h => hqP (h ▸ Nat.prime_two)
    have hqnD : q ∉ D := fun h => hqP (hD_prime q h)
    simp [Nat.factorization_eq_zero_of_not_prime (1 + r) hqP, h2q, hqnD]

/-- For an odd prime r >= 3, 2 divides 1 + r so (1 + r).factorization 2 >= 1. -/
lemma val_two_one_add_pos {r : ℕ} (hrP : r.Prime) (hr3 : 3 ≤ r) :
    1 ≤ (1 + r).factorization 2 := by
  have hodd : Odd r := hrP.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hodd
  have h2d : 2 ∣ 1 + (2 * m + 1) := ⟨m + 1, by omega⟩
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d

/-- Single-grandchild dyadic-shift chain: 1 + r = 2 ^ v * g for a single g in S with T < g < r. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
        1 ≤ (1 + r).factorization 2 ∧
        ∃ g ∈ S, T < g ∧ g < r ∧ 1 + r = 2 ^ (1 + r).factorization 2 * g)).card ≤ K

/-- Two-level consecutive fork cascade: r is a smaller fork child and forks into g1 < g2 in S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
        (∃ g₁ ∈ S, ∃ g₂ ∈ S, T < g₁ ∧ g₁ < g₂ ∧ 2 * g₁ * g₂ ∣ 1 + r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T < g ∧ g ∈ S)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨T₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨T₂, K₂, hK₂⟩ := h2 c hc hpow
  let T := max c (max T₁ T₂)
  refine ⟨T, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha hs hI hp hb
  have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => (hp q hq).1
  have hS3 : ∀ q ∈ S, 3 ≤ q := fun q hq => (Finset.mem_Icc.mp (hI hq)).1
  let F₁ := S.filter (fun r =>
    (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
    1 ≤ (1 + r).factorization 2 ∧
    ∃ g ∈ S, T₁ < g ∧ g < r ∧ 1 + r = 2 ^ (1 + r).factorization 2 * g)
  let F₂ := S.filter (fun r =>
    (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
    (∃ g₁ ∈ S, ∃ g₂ ∈ S, T₂ < g₁ ∧ g₁ < g₂ ∧ 2 * g₁ * g₂ ∣ 1 + r) ∧
    ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T₂ < g ∧ g ∈ S)
  have hF1 : F₁.card ≤ K₁ := hK₁ a S ha hs hI hp hb
  have hF2 : F₂.card ≤ K₂ := hK₂ a S ha hs hI hp hb
  have hsub_union : S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
      (∃ g ∈ S, g ∣ 1 + r) ∧
      ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T < g ∧ g ∈ S) ⊆ F₁ ∪ F₂ := by
    intro r hr
    obtain ⟨hrS, hfork, ⟨g₀, hg₀S, hg₀dvd⟩, hall⟩ := Finset.mem_filter.mp hr
    have hv2 : 1 ≤ (1 + r).factorization 2 := val_two_one_add_pos (hS_prime r hrS) (hS3 r hrS)
    have hall_c : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → c < g ∧ g ∈ S := fun g hg h2 hd =>
      let h := hall g hg h2 hd
      ⟨lt_of_le_of_lt (le_max_left c (max T₁ T₂)) h.1, h.2⟩
    have hfac := one_add_eq_two_pow_mul_prod_children hc.pos hS_prime hS3 hb hrS hall_c
    let D := S.filter (fun g => g ∣ 1 + r)
    change 1 + r = 2 ^ (1 + r).factorization 2 * ∏ g ∈ D, g at hfac
    have hD_ne : D.Nonempty := ⟨g₀, Finset.mem_filter.mpr ⟨hg₀S, hg₀dvd⟩⟩
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
    by_cases hD1 : D.card = 1
    · obtain ⟨g, hDg⟩ := Finset.card_eq_one.mp hD1
      have hgD : g ∈ D := by rw [hDg]; exact Finset.mem_singleton_self g
      have hgS : g ∈ S := (Finset.mem_filter.mp hgD).1
      have hgdvd : g ∣ 1 + r := (Finset.mem_filter.mp hgD).2
      have hgP : g.Prime := hS_prime g hgS
      have hg3 : 3 ≤ g := hS3 g hgS
      have hg2 : g ≠ 2 := by omega
      have hTg : T < g := (hall g hgP hg2 hgdvd).1
      have hT1g : T₁ < g :=
        lt_of_le_of_lt (le_trans (le_max_left T₁ T₂) (le_max_right c (max T₁ T₂))) hTg
      have hmul : 1 + r = 2 ^ (1 + r).factorization 2 * g := by
        rw [hDg, Finset.prod_singleton] at hfac
        exact hfac
      have h2pow : 2 ≤ 2 ^ (1 + r).factorization 2 := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (1 + r).factorization 2 := Nat.pow_le_pow_right (by decide) hv2
      have h2g : 2 * g ≤ 1 + r := by
        rw [hmul]
        exact Nat.mul_le_mul_right g h2pow
      have hgr : g < r := by omega
      exact Finset.mem_union_left F₂ (Finset.mem_filter.mpr ⟨hrS, hfork, hv2, g, hgS, hT1g, hgr, hmul⟩)
    · have hDgt1 : 1 < D.card := by omega
      obtain ⟨x, hxD, y, hyD, hxy⟩ := Finset.one_lt_card.mp hDgt1
      have hord : ∃ g₁ ∈ D, ∃ g₂ ∈ D, g₁ < g₂ := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, hxD, y, hyD, hlt⟩
        · exact ⟨y, hyD, x, hxD, hgt⟩
      obtain ⟨g₁, hg₁D, g₂, hg₂D, hlt⟩ := hord
      have hg₁S : g₁ ∈ S := (Finset.mem_filter.mp hg₁D).1
      have hg₂S : g₂ ∈ S := (Finset.mem_filter.mp hg₂D).1
      have hall2 : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T₂ < g ∧ g ∈ S := fun g hg h2 hd =>
        let h := hall g hg h2 hd
        ⟨lt_of_le_of_lt (le_trans (le_max_right T₁ T₂) (le_max_right c (max T₁ T₂))) h.1, h.2⟩
      have hg₁P : g₁.Prime := hS_prime g₁ hg₁S
      have hg₁2 : g₁ ≠ 2 := by have := hS3 g₁ hg₁S; omega
      have hT₂g₁ : T₂ < g₁ := (hall2 g₁ hg₁P hg₁2 (Finset.mem_filter.mp hg₁D).2).1
      have hsubD : ({g₁, g₂} : Finset ℕ) ⊆ D := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hprod_dvd : g₁ * g₂ ∣ ∏ g ∈ D, g := by
        simpa [Finset.prod_pair hlt.ne] using
          Finset.prod_dvd_prod_of_subset ({g₁, g₂} : Finset ℕ) D (fun g => g) hsubD
      have h2dvd : 2 ∣ 2 ^ (1 + r).factorization 2 := dvd_pow_self 2 (by omega)
      have h2prod : 2 * g₁ * g₂ ∣ 1 + r := by
        rw [hfac, mul_assoc]
        exact Nat.mul_dvd_mul h2dvd hprod_dvd
      exact Finset.mem_union_right F₁
        (Finset.mem_filter.mpr ⟨hrS, hfork, ⟨g₁, hg₁S, g₂, hg₂S, hT₂g₁, hlt, h2prod⟩, hall2⟩)
  exact (Finset.card_le_card hsub_union).trans
    ((Finset.card_union_le F₁ F₂).trans (Nat.add_le_add hF1 hF2))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1
