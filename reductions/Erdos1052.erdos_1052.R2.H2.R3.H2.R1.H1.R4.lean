import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1
-- Credit: @tsik2011-dev

/-!
# Modulo-15 Subgraph Lock and One-Step Exit Injection for `v₂(1 + q) ≡ 1 (mod 4)` High Jumps

In `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1`, each high-jump prime `q ∈ S` has
`r = ordCompl[2](1 + q) ∈ S`, `32 ∣ 1 + q`, `v = (1 + q).factorization 2 ≡ 1 (mod 4)`,
`r % 3 = 1`, `q % 3 = 1`, and `r % 5 ∈ {1, 2}`.

Unconditionally, we prove `jump_mod15_dichotomy`:
1. Since `v % 4 = 1` and `32 ∣ 1 + q`, necessarily `5 ≤ v`, so `32 * r ≤ 1 + q`, and `2^v ≡ 2 (mod 5)`.
2. When `r % 5 = 1`, `r` is an odd prime with `r ≡ 1 (mod 15)`, forcing `31 ≤ r`, `991 ≤ q`, and `q ≡ 1 (mod 15)`.
   Thus these jumps stay inside the pure `1 (mod 15)` subgraph (`H1`).
3. When `r % 5 = 2`, `r ≡ 7 (mod 15)` (`7 ≤ r`), forcing `q ≡ 13 (mod 15)` (`223 ≤ q`). In particular,
   no vertex of the `v % 4 = 1` high-jump set ever satisfies `q ≡ 7 (mod 15)`, so `r` immediately exits
   the `v % 4 = 1` high-jump set in one step, and `demand_inj` maps these exit jumps injectively onto
   their `7 (mod 15)` target primes in `S` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R4

open scoped BigOperators

/-- Pure `1 (mod 15)` high-jump transitions with `v₂(1 + q) % 4 = 1`, `31 ≤ r`, and `991 ≤ q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 15 = 1 ∧ q % 15 = 1 ∧ 31 ≤ r ∧ 991 ≤ q)).card ≤ K

/-- Target primes `r ≡ 7 (mod 15)` in `S` receiving a one-step exit edge from `q ≡ 13 (mod 15)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        r % 15 = 7 ∧ 7 ≤ r ∧
        ∃ q ∈ S, 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
          q % 15 = 13 ∧ 223 ≤ q ∧ ordCompl[2] (1 + q) = r)).card ≤ K

theorem exp_ge_five_of_mod4 {q r v : ℕ}
    (hmul : 2 ^ v * r = 1 + q) (hv1 : v % 4 = 1) (h32 : 32 ∣ 1 + q) (h2nr : ¬ 2 ∣ r) :
    5 ≤ v := by
  by_contra hlt
  have hv_eq1 : v = 1 := by omega
  rw [hv_eq1, pow_one] at hmul
  exact h2nr (by omega)

theorem mod2_eq_one_of_not_dvd {r : ℕ} (h2nr : ¬ 2 ∣ r) : r % 2 = 1 := by omega

theorem mod5_step_one {x r v : ℕ}
    (hmul : 2 ^ v * r = x) (h2v : 2 ^ v % 5 = 2) (hr5 : r % 5 = 1) :
    x % 5 = 2 := by
  rw [← hmul, Nat.mul_mod, h2v, hr5]

theorem mod5_step_two {x r v : ℕ}
    (hmul : 2 ^ v * r = x) (h2v : 2 ^ v % 5 = 2) (hr5 : r % 5 = 2) :
    x % 5 = 4 := by
  rw [← hmul, Nat.mul_mod, h2v, hr5]

theorem mod15_arith (q r : ℕ)
    (hle32 : 32 * r ≤ 1 + q)
    (hrodd : r % 2 = 1)
    (hr_ne1 : r ≠ 1)
    (hr3 : r % 3 = 1)
    (hq3 : q % 3 = 1)
    (hq5_of_1 : r % 5 = 1 → (1 + q) % 5 = 2)
    (hq5_of_2 : r % 5 = 2 → (1 + q) % 5 = 4)
    (hr5 : r % 5 = 1 ∨ r % 5 = 2) :
    (r % 15 = 1 ∧ q % 15 = 1 ∧ 31 ≤ r ∧ 991 ≤ q) ∨
    (r % 15 = 7 ∧ q % 15 = 13 ∧ 7 ≤ r ∧ 223 ≤ q) := by
  rcases hr5 with h1 | h2
  · have hq5 : (1 + q) % 5 = 2 := hq5_of_1 h1
    clear hq5_of_1 hq5_of_2
    left
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have hq5 : (1 + q) % 5 = 4 := hq5_of_2 h2
    clear hq5_of_1 hq5_of_2
    right
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem jump_mod15_dichotomy {q : ℕ}
    (hrp : (ordCompl[2] (1 + q)).Prime)
    (h32 : 32 ∣ 1 + q)
    (hv1 : (1 + q).factorization 2 % 4 = 1)
    (hr3 : ordCompl[2] (1 + q) % 3 = 1)
    (hq3 : q % 3 = 1)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 2) :
    (ordCompl[2] (1 + q) % 15 = 1 ∧ q % 15 = 1 ∧
      31 ≤ ordCompl[2] (1 + q) ∧ 991 ≤ q) ∨
    (ordCompl[2] (1 + q) % 15 = 7 ∧ q % 15 = 13 ∧
      7 ≤ ordCompl[2] (1 + q) ∧ 223 ≤ q) := by
  have h1q : 1 + q ≠ 0 := (Nat.add_pos_left Nat.one_pos q).ne'
  have h2nr : ¬ 2 ∣ ordCompl[2] (1 + q) := Nat.not_dvd_ordCompl Nat.prime_two h1q
  have hmul : 2 ^ ((1 + q).factorization 2) * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hv5 : 5 ≤ (1 + q).factorization 2 := exp_ge_five_of_mod4 hmul hv1 h32 h2nr
  have hpow32 : 32 ≤ 2 ^ ((1 + q).factorization 2) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv5
  have hle32 : 32 * ordCompl[2] (1 + q) ≤ 1 + q :=
    (Nat.mul_le_mul_right (ordCompl[2] (1 + q)) hpow32).trans_eq hmul
  have h2v : 2 ^ ((1 + q).factorization 2) % 5 = 2 :=
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five _).1 hv1
  exact mod15_arith q (ordCompl[2] (1 + q)) hle32 (mod2_eq_one_of_not_dvd h2nr)
    hrp.ne_one hr3 hq3 (mod5_step_one hmul h2v) (mod5_step_two hmul h2v) hr5

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  refine ⟨K₁ + K₂, ?_⟩
  intro a S b u ha hsize interval support balance
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  set F := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let A := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 15 = 1 ∧ q % 15 = 1 ∧ 31 ≤ r ∧ 991 ≤ q)
  let Bsrc := F.filter (fun q => d q % 15 = 7 ∧ q % 15 = 13 ∧ 7 ≤ d q ∧ 223 ≤ q)
  let B := S.filter (fun r =>
    r % 15 = 7 ∧ 7 ≤ r ∧
    ∃ q ∈ S, 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
      q % 15 = 13 ∧ 223 ≤ q ∧ ordCompl[2] (1 + q) = r)
  have hdiv := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide balance
  have hp1 : ∀ q ∈ S, q.Prime := fun q hq => (support q hq).1
  have hout : ∀ q ∈ S, ¬ q ∣ c := fun q hq h => (support q hq).2 (dvd_mul_of_dvd_right h _)
  have hd_ne : ∀ q ∈ S, d q ≠ 0 :=
    fun q _ => (Nat.ordCompl_pos 2 (Nat.add_pos_left Nat.one_pos q).ne').ne'
  have hcover : F ⊆ A ∪ Bsrc := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv1, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hq
    rcases jump_mod15_dichotomy (hp1 _ hrS) h32 hv1 hr3 hq3 hr5 with
      ⟨hr15, hq15, hr31, hq991⟩ | ⟨hr15, hq15, hr7, hq223⟩
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqS, hrS, h32, hv1, hr15, hq15, hr31, hq991⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hq, hr15, hq15, hr7, hq223⟩)
  have hBsrc_le : Bsrc.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn d
    · intro q hq
      obtain ⟨hqF, hr15, hq15, hr7, hq223⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hrS, h32, hv1, _, _, _⟩ := Finset.mem_filter.mp hqF
      exact Finset.mem_filter.mpr ⟨hrS, hr15, hr7, q, hqS, h32, hv1, hq15, hq223, rfl⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hq₁S, hr₁S, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1
      obtain ⟨hq₂S, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1
      exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_inj hc.pos.ne' hp1 hout hd_ne hdiv
        hq₁S hq₂S hr₁S heq
  have hA : A.card ≤ K₁ := hK₁ a S ha hsize interval support balance
  have hB : B.card ≤ K₂ := hK₂ a S ha hsize interval support balance
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le A Bsrc).trans (Nat.add_le_add hA (hBsrc_le.trans hB)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R4
