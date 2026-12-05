import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/-! The prime-factor balance excludes the first three possible 2-adic orders of
   the exponent of 17, and 241 excludes multiples of 3 in the dyadic exponent.
   The small supplier split builds on ChristFollower873461's PR #45062.
   The analytic estimate uses DPS0340's parent reduction #40482. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (nx7 nx31 nx61 nx13_103 far_step zleaves_one table_close kk_le)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 5 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 11 ∣ n → padicValNat 2 n ≤ A

lemma lift_odd {x d k q : ℕ} (hq : q ∣ x ^ d + 1) :
    q ∣ x ^ (d * (2 * k + 1)) + 1 := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [pow_mul]
  exact hq.trans (by simpa using ho.nat_add_dvd_pow_add_pow (x ^ d) 1)

lemma sieve {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (he : e % 32 = 0) (ha : a % 8 = 4) : e % 256 = 0 ∧ ¬ 3 ∣ a := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, seedTwo, unique, _, _, squareFree, seedOdd, _⟩ := facts hP hK E
  constructor
  · have h32 : e % 64 ≠ 32 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 32) (k := e / 64) (q := 1409) (by decide)
      rw [show 32 * (2 * (e / 64) + 1) = e by omega, Nat.add_comm] at hseed
      have h1409 := seedOdd 1409 (by norm_num) (by decide) (by decide) hseed
      have h5 := close 5 (by norm_num) (by decide) (by decide) 1409 h1409 (by decide)
      have := unique 3 (by norm_num) (by decide) (by decide) 1409 h1409 5 h5 (by decide) (by decide)
      omega
    have h64 : e % 128 ≠ 64 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 64) (k := e / 128) (q := 769) (by decide)
      rw [show 64 * (2 * (e / 128) + 1) = e by omega, Nat.add_comm] at hseed
      have h769 := seedOdd 769 (by norm_num) (by decide) (by decide) hseed
      have h5 := close 5 (by norm_num) (by decide) (by decide) 769 h769 (by decide)
      have h11 := close 11 (by norm_num) (by decide) (by decide) 769 h769 (by decide)
      have := unique 3 (by norm_num) (by decide) (by decide) 5 h5 11 h11 (by decide) (by decide)
      omega
    have h128 : e % 256 ≠ 128 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 128) (k := e / 256) (q := 3329) (by decide)
      rw [show 128 * (2 * (e / 256) + 1) = e by omega, Nat.add_comm] at hseed
      have h3329 := seedOdd 3329 (by norm_num) (by decide) (by decide) hseed
      exact squareFree 3 (by norm_num) (by decide) (by decide) 3329 h3329 (by decide)
    omega
  · intro h3
    have hseed := lift_odd (x := 2) (d := 12) (k := a / 24) (q := 241) (by decide)
    rw [show 12 * (2 * (a / 24) + 1) = a by omega] at hseed
    have h241 := seedTwo 241 (by norm_num) (by decide) (by decide) hseed
    exact squareFree 11 (by norm_num) (by decide) (by decide) 241 h241 (by decide)

/-- Below 367 the only prime candidates feeding 23 have a smaller odd divisor
of their successor. Both 3 and 5 are distinct from the repeated prime 17. -/
lemma next23 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ p + 1 → 23 ≤ c) :
    367 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := hd
  have hk16 : k < 16 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by decide) (by decide) (by decide); omega)
    | (have := hl 5 (by norm_num) (by decide) (by decide) (by decide); omega)

/-- Specialize the path weights of DPS0340's parent reductions to 17.
Only 67 occurs among the first three candidates of the form 2^k * 17 - 1. -/
lemma small_supplier {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h5 : 5 ∉ P) (h11 : 11 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then 7/5 else
    if p = 7 then 64/51 else
    if p = 13 then 14/13*(104/102) else
    if p = 23 then 24/23*(368/366) else
    if p = 31 then 32/31*(62/61)*(488/486) else
    if p = 61 then 62/61*(488/486) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p; norm_num [β]
    by_cases h7 : p = 7
    · subst p; norm_num [β]
    by_cases h13 : p = 13
    · subst p; norm_num [β]
    by_cases h23 : p = 23
    · subst p; norm_num [β]
    by_cases h31 : p = 31
    · subst p; norm_num [β]
    by_cases h61 : p = 61
    · subst p; norm_num [β]
    simp only [β, if_neg h3, if_neg h7, if_neg h13, if_neg h23, if_neg h31, if_neg h61]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hchanged
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    have hcases : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 23 ∨ c = 31 ∨ c = 61 := by
      by_contra! h
      rcases h with ⟨h3, h7, h13, h23, h31, h61⟩
      exact hchanged (by simp [β, h3, h7, h13, h23, h31, h61])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hfar : 41 ≤ p
      · exact far_step (c := 3) (N := 41) (by decide) hfar hb (by norm_num [β])
      have hpf : p ≠ 5 := fun h => h5 (h ▸ hp)
      have hpe : p ≠ 11 := fun h => h11 (h ▸ hp)
      have hv : ¬ 5 ∣ p + 1 := fun v => h5 (close 5 (by norm_num) (by decide) (by decide) p hp v)
      have h9 := squareFree 3 (by norm_num) (by decide) (by decide) p hp
      have table : ∀ j : Fin 41, j.val.Prime → j.val ≠ 2 → j.val ≠ 5 → j.val ≠ 11 →
          3 ∣ j.val + 1 → ¬ 9 ∣ j.val + 1 → ¬ 5 ∣ j.val + 1 → j.val = 23 := by decide
      have h23 := table ⟨p, by omega⟩ hpp (hP p hp).2 hpf hpe hd h9 hv
      change p = 23 at h23
      subst p
      norm_num [β]
    · rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    · exact far_step (c := 13) (N := 103) (by decide) (nx13_103 hpp hd) hb (by norm_num [β])
    · exact far_step (c := 23) (N := 367) (by decide) (next23 hpp hd hl) hb (by norm_num [β])
    · rcases nx31 (by decide : 17 ≤ 17) hpp hd hl with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hb (by norm_num [β])
    · exact far_step (c := 61) (N := 487) (by decide) (nx61 hpp hd) hb (by norm_num [β])
  obtain ⟨L, sub, leaf, master⟩ := master_gen hP hK (by positivity) E β bounds edge
  have pos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (bounds x (sub hx)).1
  have mers := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
    (fun x hx => (hP x (sub (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => two_pow_of_no_odd_prime (fun c hc h2 hd =>
      (Finset.mem_filter.mp hx).2 ((Finset.mem_singleton.mp (leaf x (Finset.mem_filter.mp hx).1 c hc h2 hd)) ▸ hd)))
    (fun x hx => ⟨pos x (Finset.mem_filter.mp hx).1, (bounds x (sub (Finset.mem_filter.mp hx).1)).2⟩)
    (by norm_num [β])
  have sharp := zleaves_one (z := 17) (s := 3) (q0 := 67) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 h2 hp => (by decide : ∀ j : Fin 4, 1 ≤ j.val →
      (2 ^ j.val * 17 - 1).Prime → 2 ^ j.val * 17 - 1 = 67) ⟨k, by omega⟩ h1 hp)
    (L := L) (fun x hx => hP x (sub hx))
    (fun x hx c hc h2 hd => Finset.mem_singleton.mp (leaf x hx c hc h2 hd))
  have zw : (∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x) ≤
      ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp hx).1)).2)
  let C : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048/2047)
  have Cpos : 0 ≤ C := by norm_num [C, β]
  have prodBound := mul_le_mul mers (zw.trans sharp)
    (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le) Cpos
  rw [mul_comm (∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x) _,
    Finset.prod_filter_mul_prod_filter_not] at prodBound
  have master' := master.trans (mul_le_mul_of_nonneg_left prodBound (by positivity))
  exact table_close ha master' (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
    Cpos (by positivity) (le_refl _) (by norm_num [C, β])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 10 (max A B), fun n h hrep he ha => ?_⟩
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by norm_num
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  obtain ⟨he256, ha3⟩ := sieve hP E he ha
  by_cases hf : 5 ∣ n
  · exact (hA n h hrep he256 ha ha3 hf).trans ((le_max_left A B).trans (le_max_right _ _))
  by_cases hel : 11 ∣ n
  · exact (hB n h hrep he256 ha ha3 hel).trans ((le_max_right A B).trans (le_max_right _ _))
  exact (small_supplier hP E (by omega) (by omega) (fun v => hf (in_n 5 v))
    (fun v => hel (in_n 11 v))).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2
