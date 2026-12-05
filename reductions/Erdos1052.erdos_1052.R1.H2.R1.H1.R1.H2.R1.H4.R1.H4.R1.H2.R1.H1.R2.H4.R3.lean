import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/- For a >= 11 every candidate contains 7, and one missing 13 must be
   compensated by 5 and a prime at least 139 supplying 7. If 5 and 13
   both occur, every other simple prime exceeds 64; with 67 it exceeds 1450. The argument uses Graham's
   path bound as formalized in the parent reductions by DPS0340 et al.
   The preliminary exponent sieve and the 5-or-11 lemma are from
   Bdorion1's PR 46430, building on ChristFollower873461's PR 45062. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill nx7 nx13_103 nx31 nx61 far_step zleaves_one table_close kk_le)


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    padicValNat 2 n ≤ A

theorem weights_close {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e)
    (β : ℕ → ℚ)
    (bounds : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hle : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hlt : (1 + 1 / (2 : ℚ)^11) * (((1 + 17^4 : ℕ) : ℚ) / (17^4 : ℕ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048/2047)) *
        ((17^2 / (17^2 - 3)) * ((68/66) * (136/134)))) < 2) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, sub, leaf, master⟩ := master_gen hP hK (by positivity) E β bounds edge
  have pos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (bounds x (sub hx)).1
  have mers := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
    (fun x hx => (hP x (sub (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => two_pow_of_no_odd_prime (fun c hc h2 hd =>
      (Finset.mem_filter.mp hx).2 ((Finset.mem_singleton.mp (leaf x (Finset.mem_filter.mp hx).1 c hc h2 hd)) ▸ hd)))
    (fun x hx => ⟨pos x (Finset.mem_filter.mp hx).1, (bounds x (sub (Finset.mem_filter.mp hx).1)).2⟩)
    hle
  have sharp := zleaves_one (z := 17) (s := 3) (q0 := 67) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 h2 hp => by interval_cases k <;> first | rfl | (exfalso; norm_num at hp))
    (L := L) (fun x hx => hP x (sub hx))
    (fun x hx c hc h2 hd => Finset.mem_singleton.mp (leaf x hx c hc h2 hd))
  have zw : (∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x) ≤
      ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bounds x (sub (Finset.mem_filter.mp hx).1)).2)
  let C : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048/2047)
  have Cpos : 0 ≤ C := by
    obtain ⟨h3, h7, h31, h127⟩ := hle
    dsimp [C]
    positivity
  have prodBound := mul_le_mul mers (zw.trans sharp)
    (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le) Cpos
  rw [mul_comm (∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x) _,
    Finset.prod_filter_mul_prod_filter_not] at prodBound
  have master' := master.trans (mul_le_mul_of_nonneg_left prodBound (by positivity))
  exact table_close ha master' (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
    Cpos (by positivity) (le_refl _) (by norm_num [C] at hlt ⊢; exact hlt)


/-- Without 7 the paths above 3 and 31 and the leaves at 17 cannot reach abundance two. -/
theorem seven_mem {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) : 7 ∈ P := by
  classical
  by_contra h7
  let β (p : ℕ) : ℚ :=
    if p = 3 then 9408 / 5329 else
    if p = 5 then 7056 / 5329 else
    if p = 7 then 1 else
    if p = 19 then 5880 / 5329 else
    if p = 31 then 256 / 243 else
    if p = 37 then 5586 / 5329 else
    if p = 61 then 248 / 243 else
    if p = 73 then 5439 / 5329 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; exact (h7 hp).elim
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · subst p; norm_num [β]
    by_cases e37 : p = 37
    · subst p; norm_num [β]
    by_cases e61 : p = 61
    · subst p; norm_num [β]
    by_cases e73 : p = 73
    · subst p; norm_num [β]
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e37, if_neg e61, if_neg e73]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      by_cases hfar : 11 ≤ p
      · exact far_step (c := 3) (N := 11) (by decide) hfar hb (by norm_num [β])
      have tab : ∀ j : Fin 11, j.val.Prime → j.val ≠ 2 → 3 ∣ j.val + 1 → j.val = 5 := by decide
      have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
      change p = 5 at herr
      subst p; norm_num [β]
    by_cases ec5 : c = 5
    · subst c
      by_cases hfar : 29 ≤ p
      · exact far_step (c := 5) (N := 29) (by decide) hfar hb (by norm_num [β])
      have tab : ∀ j : Fin 29, j.val.Prime → j.val ≠ 2 → 5 ∣ j.val + 1 → j.val = 19 := by decide
      have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
      change p = 19 at herr
      subst p; norm_num [β]
    by_cases ec19 : c = 19
    · subst c
      by_cases hfar : 61 ≤ p
      · exact far_step (c := 19) (N := 61) (by decide) hfar hb (by norm_num [β])
      have tab : ∀ j : Fin 61, j.val.Prime → j.val ≠ 2 → 19 ∣ j.val + 1 → j.val = 37 := by decide
      have herr := tab ⟨p, by omega⟩ hpp (hP p hp).2 hd
      change p = 37 at herr
      subst p; norm_num [β]
    by_cases ec37 : c = 37
    · subst c
      by_cases hfar : 149 ≤ p
      · exact far_step (c := 37) (N := 149) (by decide) hfar hb (by norm_num [β])
      obtain ⟨k, hk⟩ := hd
      have hk5 : k < 5 := by omega
      have ep : p = 37 * k - 1 := by omega
      have only : p = 73 := by
        rw [ep] at hpp ⊢
        interval_cases k <;> first | rfl | (exfalso; norm_num at hpp)
      rw [only]; norm_num [β]
    by_cases ec73 : c = 73
    · subst c
      by_cases hfar : 293 ≤ p
      · exact far_step (c := 73) (N := 293) (by decide) hfar hb (by norm_num [β])
      obtain ⟨k, hk⟩ := hd
      have hk5 : k < 5 := by omega
      have ep : p = 73 * k - 1 := by omega
      rw [ep] at hpp
      interval_cases k <;> norm_num at hpp
    by_cases ec31 : c = 31
    · subst c
      rcases nx31 (by decide : 17 ≤ 17) hpp hd hl with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hb (by norm_num [β])
    by_cases ec61 : c = 61
    · subst c
      have hfar := nx61 hpp hd
      exact far_step (c := 61) (N := 487) (by decide) hfar hb (by norm_num [β])
    have ec7 : c ≠ 7 := fun h => h7 (h ▸ hc)
    exact (changed (by simp [β, ec3, ec5, ec7, ec19, ec31, ec37, ec61, ec73])).elim
  exact weights_close hP E ha he β bounds edge (by norm_num [β]) (by norm_num [β])


/-- If 5 is absent the smallest possible successor of 3 is 11.
Without 13 the retained successor of 7 is at least 181. -/
theorem five_or_thirteen {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h5 : 5 ∉ P) (h13 : 13 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
  let β (p : ℕ) : ℚ :=
    if p = 3 then 32/21 else if p = 11 then 8/7 else
    if p = 7 then 8/7*(182/180) else
    if p = 31 then 256/243 else if p = 61 then 248/243 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p; norm_num [β]
    by_cases h11 : p = 11
    · subst p; norm_num [β]
    by_cases h7 : p = 7
    · subst p; norm_num [β]
    by_cases h31 : p = 31
    · subst p; norm_num [β]
    by_cases h61 : p = 61
    · subst p; norm_num [β]
    simp only [β, if_neg h3, if_neg h11, if_neg h7, if_neg h31, if_neg h61]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl changed
    have hpp := (hP p hp).1
    have hb := (bounds p hp).2
    by_cases ec3 : c = 3
    · subst c
      by_cases hfar : 17 ≤ p
      · exact far_step (c := 3) (N := 17) (by decide) hfar hb (by norm_num [β])
      have tab : ∀ j : Fin 17, j.val.Prime → j.val ≠ 2 → j.val ≠ 5 →
          3 ∣ j.val + 1 → j.val = 11 := by decide
      have h11 := tab ⟨p, by omega⟩ hpp (hP p hp).2 (fun h => h5 (h ▸ hp)) hd
      change p = 11 at h11
      subst p; norm_num [β]
    by_cases ec11 : c = 11
    · subst c
      have hfar : 43 ≤ p := by
        by_contra! small
        have tab : ∀ j : Fin 43, j.val.Prime → j.val ≠ 2 → ¬ 11 ∣ j.val + 1 := by decide
        exact tab ⟨p, small⟩ hpp (hP p hp).2 hd
      exact far_step (c := 11) (N := 43) (by decide) hfar hb (by norm_num [β])
    by_cases ec7 : c = 7
    · subst c
      rcases nx7 (by decide : 17 ≤ 17) hpp hd
          (squareFree 7 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hb (by norm_num [β])
    by_cases ec31 : c = 31
    · subst c
      rcases nx31 (by decide : 17 ≤ 17) hpp hd hl with rfl | hfar
      · norm_num [β]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hb (by norm_num [β])
    by_cases ec61 : c = 61
    · subst c
      have hfar := nx61 hpp hd
      exact far_step (c := 61) (N := 487) (by decide) hfar hb (by norm_num [β])
    exact (changed (by simp [β, ec3, ec11, ec7, ec31, ec61])).elim
  exact weights_close hP E ha he β bounds edge (by norm_num [β]) (by norm_num [β])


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
  exact weights_close hP E ha he β bounds edge (by norm_num [β]) (by norm_num [β])


/-- Factor chains from the odd divisors of a/4 exclude all odd primes up to 19.
For example, 5 forces 61681, 30841, 2203, and 29 in turn. Both 29 and the
already present 5 or 11 would then supply the unique simple factor 3. -/
theorem exponent_coprime {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (h3 : ¬ 3 ∣ a) (present : 5 ∈ P ∨ 11 ∈ P) :
    a.Coprime 4849845 := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, seed, unique, _, _, squareFree, _, _⟩ := facts hP hK E
  have reject (q : ℕ) (hq : q ∈ P) (hd : 3 ∣ q + 1) (h5 : q ≠ 5) (h11 : q ≠ 11) : False := by
    rcases present with h | h
    · exact h5 (unique 3 (by decide) (by decide) (by decide) q hq 5 h hd (by decide))
    · exact h11 (unique 3 (by decide) (by decide) (by decide) q hq 11 h hd (by decide))
  have h5 : ¬ 5 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 20) (k := a / 40) (q := 61681) (by decide)
    rw [show 20 * (2 * (a / 40) + 1) = a by omega] at hd
    have p61681 := seed 61681 (by norm_num) (by decide) (by decide) hd
    have p30841 := close 30841 (by norm_num) (by decide) (by decide) 61681 p61681 (by decide)
    have p2203 := close 2203 (by norm_num) (by decide) (by decide) 30841 p30841 (by decide)
    have p29 := close 29 (by norm_num) (by decide) (by decide) 2203 p2203 (by decide)
    exact reject 29 p29 (by decide) (by decide) (by decide)
  have h7 : ¬ 7 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 28) (k := a / 56) (q := 15790321) (by decide)
    rw [show 28 * (2 * (a / 56) + 1) = a by omega] at hd
    have p15790321 := seed 15790321 (by norm_num) (by decide) (by decide) hd
    have p1361 := close 1361 (by norm_num) (by decide) (by decide) 15790321 p15790321 (by decide)
    exact reject 1361 p1361 (by decide) (by decide) (by decide)
  have h11 : ¬ 11 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 44) (k := a / 88) (q := 353) (by decide)
    rw [show 44 * (2 * (a / 88) + 1) = a by omega] at hd
    have p353 := seed 353 (by norm_num) (by decide) (by decide) hd
    exact reject 353 p353 (by decide) (by decide) (by decide)
  have h13 : ¬ 13 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 52) (k := a / 104) (q := 858001) (by decide)
    rw [show 52 * (2 * (a / 104) + 1) = a by omega] at hd
    have p858001 := seed 858001 (by norm_num) (by decide) (by decide) hd
    have p337 := close 337 (by norm_num) (by decide) (by decide) 858001 p858001 (by decide)
    exact squareFree 13 (by decide) (by decide) (by decide) 337 p337 (by decide)
  have h17 : ¬ 17 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 68) (k := a / 136) (q := 354689) (by decide)
    rw [show 68 * (2 * (a / 136) + 1) = a by omega] at hd
    have p354689 := seed 354689 (by norm_num) (by decide) (by decide) hd
    exact squareFree 3 (by decide) (by decide) (by decide) 354689 p354689 (by decide)
  have h19 : ¬ 19 ∣ a := by
    intro divides
    have hd := lift_odd (x := 2) (d := 76) (k := a / 152) (q := 1217) (by decide)
    rw [show 76 * (2 * (a / 152) + 1) = a by omega] at hd
    have p1217 := seed 1217 (by norm_num) (by decide) (by decide) hd
    exact reject 1217 p1217 (by decide) (by decide) (by decide)
  have cp (d : ℕ) (hd : d.Prime) (hn : ¬ d ∣ a) : a.Coprime d :=
    (hd.coprime_iff_not_dvd.mpr hn).symm
  rw [show 4849845 = 3 * 5 * 7 * 11 * 13 * 17 * 19 by decide]
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨⟨cp 3 (by decide) h3, cp 5 (by decide) h5⟩, cp 7 (by decide) h7⟩,
    cp 11 (by decide) h11⟩, cp 13 (by decide) h13⟩, cp 17 (by decide) h17⟩, cp 19 (by decide) h19⟩


theorem seven_supplier {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h7 : 7 ∈ P) (h5 : 5 ∈ P)
    (h13 : 13 ∉ P) (heven : e % 2 = 0) :
    ∃ p ∈ P, 139 ≤ p ∧ 7 ∣ p + 1 := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, unique, _, _, squareFree, _, _⟩ := facts hP hK E
  have hprime : Nat.Prime 7 := by decide
  have hd : 7 ∣ (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) h7).mul_left _
  have htwo : ¬ 7 ∣ 2 ^ a + 1 := by
    have powmod : 2 ^ a % 7 = 2 ^ (a % 3) % 7 := by
      conv_lhs => rw [← Nat.div_add_mod a 3, pow_add, pow_mul]
      have hperiod : (2 ^ 3) ^ (a / 3) ≡ 1 ^ (a / 3) [MOD 7] :=
        (show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow _
      simpa only [Nat.ModEq, one_pow, one_mul] using hperiod.mul_right (2 ^ (a % 3))
    have small := Nat.mod_lt a (by decide : 0 < 3)
    intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, powmod] at hz
    have tab : ∀ j : Fin 3, (2 ^ j.val % 7 + 1 % 7) % 7 ≠ 0 := by decide
    exact tab ⟨a % 3, small⟩ hz
  have hodd : ¬ 7 ∣ 1 + 17 ^ e := by
    obtain ⟨t, ht⟩ : Even e := Nat.even_iff.mpr heven
    intro h
    have hsq : 7 ∣ 1 + (17 ^ t) ^ 2 := by simpa [ht, pow_add, pow_two] using h
    have hzero := Nat.mod_eq_zero_of_dvd hsq
    rw [Nat.add_mod, Nat.pow_mod] at hzero
    have tab : ∀ j : Fin 7, (1 + j.val ^ 2) % 7 ≠ 0 := by decide
    exact tab ⟨17 ^ t % 7, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.add_mod] using hzero)
  have hprod := (hprime.dvd_mul.mp hd).resolve_left
    (fun v => (hprime.dvd_mul.mp v).elim htwo hodd)
  obtain ⟨p,hp,hdp⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hprod
  refine ⟨p, hp, ?_, hdp⟩
  by_contra! low
  obtain ⟨k, hk⟩ := hdp
  have hk20 : k < 20 := by omega
  have ep : p = 7 * k - 1 := by omega
  have tab : ∀ j : Fin 20, let x := 7 * j.val - 1
    x.Prime → x ≠ 2 → ¬ 49 ∣ x + 1 → x ≠ 13 → 3 ∣ x + 1 := by decide
  have small3 : p.Prime → p ≠ 2 → ¬ 49 ∣ p + 1 → p ≠ 13 → 3 ∣ p + 1 := by
    rw [ep]
    exact tab ⟨k, hk20⟩
  have h3 := small3 (hP p hp).1 (hP p hp).2
    (squareFree 7 (by norm_num) (by decide) (by decide) p hp) (fun eq => h13 (eq ▸ hp))
  have eq := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h3 (by decide)
  subst p; omega


/-- A finite set of forced primes leaves a strict gap before the next prime. -/
private theorem abundance_gap {a e K p : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ q ∈ P, q)
    (sub : S ⊆ P) (hp : p ∈ P) (outside : p ∉ S)
    (limit : (2 : ℚ) ≤ (1 + 1 / (K : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ))) :
    K < p := by
  classical
  by_contra! small
  apply lower_kill hP (by decide : Nat.Prime 17) E (S := insert p S)
    (Finset.insert_subset hp sub)
  rw [Finset.prod_insert outside]
  have pos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have leq : (p : ℚ) ≤ K := by exact_mod_cast small
  exact limit.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (one_div_le_one_div_of_le pos leq) 1)
    (Finset.prod_nonneg fun _ _ => by positivity))


/-- Necessary conditions for the prime-factor balance, independent of the three remaining hypotheses. -/
theorem large_prime_conditions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h32 : e % 32 = 0) (h8 : a % 8 = 4) :
    7 ∈ P ∧ (5 ∈ P ∨ 11 ∈ P) ∧ a.Coprime 4849845 ∧ e % 256 = 0 := by
  classical
  obtain ⟨h256, h3⟩ := sieve hP E h32 h8
  have present : 5 ∈ P ∨ 11 ∈ P := by
    by_contra! absent
    exact small_supplier hP E ha he absent.1 absent.2
  exact ⟨seven_mem hP E ha he, present, exponent_coprime hP E h8 h3 present, h256⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 10 (max A (max B C)), fun n h hrep he ha => ?_⟩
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
  have to_mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  obtain ⟨h7, present, coprime, he256⟩ := large_prime_conditions hP E (by omega) (by omega) he ha
  have h7n := in_n 7 h7
  by_cases h13 : 13 ∈ P
  · by_cases h5 : 5 ∈ P
    · have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
        fun c hc hd => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
      obtain ⟨close, _⟩ := facts hP hK E
      have h3 := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
      have base : ({3,5,7,13} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have gap (p : ℕ) (hp : p ∈ n.primeFactors) (hx : p ∉ ({2,3,5,7,13,17} : Finset ℕ)) : 64 < p := by
        have excluded := hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at excluded
        have pp := Nat.mem_primeFactors.mp hp
        have pP := to_mem p pp.1 excluded.1 excluded.2.2.2.2.2 pp.2.1
        apply abundance_gap hP E base pP (K := 64)
        · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
            (show p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13 from
              ⟨excluded.2.1, excluded.2.2.1, excluded.2.2.2.1, excluded.2.2.2.2.1⟩)
        · norm_num [Finset.prod_insert, Finset.prod_singleton]
      have gap67 (h67 : 67 ∣ n) (p : ℕ) (hp : p ∈ n.primeFactors)
          (hx : p ∉ ({2,3,5,7,13,17,67} : Finset ℕ)) : 1450 < p := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        obtain ⟨h2, h3', h5', h7', h13', h17, h67'⟩ := hx
        have pp := Nat.mem_primeFactors.mp hp
        have pP := to_mem p pp.1 h2 h17 pp.2.1
        have bigbase := Finset.insert_subset (to_mem 67 (by decide) (by decide) (by decide) h67) base
        apply abundance_gap hP E bigbase pP (K := 1450)
        · simp [h67', h3', h5', h7', h13']
        · norm_num [Finset.prod_insert, Finset.prod_singleton]
      have hh := hA n h hrep he256 ha coprime h7n (in_n 5 h5) (in_n 13 h13) gap gap67
      omega
    · have h11 := present.resolve_left h5
      have hh := hB n h hrep he256 ha coprime h7n (in_n 11 h11) (in_n 13 h13)
        (fun hd => h5 (to_mem 5 (by decide) (by decide) (by decide) hd))
      omega
  · have h5 : 5 ∈ P := by
      by_contra no5
      exact five_or_thirteen hP E (by omega) (by omega) no5 h13
    obtain ⟨p,hp,hbound,hd⟩ := seven_supplier hP E h7 h5 h13 (by omega)
    have hh := hC n h hrep he256 ha coprime h7n (in_n 5 h5)
      (fun hd => h13 (to_mem 13 (by decide) (by decide) (by decide) hd))
      ⟨p, (hP p hp).1, in_n p hp, hbound, hd⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
