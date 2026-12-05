import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R1.H1`

We prove unconditionally that `π (x + 69) ≤ π x + π 69` for every `x > 138`, breaking past the
mod-30 wheel barrier (`y ≤ 68`) via an aligned mod-30 + mod-7 wheel decomposition:
1. Writing `a = x + 1 = 30 * q + t` (`0 ≤ t < 30`), the interval `Finset.Ico a (a + 69)` splits
   into:
   - the aligned mod-30 block `A₂ = Ico (30 * (q + 1)) (30 * (q + 2))`, whose 8 mod-30 coprime
     residues `{1, 7, 11, 13, 17, 19, 23, 29}` cover all 7 residue classes mod `7`, so at least
     one is divisible by `7` (and `> 7`, hence composite), leaving `≤ 7` primes;
   - the flanking intervals `A₁ = Ico a (30 * (q + 1))` and `A₃ = Ico (30 * (q + 2)) (a + 60)`,
     on whose union `n ↦ n % 30` is injective and maps primes `> 5` into the 8 coprime residues
     mod `30`, leaving `≤ 8` primes;
   - the 9-element tail `A₄ = Ico (a + 60) (a + 69)`, split into `6 + 3` elements mod `6`,
     leaving `≤ 2 + 2 = 4` primes.
2. Combining yields `π (x + 69) - π x ≤ 7 + 8 + 4 = 19 ≤ π 69`, with `19 ≤ π 69` witnessed
   explicitly by the 19 primes `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}`.
-/

open scoped Nat.Prime

private lemma primeCounting_add_eq (x n : ℕ) :
    π (x + n) = π x + ((Finset.Ico (x + 1) (x + n + 1)).filter Nat.Prime).card := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep : π (x + (n + 1)) = π (x + n) + if (x + n + 1).Prime then 1 else 0 := by
      change Nat.count Nat.Prime (x + (n + 1) + 1) =
        Nat.count Nat.Prime (x + n + 1) + if (x + n + 1).Prime then 1 else 0
      have hidx : x + (n + 1) + 1 = x + n + 1 + 1 := by omega
      rw [hidx, Nat.count_succ]
    have hIco : Finset.Ico (x + 1) (x + (n + 1) + 1) =
        insert (x + n + 1) (Finset.Ico (x + 1) (x + n + 1)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : x + n + 1 ∉ Finset.Ico (x + 1) (x + n + 1) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hstep, ih, hIco, Finset.filter_insert]
    by_cases hp : (x + n + 1).Prime
    · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem]
      · omega
      · intro hm
        exact hnotmem (Finset.mem_filter.mp hm).1
    · rw [if_neg hp, if_neg hp]
      omega

private lemma prime_mod30_mem {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    p % 30 ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  have hd : ∀ d : ℕ, 2 ≤ d → d ≤ 7 → ¬ d ∣ p := by
    intro d hd2 hd7 hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · omega
  have h2 : (p % 30) % 2 ≠ 0 :=
    fun h => hd 2 (by omega) (by omega) ⟨15 * (p / 30) + (p % 30) / 2, by omega⟩
  have h3 : (p % 30) % 3 ≠ 0 :=
    fun h => hd 3 (by omega) (by omega) ⟨10 * (p / 30) + (p % 30) / 3, by omega⟩
  have h5 : (p % 30) % 5 ≠ 0 :=
    fun h => hd 5 (by omega) (by omega) ⟨6 * (p / 30) + (p % 30) / 5, by omega⟩
  have hlt : p % 30 < 30 := Nat.mod_lt p (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  generalize p % 30 = r at h2 h3 h5 hlt ⊢
  interval_cases r <;> omega

private lemma prime_mod7_ne_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) : p % 7 ≠ 0 := by
  intro h0
  have hdvd : 7 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
  rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | hself
  · omega
  · omega

private lemma prime_mod6_mem {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    p % 6 ∈ ({1, 5} : Finset ℕ) := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_iff_mod_eq_zero.mpr h0) with h | h
    · omega
    · omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr h0) with h | h
    · omega
    · omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma aligned_mod30_primes_le_seven {m : ℕ} (hm : 8 ≤ 30 * m) :
    ((Finset.Ico (30 * m) (30 * (m + 1))).filter Nat.Prime).card ≤ 7 := by
  let R8 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hR8_card : R8.card = 8 := by decide
  have hex_bad : ∃ r ∈ R8, (30 * m + r) % 7 = 0 := by
    have hlt7 : (30 * m) % 7 < 7 := Nat.mod_lt _ (by omega)
    have hcases : (30 * m) % 7 = 0 ∨ (30 * m) % 7 = 1 ∨ (30 * m) % 7 = 2 ∨
        (30 * m) % 7 = 3 ∨ (30 * m) % 7 = 4 ∨ (30 * m) % 7 = 5 ∨ (30 * m) % 7 = 6 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact ⟨7, by decide, by omega⟩
    · exact ⟨13, by decide, by omega⟩
    · exact ⟨19, by decide, by omega⟩
    · exact ⟨11, by decide, by omega⟩
    · exact ⟨17, by decide, by omega⟩
    · exact ⟨23, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
  obtain ⟨r₀, hr₀R8, hr₀7⟩ := hex_bad
  let S : Finset ℕ := (Finset.Ico (30 * m) (30 * (m + 1))).filter Nat.Prime
  have hsub : S.image (fun p => p % 30) ⊆ R8.erase r₀ := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨p, hpS, rfl⟩ := hr
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hpS
    rcases hpS with ⟨⟨hlo, hhi⟩, hpp⟩
    have hp7 : 7 < p := by omega
    have hmem : p % 30 ∈ R8 := prime_mod30_mem hpp hp7
    refine Finset.mem_erase.mpr ⟨?_, hmem⟩
    intro heq
    have hpeq : p = 30 * m + r₀ := by omega
    have h7 : p % 7 = 0 := by rw [hpeq]; exact hr₀7
    exact prime_mod7_ne_zero hpp hp7 h7
  have hinj : Set.InjOn (fun p => p % 30) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  have her : (R8.erase r₀).card = 7 := by
    have h := Finset.card_erase_add_one hr₀R8
    omega
  calc S.card = (S.image (fun p => p % 30)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (R8.erase r₀).card := Finset.card_le_card hsub
    _ = 7 := her

private lemma mod6_block_primes_le_two {b L : ℕ} (hb : 8 ≤ b) (hL : L ≤ 6) :
    ((Finset.Ico b (b + L)).filter Nat.Prime).card ≤ 2 := by
  let S : Finset ℕ := (Finset.Ico b (b + L)).filter Nat.Prime
  have hsub : S.image (fun p => p % 6) ⊆ ({1, 5} : Finset ℕ) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨p, hpS, rfl⟩ := hr
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hpS
    exact prime_mod6_mem hpS.2 (by omega)
  have hinj : Set.InjOn (fun p => p % 6) (S : Set ℕ) := by
    intro a ha b' hb' hab
    dsimp only at hab
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb'
    omega
  have hcard2 : ({1, 5} : Finset ℕ).card = 2 := by decide
  calc S.card = (S.image (fun p => p % 6)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({1, 5} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 2 := hcard2

private lemma nineteen_le_primeCounting_69 : 19 ≤ π 69 := by
  change 19 ≤ Nat.count Nat.Prime 70
  rw [Nat.count_eq_card_filter_range]
  let P19 : Finset ℕ :=
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}
  have hcard : P19.card = 19 := by decide
  have hsub : P19 ⊆ (Finset.range 70).filter Nat.Prime := by
    intro p hp
    simp only [P19, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
  exact hcard ▸ Finset.card_le_card hsub

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1.H1 := by
  intro x hx
  rw [primeCounting_add_eq x 69]
  let a : ℕ := x + 1
  let q : ℕ := a / 30
  let t : ℕ := a % 30
  have ha_eq : a = 30 * q + t := by omega
  have ht_lt : t < 30 := Nat.mod_lt a (by omega)
  let A₁ : Finset ℕ := Finset.Ico a (30 * (q + 1))
  let A₂ : Finset ℕ := Finset.Ico (30 * (q + 1)) (30 * (q + 2))
  let A₃ : Finset ℕ := Finset.Ico (30 * (q + 2)) (a + 60)
  let A₄ : Finset ℕ := Finset.Ico (a + 60) (a + 66)
  let A₅ : Finset ℕ := Finset.Ico (a + 66) (a + 69)
  have hcover : (Finset.Ico (x + 1) (x + 69 + 1)).filter Nat.Prime ⊆
      ((A₁ ∪ A₃).filter Nat.Prime) ∪ (A₂.filter Nat.Prime) ∪
      (A₄.filter Nat.Prime) ∪ (A₅.filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hlo, hhi⟩, hpp⟩
    simp only [Finset.mem_union, Finset.mem_filter, A₁, A₂, A₃, A₄, A₅, Finset.mem_Ico]
    by_cases h1 : p < 30 * (q + 1)
    · left; left; left; exact ⟨Or.inl ⟨by omega, h1⟩, hpp⟩
    · by_cases h2 : p < 30 * (q + 2)
      · left; left; right; exact ⟨⟨by omega, h2⟩, hpp⟩
      · by_cases h3 : p < a + 60
        · left; left; left; exact ⟨Or.inr ⟨by omega, h3⟩, hpp⟩
        · by_cases h4 : p < a + 66
          · left; right; exact ⟨⟨by omega, h4⟩, hpp⟩
          · right; exact ⟨⟨by omega, by omega⟩, hpp⟩
  have hflank : ((A₁ ∪ A₃).filter Nat.Prime).card ≤ 8 := by
    let F : Finset ℕ := (A₁ ∪ A₃).filter Nat.Prime
    let R8 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
    have hR8_card : R8.card = 8 := by decide
    have hsub : F.image (fun p => p % 30) ⊆ R8 := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨p, hpF, rfl⟩ := hr
      simp only [F, A₁, A₃, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico] at hpF
      rcases hpF with ⟨⟨hlo, _⟩ | ⟨hlo, _⟩, hpp⟩
      · exact prime_mod30_mem hpp (by omega)
      · exact prime_mod30_mem hpp (by omega)
    have hinj : Set.InjOn (fun p => p % 30) (F : Set ℕ) := by
      intro u hu v hv huv
      dsimp only at huv
      simp only [F, A₁, A₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico] at hu hv
      rcases hu.1 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · rcases hv.1 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
        · omega
        · omega
      · rcases hv.1 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
        · omega
        · omega
    calc F.card = (F.image (fun p => p % 30)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R8.card := Finset.card_le_card hsub
      _ = 8 := hR8_card
  have hmid : (A₂.filter Nat.Prime).card ≤ 7 :=
    aligned_mod30_primes_le_seven (by omega : 8 ≤ 30 * (q + 1))
  have htail1 : (A₄.filter Nat.Prime).card ≤ 2 := by
    have h : A₄ = Finset.Ico (a + 60) (a + 60 + 6) := rfl
    rw [h]
    exact mod6_block_primes_le_two (by omega) (by omega)
  have htail2 : (A₅.filter Nat.Prime).card ≤ 2 := by
    have h : A₅ = Finset.Ico (a + 66) (a + 66 + 3) := rfl
    rw [h]
    exact mod6_block_primes_le_two (by omega) (by omega)
  have hcard19 : ((Finset.Ico (x + 1) (x + 69 + 1)).filter Nat.Prime).card ≤ 19 := by
    calc ((Finset.Ico (x + 1) (x + 69 + 1)).filter Nat.Prime).card
        ≤ (((A₁ ∪ A₃).filter Nat.Prime) ∪ (A₂.filter Nat.Prime) ∪
            (A₄.filter Nat.Prime) ∪ (A₅.filter Nat.Prime)).card := Finset.card_le_card hcover
      _ ≤ (((A₁ ∪ A₃).filter Nat.Prime) ∪ (A₂.filter Nat.Prime) ∪
            (A₄.filter Nat.Prime)).card + (A₅.filter Nat.Prime).card := Finset.card_union_le _ _
      _ ≤ (((A₁ ∪ A₃).filter Nat.Prime) ∪ (A₂.filter Nat.Prime)).card +
            (A₄.filter Nat.Prime).card + (A₅.filter Nat.Prime).card := by
            have := Finset.card_union_le (((A₁ ∪ A₃).filter Nat.Prime) ∪ (A₂.filter Nat.Prime))
              (A₄.filter Nat.Prime)
            omega
      _ ≤ ((A₁ ∪ A₃).filter Nat.Prime).card + (A₂.filter Nat.Prime).card +
            (A₄.filter Nat.Prime).card + (A₅.filter Nat.Prime).card := by
            have := Finset.card_union_le ((A₁ ∪ A₃).filter Nat.Prime) (A₂.filter Nat.Prime)
            omega
      _ ≤ 19 := by omega
  have hpi69 : 19 ≤ π 69 := nineteen_le_primeCounting_69
  omega
