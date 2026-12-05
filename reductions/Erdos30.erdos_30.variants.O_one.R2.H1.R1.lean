import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2

-- Reduction Erdos30.erdos_30.variants.O_one.R2.H1.R1 of step Erdos30.erdos_30.variants.O_one.R2.H1
-- Credit: @Lexovian

/-!
# General prime-power integer Bose theorem and stride-6 arithmetic progression reduction

The target step `OMA.R_Erdos30_erdos_30_variants_O_one_R2.H1` asks for `d, c : ℕ` such that every
`m` avoiding prime predecessors `(q + 1).Prime` on `[m, m + d]` admits an `m`-element Sidon subset
`A ⊆ Finset.Icc 1 (m^2 + c * m)`.

Inside this reduction we prove unconditionally:
1. **Iterated Frobenius additivity** (`add_pow_prime_pow`) and the **General Prime-Power Integer
   Bose Sidon Theorem** (`bose_primePow_sidon`): for every prime power `q = p^r` (`IsPrimePow q`),
   discrete logarithms inside `(GaloisField p (2 * r))ˣ` produce an explicit `q`-element Sidon
   subset `A ⊆ Finset.Icc 1 (q^2)`, discharging all bounded neighborhoods `[q - d, q]` of prime
   powers (`fits_near_primePow`).
2. **Stride-6 cofinality reduction** (`stride_six_transfer`): to construct linear-excess Sidon
   packings for all `m`, it suffices to construct them solely for multiples `m = 6 * k` (`k ≥ 1`);
   any general `m` rounds up to `6 * (m / 6 + 1) ≤ m + 6` and restricts to an `m`-element Sidon
   subset inside `[1, m^2 + (c + 12 + 36 + 6 * c) * m]`.

Combining both unconditional theorems reduces `O_one.R2.H1` to multiples `6 * k` lying in joint
prime-predecessor and prime-power deserts, split by arithmetic radical structure of the quotient `k`:
- `H1`: Squarefree quotients `Squarefree k` (`m = 6 * k` in prime-power deserts).
- `H2`: Non-squarefree quotients `¬ Squarefree k` (`m = 6 * k` in prime-power deserts).
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R2_H1_R1

/-- Multiples `6 * k` with `Squarefree k` in joint prime-predecessor and prime-power deserts admit
linear-excess Sidon packings. -/
def H1 : Prop :=
  ∃ d c : ℕ, ∀ k : ℕ, 1 ≤ k → Squarefree k →
    (∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d → ¬ (q + 1).Prime ∧ ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * k) ^ 2 + c * (6 * k)) ∧
      IsSidon (A : Set ℕ) ∧ A.card = 6 * k

/-- Multiples `6 * k` with `¬ Squarefree k` in joint prime-predecessor and prime-power deserts admit
linear-excess Sidon packings. -/
def H2 : Prop :=
  ∃ d c : ℕ, ∀ k : ℕ, 1 ≤ k → ¬ Squarefree k →
    (∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d → ¬ (q + 1).Prime ∧ ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * k) ^ 2 + c * (6 * k)) ∧
      IsSidon (A : Set ℕ) ∧ A.card = 6 * k

section Proof

private lemma add_pow_prime_pow {p n : ℕ} [Fact p.Prime]
    (r : ℕ) (x y : GaloisField p n) :
    (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact add_pow_char (x ^ (p ^ r)) (y ^ (p ^ r)) p

private lemma bose_primePow_sidon {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q := by
  classical
  obtain ⟨p, r, hp_prime, hr, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  set q : ℕ := p ^ r
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (2 * r)
  let : Fintype L := Fintype.ofFinite (GaloisField p (2 * r))
  have hcardL : Nat.card L = q ^ 2 := by
    rw [GaloisField.card p (2 * r) (by omega), mul_comm 2 r, pow_mul]
  have hq2 : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hcardU : Nat.card Lˣ = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hg_pow_ne : (g : L) ^ q ≠ (g : L) := by
    intro heq
    have h1 : g ^ (q - 1) = 1 := by
      apply Units.ext
      have hmul : (g : L) ^ (q - 1) * (g : L) = 1 * (g : L) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq, one_mul]
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd : orderOf g ∣ q - 1 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hq_sq : 4 ≤ q ^ 2 := by nlinarith
    have hle' : q ^ 2 ≤ q := by omega
    nlinarith
  have hadd_pow : ∀ x y : L, (x + y) ^ q = x ^ q + y ^ q := fun x y =>
    add_pow_prime_pow r (x : GaloisField p (2 * r)) (y : GaloisField p (2 * r))
  let F : Finset L := insert 0 ((Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L))
  have hF_fix : ∀ c ∈ F, c ^ q = c := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with rfl | ⟨k, _, rfl⟩
    · exact zero_pow (by omega)
    · have hbase : (g ^ (q + 1)) ^ q = g ^ (q + 1) := by
        rw [← pow_mul]
        have hexp : (q + 1) * q = (q ^ 2 - 1) + (q + 1) := by
          zify [show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hexp, pow_add, ← hord, pow_orderOf_eq_one, one_mul]
      have hpow : ((g ^ (q + 1)) ^ k) ^ q = (g ^ (q + 1)) ^ k := by
        rw [← pow_mul, mul_comm k q, pow_mul, hbase]
      exact_mod_cast congrArg Units.val hpow
  have hF_card : F.card = q := by
    have h0 : (0 : L) ∉ (Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k _ hk
      exact Units.ne_zero _ hk
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rw [Finset.card_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (by omega)).symm
      have hu : (g ^ (q + 1)) ^ k₁ = (g ^ (q + 1)) ^ k₂ := Units.ext heq
      have h1 : g ^ ((q + 1) * (k₂ - k₁)) = 1 := by
        rw [pow_mul]
        have hmul : (g ^ (q + 1)) ^ k₁ * (g ^ (q + 1)) ^ (k₂ - k₁) = (g ^ (q + 1)) ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hu]
        exact mul_left_cancel hmul
      have hdvd : q ^ 2 - 1 ∣ (q + 1) * (k₂ - k₁) := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      rw [hfac] at hdvd
      have hdvd' : q - 1 ∣ k₂ - k₁ := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  have hne_zero : ∀ c ∈ F, (g : L) + c ≠ 0 := by
    intro c hc hzero
    have h1 : ((g : L) + c) ^ q = 0 := by rw [hzero, zero_pow (by omega)]
    rw [hadd_pow, hF_fix c hc] at h1
    apply hg_pow_ne
    linear_combination h1 - hzero
  have hex_log : ∀ c ∈ F, ∃ a : ℕ, a < q ^ 2 - 1 ∧ (g : L) ^ a = (g : L) + c := by
    intro c hc
    let u : Lˣ := Units.mk0 ((g : L) + c) (hne_zero c hc)
    obtain ⟨m, hm⟩ := hg u
    have hpos : 0 < orderOf g := by
      rw [hord]; have : 4 ≤ q ^ 2 := by nlinarith
      omega
    have hposZ : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hpos
    have hnn := Int.emod_nonneg m hposZ.ne'
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_, ?_⟩
    · have hltZ := Int.emod_lt_of_pos m hposZ
      have hltN : (m % (orderOf g : ℤ)).toNat < orderOf g := by
        zify; rwa [Int.toNat_of_nonneg hnn]
      exact hltN.trans_eq hord
    · have hgk : g ^ (m % (orderOf g : ℤ)).toNat = u := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]; exact hm
      simpa [u] using congrArg Units.val hgk
  let f : L → ℕ := fun c ↦ if hc : c ∈ F then Classical.choose (hex_log c hc) else 0
  have hf_lt : ∀ c ∈ F, f c < q ^ 2 - 1 := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).1
  have hf_pow : ∀ c ∈ F, (g : L) ^ f c = (g : L) + c := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).2
  let ψ : L → ℕ := fun c ↦ f c + 1
  let A : Finset ℕ := F.image ψ
  have hA_sub : A ⊆ Finset.Icc 1 (q ^ 2) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have hlt := hf_lt c hc
    have hq_sq : 1 ≤ q ^ 2 := by nlinarith
    dsimp only [ψ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_card : A.card = q := by
    rw [Finset.card_image_of_injOn, hF_card]
    intro c₁ hc₁ c₂ hc₂ heq
    have hfeq : f c₁ = f c₂ := by dsimp [ψ] at heq; omega
    have hp1 := hf_pow c₁ hc₁
    have hp2 := hf_pow c₂ hc₂
    rw [hfeq] at hp1
    exact add_left_cancel (hp1.symm.trans hp2)
  have hA_sidon : IsSidon (A : Set ℕ) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [A, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁, rfl⟩ := ha₁
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨c₂, hc₂, rfl⟩ := ha₂
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hsum_nat : f c₁ + f c₂ = f d₁ + f d₂ := by dsimp [ψ] at hsum; omega
    have hprod : ((g : L) + c₁) * ((g : L) + c₂) = ((g : L) + d₁) * ((g : L) + d₂) := by
      rw [← hf_pow c₁ hc₁, ← hf_pow c₂ hc₂, ← hf_pow d₁ hd₁, ← hf_pow d₂ hd₂,
        ← pow_add, ← pow_add, hsum_nat]
    have hlin : (c₁ + c₂) * (g : L) + c₁ * c₂ = (d₁ + d₂) * (g : L) + d₁ * d₂ := by
      linear_combination hprod
    have hlin_q : (c₁ + c₂) * (g : L) ^ q + c₁ * c₂ = (d₁ + d₂) * (g : L) ^ q + d₁ * d₂ := by
      have h := congrArg (fun x : L ↦ x ^ q) hlin
      simp only [hadd_pow, mul_pow, hF_fix c₁ hc₁, hF_fix c₂ hc₂, hF_fix d₁ hd₁, hF_fix d₂ hd₂] at h
      exact h
    have hdiff : (c₁ + c₂ - (d₁ + d₂)) * ((g : L) ^ q - (g : L)) = 0 := by
      linear_combination hlin_q - hlin
    have hsum_c : c₁ + c₂ = d₁ + d₂ := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact (hg_pow_ne (sub_eq_zero.mp h)).elim
    have hprod_c : c₁ * c₂ = d₁ * d₂ := by
      linear_combination hlin - (g : L) * hsum_c
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_c - hprod_c
    rcases mul_eq_zero.mp hquad with h | h
    · have h1 : c₁ = d₁ := sub_eq_zero.mp h
      have h2 : c₂ = d₂ := by linear_combination hsum_c - h1
      exact Or.inl ⟨congrArg ψ h1, congrArg ψ h2⟩
    · have h1 : c₁ = d₂ := sub_eq_zero.mp h
      have h2 : c₂ = d₁ := by linear_combination hsum_c - h1
      exact Or.inr ⟨congrArg ψ h1, congrArg ψ h2⟩
  exact ⟨A, hA_sub, hA_sidon, hA_card⟩

private lemma fits_near_primePow (m d : ℕ) (hm : 1 ≤ m)
    (hnear : ∃ q : ℕ, IsPrimePow q ∧ m ≤ q ∧ q ≤ m + d) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + (2 * d + d ^ 2) * m) ∧
      IsSidon (A : Set ℕ) ∧ A.card = m := by
  obtain ⟨q, hq_pp, hmq, hqmd⟩ := hnear
  obtain ⟨B, hB_sub, hB_sidon, hB_card⟩ := bose_primePow_sidon hq_pp
  obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (hB_card ▸ hmq)
  have hN : q ^ 2 ≤ m ^ 2 + (2 * d + d ^ 2) * m := by
    have hsq : q ^ 2 ≤ (m + d) ^ 2 := Nat.pow_le_pow_left hqmd 2
    nlinarith
  exact ⟨A, hAB.trans (hB_sub.trans (Finset.Icc_subset_Icc_right hN)),
    Set.IsSidon.subset hB_sidon (fun _ hx ↦ hAB hx), hA_card⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R2.H1 := by
  rintro ⟨d₁, c₁, h1⟩ ⟨d₂, c₂, h2⟩
  let d₀ := max d₁ d₂
  let d := d₀ + 6
  let c₀ := max c₁ c₂
  let c := max (7 * c₀ + 48) (2 * d + d ^ 2)
  refine ⟨d, c, fun m hm_nopred ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst m
    exact ⟨∅, by simp, by simp [IsSidon], by simp⟩
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  by_cases hnear : ∃ q : ℕ, IsPrimePow q ∧ m ≤ q ∧ q ≤ m + d
  · obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := fits_near_primePow m d hm1 hnear
    have hc : 2 * d + d ^ 2 ≤ c := le_max_right _ _
    exact OMA.R_Erdos30_erdos_30_variants_O_one_R2.fits_mono ⟨A, hA_sub, hA_sid, hA_card⟩
      (Nat.add_le_add_left (Nat.mul_le_mul_right m hc) _)
  · let k : ℕ := m / 6 + 1
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hmk : m ≤ 6 * k := by dsimp [k]; omega
    have hk_hi : 6 * k ≤ m + 6 := by dsimp [k]; omega
    have hjoint : ∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d₀ → ¬ (q + 1).Prime ∧ ¬ IsPrimePow q := by
      intro q hq_lo hq_hi
      have hqm : m ≤ q := hmk.trans hq_lo
      have hqd : q ≤ m + d := by dsimp [d]; omega
      exact ⟨hm_nopred q hqm hqd, fun hpp ↦ hnear ⟨q, hpp, hqm, hqd⟩⟩
    have h6k_pack : ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 ((6 * k) ^ 2 + c₀ * (6 * k)) ∧
        IsSidon (B : Set ℕ) ∧ B.card = 6 * k := by
      by_cases hsf : Squarefree k
      · have hj₁ : ∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d₁ → ¬ (q + 1).Prime ∧ ¬ IsPrimePow q :=
          fun q hlo hhi ↦ hjoint q hlo (hhi.trans (Nat.add_le_add_left (le_max_left d₁ d₂) _))
        exact OMA.R_Erdos30_erdos_30_variants_O_one_R2.fits_mono (h1 k hk1 hsf hj₁)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (6 * k) (le_max_left c₁ c₂)) _)
      · have hj₂ : ∀ q : ℕ, 6 * k ≤ q → q ≤ 6 * k + d₂ → ¬ (q + 1).Prime ∧ ¬ IsPrimePow q :=
          fun q hlo hhi ↦ hjoint q hlo (hhi.trans (Nat.add_le_add_left (le_max_right d₁ d₂) _))
        exact OMA.R_Erdos30_erdos_30_variants_O_one_R2.fits_mono (h2 k hk1 hsf hj₂)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (6 * k) (le_max_right c₁ c₂)) _)
    obtain ⟨B, hB_sub, hB_sid, hB_card⟩ := h6k_pack
    obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (hB_card ▸ hmk)
    have hN : (6 * k) ^ 2 + c₀ * (6 * k) ≤ m ^ 2 + c * m := by
      have hsq : (6 * k) ^ 2 ≤ (m + 6) ^ 2 := Nat.pow_le_pow_left hk_hi 2
      have hcm : c₀ * (6 * k) ≤ c₀ * (m + 6) := Nat.mul_le_mul_left c₀ hk_hi
      have hc_lo : 7 * c₀ + 48 ≤ c := le_max_left _ _
      have hmul_c : (7 * c₀ + 48) * m ≤ c * m := Nat.mul_le_mul_right m hc_lo
      nlinarith
    exact ⟨A, hAB.trans (hB_sub.trans (Finset.Icc_subset_Icc_right hN)),
      Set.IsSidon.subset hB_sid (fun _ hx ↦ hAB hx), hA_card⟩

end OMA.R_Erdos30_erdos_30_variants_O_one_R2_H1_R1
