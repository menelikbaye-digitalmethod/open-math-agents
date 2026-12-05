import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1

-- Credit: @Oceanswave

/-!
Proves `Erdos89.erdos_89.R3.H2.R1.H1`: constructs an `n`-point configuration in `ℝ²` to show
nonemptiness of the defining `sInf` set, proves `minimalDistinctDistances ℝ²` is monotone via
`Finset.exists_subset_card_eq`, and lifts the dyadic bound at `2 ^ (Nat.log 2 n)` to all
`n ≥ max (2 ^ k₀) 1` with constant `2 * C`.
-/

open scoped EuclideanGeometry

private lemma exists_finset_card_R2 (n : ℕ) : ∃ P : Finset ℝ², P.card = n := by
  let f : ℕ → ℝ² := fun i =>
    WithLp.toLp 2 (fun j : Fin 2 => match j with
      | ⟨0, _⟩ => (i : ℝ)
      | ⟨1, _⟩ => 0)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h0 : (a : ℝ) = (b : ℝ) := congrArg (fun x : ℝ² => x 0) hab
    exact Nat.cast_injective h0
  refine ⟨(Finset.range n).map ⟨f, hf_inj⟩, ?_⟩
  rw [Finset.card_map, Finset.card_range]

private lemma distinctDistances_mono {Q P : Finset ℝ²} (hQP : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P := by
  apply Finset.card_le_card
  apply Finset.image_subset_image
  rintro ⟨a, b⟩ hab
  simp only [Finset.mem_offDiag] at hab ⊢
  exact ⟨hQP hab.1, hQP hab.2.1, hab.2.2⟩

private lemma minimalDistinctDistances_mono {m n : ℕ} (hmn : m ≤ n) :
    minimalDistinctDistances ℝ² m ≤ minimalDistinctDistances ℝ² n := by
  obtain ⟨P₀, hP₀⟩ := exists_finset_card_R2 n
  have hne : {d : ℕ | ∃ P : Finset ℝ², P.card = n ∧ distinctDistances P = d}.Nonempty :=
    ⟨distinctDistances P₀, P₀, hP₀, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨P, hPcard, hPdist⟩ := hmem
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hPcard ▸ hmn)
  have hQmem : distinctDistances Q ∈
      {d : ℕ | ∃ R : Finset ℝ², R.card = m ∧ distinctDistances R = d} :=
    ⟨Q, hQcard, rfl⟩
  calc minimalDistinctDistances ℝ² m
      ≤ distinctDistances Q := Nat.sInf_le hQmem
    _ ≤ distinctDistances P := distinctDistances_mono hQP
    _ = minimalDistinctDistances ℝ² n := hPdist

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R1.H1 := by
  rintro ⟨C, k₀, hdyad⟩
  refine ⟨2 * C, max (2 ^ k₀) 1, fun n hn => ?_⟩
  have hn_pow : 2 ^ k₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ne0 : n ≠ 0 := by
    have := le_trans (le_max_right (2 ^ k₀) 1) hn
    omega
  set k : ℕ := Nat.log 2 n
  have hk₀ : k₀ ≤ k := Nat.le_log_of_pow_le (by decide) hn_pow
  have hpow_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_ne0
  have hlt_succ : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_le : n ≤ 2 * 2 ^ k := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hmono : minimalDistinctDistances ℝ² (2 ^ k) ≤ minimalDistinctDistances ℝ² n :=
    minimalDistinctDistances_mono hpow_le
  have hbase := hdyad k hk₀
  have hsq_n : n ^ 2 ≤ 4 * (2 ^ k) ^ 2 := by
    calc n ^ 2 ≤ (2 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left hn_le 2
      _ = 4 * (2 ^ k) ^ 2 := by ring
  have hsq_g : minimalDistinctDistances ℝ² (2 ^ k) ^ 2 ≤ minimalDistinctDistances ℝ² n ^ 2 :=
    Nat.pow_le_pow_left hmono 2
  calc n ^ 2 ≤ 4 * (2 ^ k) ^ 2 := hsq_n
    _ ≤ 4 * (C ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k) :=
        Nat.mul_le_mul_left 4 hbase
    _ = (2 * C) ^ 2 * minimalDistinctDistances ℝ² (2 ^ k) ^ 2 * k := by ring
    _ ≤ (2 * C) ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * k := by
        exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left ((2 * C) ^ 2) hsq_g)
