import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1
import Mathlib

/-!
# Regularity normal form: extremal sets free of density increments on long progressions

`R1.H2` asks, for every `k ≥ 4`, for the bound `r_k(N) ≤ N / (log N) ^ (1 + ε)` at every large
`N`. This reduction removes local obstructions first, as in the opening step of Roth-type
density increment arguments, and leaves as the open part the same bound for *regular* sets.

Call `T ⊆ [1, N]` regular (with parameter `Q`) if it is at most twice as dense as on average on
every progression `P = {a + i q : i < M} ⊆ [1, N]` with difference `1 ≤ q ≤ Q` and length
`M ≥ N / Q`, that is `N * |T ∩ P| ≤ 2 M |T|`.

* `H1` (regularization). Given a `k`-AP-free `S ⊆ [1, N]`, if `S` is not regular, there is a
  progression `P` on which `S` is more than twice as dense as on average. Pulling `S` back
  along `i ↦ a + i q` gives a `k`-AP-free subset of `[1, M]` with at least twice the density,
  and `M < N / 2`. Iterating (strong induction on `N`) produces after `s` steps a regular
  `k`-AP-free `T ⊆ [1, N']` with `N ≤ Q ^ s N'` and density at least `2 ^ s` times that of `S`.
  Here `Q = 0` makes regularity vacuous, and the statement holds for every `k`.
* `H2` (scale bookkeeping). If `2 ^ s ≤ (log N) ^ 2` and `N ≤ ⌊log N⌋ ^ s N'`, then
  `log N' ≥ (log N) / 2` for large `N`: the iteration loses only a factor
  `(log N) ^ (O (log log N))` in the scale.
* `H3` (open core). The power saving for regular `k`-AP-free sets with `Q = ⌊log N⌋`.

`main`: let `S` be an extremal set at `N` and `Q = ⌊log N⌋`. If `|S| ≤ N / (log N) ^ (1 + ε')`
we are done. Otherwise the density increment `2 ^ s ≤ N / |S|` forces `2 ^ s ≤ (log N) ^ 2`, so
by `H2` the final scale satisfies `log N' ≥ (log N) / 2`. Since `⌊log N'⌋ ≤ Q`, the set `T` is
regular in the sense of `H3` at `N'`, hence `|T| ≤ N' / (log N') ^ (1 + ε)` and
`|S| ≤ |T| N / (2 ^ s N') ≤ 2 ^ (1 + ε) N / (log N) ^ (1 + ε) ≤ N / (log N) ^ (1 + ε')` with
`ε' = min ε 1 / 2`.

`H3` follows from `R1.H2` (it only adds a hypothesis), so with `H1` and `H2` it is an
equivalent reformulation of the node, restricted to sets without local obstructions. The two
helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`lower.R3`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21

open Erdos142 Filter Real

/-- Regularization: every `k`-AP-free set in `[1, N]` yields, after `s` density increments on
progressions of difference at most `Q`, a regular `k`-AP-free set in `[1, N']`. -/
def H1 : Prop :=
  ∀ (k Q N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ (s N' : ℕ) (T : Finset ℕ), N' ≤ N ∧ T ⊆ Finset.Icc 1 N' ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) ∧
      N ≤ Q ^ s * N' ∧ 2 ^ s * S.card * N' ≤ T.card * N ∧
      ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N' ≤ Q * M →
        (∀ i < M, a + i * q ∈ Finset.Icc 1 N') →
        N' * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card

/-- Scale bookkeeping: `s` increments with `2 ^ s ≤ (log N) ^ 2`, each losing a factor
`⌊log N⌋` in scale, keep the logarithm of the scale above half of `log N`. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s N' : ℕ, (2 : ℝ) ^ s ≤ log (N : ℝ) ^ 2 →
    (N : ℝ) ≤ (⌊log (N : ℝ)⌋₊ : ℝ) ^ s * (N' : ℝ) → log (N : ℝ) ≤ 2 * log (N' : ℝ)

/-- The open core: the logarithmic power saving for regular `k`-AP-free sets. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ T : Finset ℕ,
    T ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
    (∀ a q M : ℕ, 1 ≤ q → q ≤ ⌊log (N : ℝ)⌋₊ → N ≤ ⌊log (N : ℝ)⌋₊ * M →
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card) →
    (T.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

/-- The final chain of real inequalities of `main`. -/
lemma final_chain {ε ε' L LN' n nS nT n' : ℝ} (hL : 1 ≤ L) (hε' : 0 < ε') (hεε : ε' ≤ ε / 2)
    (h2 : (2 : ℝ) ^ (1 + ε) ≤ L ^ (ε - ε')) (hLN' : L ≤ 2 * LN') (hn' : 0 < n')
    (hS0 : 0 ≤ nS) (hcross : nS * n' ≤ nT * n) (hn : 0 ≤ n)
    (hT : nT ≤ n' / LN' ^ (1 + ε)) :
    nS ≤ n / L ^ (1 + ε') := by
  have hL0 : 0 < L := by linarith
  have hLN0 : 0 < LN' := by linarith
  have hA : 0 < LN' ^ (1 + ε) := rpow_pos_of_pos hLN0 _
  have hB : 0 < L ^ (1 + ε') := rpow_pos_of_pos hL0 _
  have hhalf : (L / 2) ^ (1 + ε) ≤ LN' ^ (1 + ε) :=
    rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hdiv : (L / 2) ^ (1 + ε) = L ^ (1 + ε) / 2 ^ (1 + ε) :=
    div_rpow hL0.le (by norm_num) _
  have hsplit : L ^ (1 + ε) = L ^ (1 + ε') * L ^ (ε - ε') := by
    rw [← rpow_add hL0]
    congr 1
    ring
  have h2pos : (0 : ℝ) < 2 ^ (1 + ε) := rpow_pos_of_pos (by norm_num) _
  have hBA : L ^ (1 + ε') ≤ LN' ^ (1 + ε) := by
    have h1 : L ^ (1 + ε') * 2 ^ (1 + ε) ≤ L ^ (1 + ε) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left h2 hB.le
    have h3 : L ^ (1 + ε') ≤ (L / 2) ^ (1 + ε) := by
      rw [hdiv, le_div_iff₀ h2pos]
      exact h1
    exact h3.trans hhalf
  have hTA : nT * LN' ^ (1 + ε) ≤ n' := (le_div_iff₀ hA).mp hT
  have hSA : nS * LN' ^ (1 + ε) ≤ n := by
    have hmul : nS * LN' ^ (1 + ε) * n' ≤ n * n' := by
      calc nS * LN' ^ (1 + ε) * n' = (nS * n') * LN' ^ (1 + ε) := by ring
        _ ≤ (nT * n) * LN' ^ (1 + ε) := mul_le_mul_of_nonneg_right hcross hA.le
        _ = (nT * LN' ^ (1 + ε)) * n := by ring
        _ ≤ n' * n := mul_le_mul_of_nonneg_right hTA hn
        _ = n * n' := by ring
    exact le_of_mul_le_mul_right hmul hn'
  rw [le_div_iff₀ hB]
  calc nS * L ^ (1 + ε') ≤ nS * LN' ^ (1 + ε) := mul_le_mul_of_nonneg_left hBA hS0
    _ ≤ n := hSA

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1.H2 := by
  intro hReg hScale hCore k hk
  obtain ⟨ε, hε, hev⟩ := hCore k hk
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  set ε' : ℝ := min ε 1 / 2 with hε'def
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    exact half_pos (lt_min hε one_pos)
  have hε'le : ε' ≤ ε / 2 := by
    rw [hε'def]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := by
    rw [hε'def]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (ε - ε')) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hLog
  refine ⟨ε', hε'pos, ?_⟩
  filter_upwards [hScale, eventually_ge_atTop 1, hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (2 * log ((max N0 1 : ℕ) : ℝ)),
    hPow.eventually_ge_atTop ((2 : ℝ) ^ (1 + ε))] with N hH2 hN1 hL1 hLN0 h2
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer hk1 N
  have hSfree' := (apFree_iff hk1).mp hSfree
  obtain ⟨s, N', T, hN'N, hT, hTfree, hscale, hdens, hreg⟩ :=
    hReg k ⌊log (N : ℝ)⌋₊ N S hS
      (fun ⟨a, d, hd, h⟩ => hSfree' ⟨a, d, hd, fun i hi => Finset.mem_coe.mpr (h i hi)⟩)
  rw [hScard]
  set L := log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hB : 0 < L ^ (1 + ε') := rpow_pos_of_pos hL0 _
  by_cases hcase : (S.card : ℝ) ≤ (N : ℝ) / L ^ (1 + ε')
  · exact hcase
  rw [not_le] at hcase
  have hN'pos : 0 < N' := by
    rcases Nat.eq_zero_or_pos N' with h | h
    · rw [h, mul_zero] at hscale
      omega
    · exact h
  have hTcard : T.card ≤ N' := by
    simpa using Finset.card_le_card hT
  have h2sN : 2 ^ s * S.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hN'pos
    calc 2 ^ s * S.card * N' ≤ T.card * N := hdens
      _ ≤ N' * N := Nat.mul_le_mul_right _ hTcard
      _ = N * N' := by ring
  have h2sR : (2 : ℝ) ^ s * (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2sN
  have hcase' : (N : ℝ) < (S.card : ℝ) * L ^ (1 + ε') := (div_lt_iff₀ hB).mp hcase
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    by_contra! h
    have h0 : (S.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hcase'
    linarith
  have h2s : (2 : ℝ) ^ s ≤ L ^ 2 := by
    have hlt : (2 : ℝ) ^ s < L ^ (1 + ε') := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h hSpos.le
      nlinarith
    have hle : L ^ (1 + ε') ≤ L ^ ((2 : ℕ) : ℝ) :=
      rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
    rw [rpow_natCast] at hle
    exact hlt.le.trans hle
  have hscaleR : (N : ℝ) ≤ (⌊L⌋₊ : ℝ) ^ s * (N' : ℝ) := by exact_mod_cast hscale
  have hLN' : L ≤ 2 * log (N' : ℝ) := hH2 s N' h2s hscaleR
  have hN'0 : N0 ≤ N' := by
    have hm : 0 < max N0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hlog : log ((max N0 1 : ℕ) : ℝ) ≤ log (N' : ℝ) := by linarith
    have hc : ((max N0 1 : ℕ) : ℝ) ≤ (N' : ℝ) :=
      (log_le_log_iff (by exact_mod_cast hm) (by exact_mod_cast hN'pos)).mp hlog
    have hc' : max N0 1 ≤ N' := by exact_mod_cast hc
    exact (le_max_left _ _).trans hc'
  have hfloor : ⌊log (N' : ℝ)⌋₊ ≤ ⌊L⌋₊ := by
    apply Nat.floor_le_floor
    apply log_le_log (by exact_mod_cast hN'pos)
    exact_mod_cast hN'N
  have hTbound := hN0 N' hN'0 T hT hTfree (fun a q M hq1 hqQ hNM hP =>
    hreg a q M hq1 (hqQ.trans hfloor) (hNM.trans (Nat.mul_le_mul_right _ hfloor)) hP)
  have hcross : (S.card : ℝ) * (N' : ℝ) ≤ (T.card : ℝ) * (N : ℝ) := by
    have h1 : S.card * N' ≤ 2 ^ s * S.card * N' := by
      calc S.card * N' = 1 * S.card * N' := by ring
        _ ≤ 2 ^ s * S.card * N' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
    exact_mod_cast h1.trans hdens
  exact final_chain hL1 hε'pos hε'le h2 hLN' (by exact_mod_cast hN'pos) (Nat.cast_nonneg _)
    hcross (Nat.cast_nonneg _) hTbound

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21
