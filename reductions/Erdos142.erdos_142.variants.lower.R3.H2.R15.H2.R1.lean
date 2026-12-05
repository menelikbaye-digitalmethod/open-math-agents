import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15
import Mathlib

/-!
# Color-folding, density boosting, and prime-field transfer for partial van der Waerden

The target `R15.H2` asks that for every `k ≥ 4`, every constant `C > 0`, and all sufficiently
large `N`, every `⌈C log N⌉₊`-coloring of a half-dense subset `A ⊆ [1, N]` contains a
monochromatic `k`-term arithmetic progression inside `A`.

This reduction splits `R15.H2` into two orthogonal components in `ZMod p` for prime `p`:

1. `H1` (exponential shift covering in `ZMod p`): for every `α > 0` and `δ > 0`, there is a
   constant `t > 0` such that any `α`-dense subset `E ⊆ ZMod p` admits `t` translates whose union
   covers at least `(1 - δ) * p` elements of `ZMod p`. (This is unconditionally true by greedy
   popular shifts.)
2. `H2` (single-constant, almost-full partial van der Waerden in `ZMod p`): there exist fixed
   constants `C > 0` and `δ ∈ (0, 1)` such that for every `k ≥ 4` and all sufficiently large
   primes `p`, every `⌈C log p⌉₊`-coloring of any `(1 - δ)`-dense subset `B ⊆ ZMod p` contains a
   nontrivial monochromatic `k`-term arithmetic progression inside `B`.

Proof of `main`. Given `k ≥ 4` and `C > 0`, unpack `(C₀, δ)` from `H2` and apply `H1` at density
`1 / 8` and error `δ` to obtain `t > 0` shifts. Set the bucket size `m = t * (⌈C / C₀⌉₊ + 1)`
and let `K = max 4 W(k; m)`, where the finitary van der Waerden bound `W(k; m)` is derived
directly from Mathlib's Hales-Jewett theorem. For large `N`, pick a Bertrand prime `p` with
`2N < p ≤ 4N` and embed `A ⊆ [1, N]` into `E ⊆ ZMod p` of density at least `1 / 8`. Boost `E` via
`H1` to a `(1 - δ)`-dense set `B ⊆ ZMod p` covered by `t` shifts of `E`, encode each `x ∈ B` by
its `(shift index, original color)` pair in `t * ⌈C log N⌉₊ ≤ m * ⌈C₀ log p⌉₊` colors, and fold
into `⌈C₀ log p⌉₊` macro-colors by dividing by `m`. Applying `H2` at length `K` yields a
macro-monochromatic `K`-AP in `B`; `W(k; m)` on the remainder modulo `m` extracts a `k`-AP with
constant shift index and constant color. Shifting back into `E` and lifting via Freiman
non-wraparound (`2N < p`) produces the required monochromatic `k`-AP in `A`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1

open Filter Finset

/-- Exponential shift covering in `ZMod p`: for every `α > 0` and `δ > 0`, a constant number
`t > 0` of translates of any `α`-dense subset `E ⊆ ZMod p` (`p` prime) covers a subset `B` of
size at least `(1 - δ) * p`. -/
def H1 : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → ∃ t : ℕ, 0 < t ∧
    ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p), α * (p : ℝ) ≤ (E.card : ℝ) →
      ∃ v : Fin t → ZMod p, ∃ B : Finset (ZMod p),
        (1 - δ) * (p : ℝ) ≤ (B.card : ℝ) ∧
        ∀ x ∈ B, ∃ j : Fin t, x - v j ∈ E

/-- Single-constant, almost-full partial van der Waerden in `ZMod p`: there exist fixed
`C > 0` and `δ ∈ (0, 1)` such that for every `k ≥ 4` and all sufficiently large primes `p`,
every `⌈C log p⌉₊`-coloring of a `(1 - δ)`-dense subset `B ⊆ ZMod p` contains a nontrivial
monochromatic `k`-term arithmetic progression inside `B`. -/
def H2 : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧
    ∀ k : ℕ, 4 ≤ k → ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ (c : ZMod p → Fin ⌈C * Real.log (p : ℝ)⌉₊) (B : Finset (ZMod p)),
        (1 - δ) * (p : ℝ) ≤ (B.card : ℝ) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
          a + (i : ZMod p) * d ∈ B ∧ c (a + (i : ZMod p) * d) = c a

/-- Finitary van der Waerden theorem derived from Mathlib's Hales-Jewett theorem. -/
lemma finitary_vdw (k m : ℕ) (hk : 1 ≤ k) :
    ∃ W : ℕ, 0 < W ∧ ∀ f : ℕ → Fin m,
      ∃ b s : ℕ, 0 < s ∧ b + (k - 1) * s < W ∧
        ∀ i < k, f (b + i * s) = f b := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin m)
  refine ⟨Fintype.card ι * (k - 1) + 1, Nat.succ_pos _, fun f => ?_⟩
  obtain ⟨l, col, hl⟩ := hι (fun v => f (∑ i : ι, (v i).val))
  let S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let s : ℕ := S.card
  let b : ℕ := ∑ i ∈ Sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hs_pos : 0 < s := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  have hsum : ∀ x : Fin k, ∑ i : ι, (l x i).val = b + x.val * s := by
    intro x
    rw [← Finset.sum_add_sum_compl S, add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.compl_filter, Finset.mem_filter] at hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi.2
      simp [Combinatorics.Line.coe_apply, ← hy]
    · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_filter] at hi
      simp [Combinatorics.Line.coe_apply, hi.2]
  have hbound : b + (k - 1) * s < Fintype.card ι * (k - 1) + 1 := by
    have h1 : b + (k - 1) * s = ∑ i : ι, (l ⟨k - 1, by omega⟩ i).val :=
      (hsum ⟨k - 1, by omega⟩).symm
    rw [h1]
    have h2 : ∑ i : ι, (l ⟨k - 1, by omega⟩ i).val ≤ ∑ _i : ι, (k - 1) :=
      Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (l ⟨k - 1, by omega⟩ i).isLt)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    omega
  refine ⟨b, s, hs_pos, hbound, fun i hi => ?_⟩
  have hfi : f (b + i * s) = col := by
    rw [← hsum ⟨i, hi⟩]
    exact hl ⟨i, hi⟩
  have hf0 : f b = col := by
    have h0 := hsum ⟨0, by omega⟩
    simp only [zero_mul, add_zero] at h0
    rw [← h0]
    exact hl ⟨0, by omega⟩
  rw [hfi, hf0]

/-- Ceiling color-budget comparison for color-folding from `t * ⌈C log N⌉₊` into `⌈C₀ log p⌉₊`. -/
lemma ceil_color_mul_le {C C₀ : ℝ} {t N p : ℕ}
    (hC : 0 < C) (hC₀ : 0 < C₀) (hN1 : 1 ≤ N) (hNp : N ≤ p) :
    t * ⌈C * Real.log (N : ℝ)⌉₊ ≤ (t * (⌈C / C₀⌉₊ + 1)) * ⌈C₀ * Real.log (p : ℝ)⌉₊ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNp)
  have h1 : C / C₀ ≤ (⌈C / C₀⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have h2 : C₀ * Real.log (N : ℝ) ≤ (⌈C₀ * Real.log (p : ℝ)⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_le hC₀.le).trans (Nat.le_ceil _)
  have hmul : C * Real.log (N : ℝ) ≤
      (((⌈C / C₀⌉₊ + 1) * ⌈C₀ * Real.log (p : ℝ)⌉₊ : ℕ) : ℝ) := by
    push_cast
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hcancel : (C / C₀) * (C₀ * Real.log (N : ℝ)) = C * Real.log (N : ℝ) := by
      field_simp
    linarith
  have hceil : ⌈C * Real.log (N : ℝ)⌉₊ ≤ (⌈C / C₀⌉₊ + 1) * ⌈C₀ * Real.log (p : ℝ)⌉₊ :=
    Nat.ceil_le.mpr hmul
  calc
    t * ⌈C * Real.log (N : ℝ)⌉₊
        ≤ t * ((⌈C / C₀⌉₊ + 1) * ⌈C₀ * Real.log (p : ℝ)⌉₊) := Nat.mul_le_mul_left t hceil
    _ = (t * (⌈C / C₀⌉₊ + 1)) * ⌈C₀ * Real.log (p : ℝ)⌉₊ := (Nat.mul_assoc _ _ _).symm

/-- Extract a fully monochromatic `k`-AP in `ZMod p` from a macro-monochromatic `K`-AP via `W(k; m)`. -/
lemma color_fold_extract {p k m t q K : ℕ} (hp : p.Prime) (hk : 4 ≤ k)
    (hm : 0 < m) (hq : 0 < q) (hKp : K < p)
    (hvdw : ∀ f : ℕ → Fin m, ∃ b s : ℕ, 0 < s ∧ b + (k - 1) * s < K ∧
      ∀ i < k, f (b + i * s) = f b)
    (B : Finset (ZMod p)) (j_of : ZMod p → Fin t) (col_of : ZMod p → Fin q)
    (a₀ d₀ : ZMod p) (hd₀ : d₀ ≠ 0)
    (hB : ∀ i < K, a₀ + (i : ZMod p) * d₀ ∈ B)
    (hmacro : ∀ i < K,
      ((j_of (a₀ + (i : ZMod p) * d₀)).val * q + (col_of (a₀ + (i : ZMod p) * d₀)).val) / m =
      ((j_of a₀).val * q + (col_of a₀).val) / m) :
    ∃ a₁ d₁ : ZMod p, d₁ ≠ 0 ∧ ∀ i < k,
      a₁ + (i : ZMod p) * d₁ ∈ B ∧
      j_of (a₁ + (i : ZMod p) * d₁) = j_of a₁ ∧
      col_of (a₁ + (i : ZMod p) * d₁) = col_of a₁ := by
  let code : ZMod p → ℕ := fun x => (j_of x).val * q + (col_of x).val
  obtain ⟨b, s, hs_pos, hbs_lt, hmono⟩ :=
    hvdw (fun i => ⟨code (a₀ + (i : ZMod p) * d₀) % m, Nat.mod_lt _ hm⟩)
  have : Fact p.Prime := ⟨hp⟩
  have hs_lt_K : s < K := by
    have h1 : s ≤ (k - 1) * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have hs_ne : (s : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp hzero
    have hle : p ≤ s := Nat.le_of_dvd hs_pos hdvd
    omega
  refine ⟨a₀ + (b : ZMod p) * d₀, (s : ZMod p) * d₀, mul_ne_zero hs_ne hd₀, fun i hi => ?_⟩
  have hidx_lt : b + i * s < K := by
    have h1 : i * s ≤ (k - 1) * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hb_lt : b < K := by omega
  have hpt : a₀ + (b : ZMod p) * d₀ + (i : ZMod p) * ((s : ZMod p) * d₀) =
      a₀ + ((b + i * s : ℕ) : ZMod p) * d₀ := by
    push_cast
    ring
  have hdiv : code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀) / m =
      code (a₀ + (b : ZMod p) * d₀) / m :=
    (hmacro (b + i * s) hidx_lt).trans (hmacro b hb_lt).symm
  have hmod : code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀) % m =
      code (a₀ + (b : ZMod p) * d₀) % m :=
    congrArg Fin.val (hmono i hi)
  have hcode : code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀) =
      code (a₀ + (b : ZMod p) * d₀) := by
    rw [← Nat.div_add_mod (code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀)) m,
        ← Nat.div_add_mod (code (a₀ + (b : ZMod p) * d₀)) m, hdiv, hmod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpt]
    exact hB (b + i * s) hidx_lt
  · rw [hpt]
    apply Fin.ext
    have hq1 : code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀) / q =
        (j_of (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀)).val := by
      dsimp only [code]
      rw [add_comm, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt (col_of _).isLt, zero_add]
    have hq2 : code (a₀ + (b : ZMod p) * d₀) / q =
        (j_of (a₀ + (b : ZMod p) * d₀)).val := by
      dsimp only [code]
      rw [add_comm, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt (col_of _).isLt, zero_add]
    rw [← hq1, ← hq2, hcode]
  · rw [hpt]
    apply Fin.ext
    have hr1 : code (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀) % q =
        (col_of (a₀ + ((b + i * s : ℕ) : ZMod p) * d₀)).val := by
      dsimp only [code]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (col_of _).isLt]
    have hr2 : code (a₀ + (b : ZMod p) * d₀) % q =
        (col_of (a₀ + (b : ZMod p) * d₀)).val := by
      dsimp only [code]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (col_of _).isLt]
    rw [← hr1, ← hr2, hcode]

/-- Lift a monochromatic `k`-AP from the image of `A ⊆ Icc 1 N` in `ZMod p` (`2N < p`) back to `ℕ`. -/
lemma freiman_lift_mono_ap {p N k : ℕ} {α : Type*} (hk : 3 ≤ k) (hp2N : 2 * N < p)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (c : ℕ → α)
    (a₂ d₁ : ZMod p) (hd₁ : d₁ ≠ 0)
    (hE : ∀ i < k, a₂ + (i : ZMod p) * d₁ ∈ A.image (Nat.cast : ℕ → ZMod p))
    (hc : ∀ i < k, c (a₂ + (i : ZMod p) * d₁).val = c a₂.val) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ c (a + i * d) = c a := by
  let y : ℕ → ℕ := fun i => (a₂ + (i : ZMod p) * d₁).val
  have hy_props : ∀ i < k, y i ∈ A ∧ y i ≤ N ∧ (y i : ZMod p) = a₂ + (i : ZMod p) * d₁ := by
    intro i hi
    obtain ⟨x, hxA, hxEq⟩ := Finset.mem_image.mp (hE i hi)
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hA hxA)).2
    have hval : y i = x := by
      dsimp only [y]
      rw [← hxEq]
      exact ZMod.val_natCast_of_lt (by omega)
    exact ⟨hval ▸ hxA, hval ▸ hxN, hval ▸ hxEq⟩
  have hy_c : ∀ i < k, c (y i) = c (y 0) := by
    intro i hi
    simpa [y] using hc i hi
  have hy_ne : y 0 ≠ y 1 := by
    intro heq
    have h0 := (hy_props 0 (by omega)).2.2
    have h1 := (hy_props 1 (by omega)).2.2
    have hcast : (y 0 : ZMod p) = (y 1 : ZMod p) := congrArg Nat.cast heq
    rw [h0, h1] at hcast
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hcast
    exact hd₁ (by linear_combination -hcast)
  have hy_step : ∀ i, i + 2 < k → y (i + 2) + y i = 2 * y (i + 1) := by
    intro i hi
    have h0 := (hy_props i (by omega)).2.2
    have h1 := (hy_props (i + 1) (by omega)).2.2
    have h2 := (hy_props (i + 2) hi).2.2
    have hmod : ((y (i + 2) + y i : ℕ) : ZMod p) = ((2 * y (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [h0, h1, h2]
      push_cast
      ring
    have hle0 : y i ≤ N := (hy_props i (by omega)).2.1
    have hle1 : y (i + 1) ≤ N := (hy_props (i + 1) (by omega)).2.1
    have hle2 : y (i + 2) ≤ N := (hy_props (i + 2) hi).2.1
    have hv := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  rcases Nat.lt_or_gt_of_ne hy_ne with hlt | hgt
  · let d : ℕ := y 1 - y 0
    have hd_pos : 0 < d := by omega
    have hy_asc : ∀ i < k, y i = y 0 + i * d := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hst := hy_step m hn
          have hmul : (m + 2) * d = m * d + 2 * d := by ring
          have hmul1 : (m + 1) * d = m * d + d := by ring
          omega
    refine ⟨y 0, d, hd_pos, fun i hi => ?_⟩
    rw [← hy_asc i hi]
    exact ⟨(hy_props i hi).1, hy_c i hi⟩
  · let d : ℕ := y 0 - y 1
    have hd_pos : 0 < d := by omega
    have hy_desc : ∀ i < k, y i + i * d = y 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hst := hy_step m hn
          have hmul : (m + 2) * d = m * d + 2 * d := by ring
          have hmul1 : (m + 1) * d = m * d + d := by ring
          omega
    refine ⟨y (k - 1), d, hd_pos, fun j hj => ?_⟩
    have hidx : k - 1 - j < k := by omega
    have heq : y (k - 1) + j * d = y (k - 1 - j) := by
      have h1 := hy_desc (k - 1) (by omega)
      have h2 := hy_desc (k - 1 - j) hidx
      have hsum_d : (k - 1 - j) * d + j * d = (k - 1) * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq]
    refine ⟨(hy_props (k - 1 - j) hidx).1, ?_⟩
    rw [hy_c (k - 1 - j) hidx, hy_c (k - 1) (by omega)]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15.H2 := by
  intro hH1 hH2 k hk C hC
  obtain ⟨C₀, δ, hC₀, hδ0, hδ1, hH2'⟩ := hH2
  obtain ⟨t, ht, hH1'⟩ := hH1 (1 / 8) δ (by norm_num) hδ0
  let m : ℕ := t * (⌈C / C₀⌉₊ + 1)
  have hm : 0 < m := Nat.mul_pos ht (Nat.succ_pos _)
  obtain ⟨W, hW, hvdw_W⟩ := finitary_vdw k m (by omega)
  let K : ℕ := max 4 W
  have hK4 : 4 ≤ K := le_max_left 4 W
  have hvdw_K : ∀ f : ℕ → Fin m, ∃ b s : ℕ, 0 < s ∧ b + (k - 1) * s < K ∧
      ∀ i < k, f (b + i * s) = f b := by
    intro f
    obtain ⟨b, s, hs, hlt, hmono⟩ := hvdw_W f
    exact ⟨b, s, hs, lt_of_lt_of_le hlt (le_max_right 4 W), hmono⟩
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp (hH2' K hK4)
  refine Filter.eventually_atTop.mpr ⟨max (max P₀ K) 2, fun N hN c A hA hcard => ?_⟩
  have hN_P₀ : P₀ ≤ N := le_trans (le_max_left P₀ K) (le_trans (le_max_left _ 2) hN)
  have hN_K : K ≤ N := le_trans (le_max_right P₀ K) (le_trans (le_max_left _ 2) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ 2) hN
  obtain ⟨p, hp, h2Np, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hKp : K < p := by omega
  have hP₀p : P₀ ≤ p := by omega
  let E : Finset (ZMod p) := A.image (Nat.cast : ℕ → ZMod p)
  have hEcard : E.card = A.card := by
    refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hA hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hA hy)).2
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hEdens : (1 / 8 : ℝ) * (p : ℝ) ≤ (E.card : ℝ) := by
    have hnat : p ≤ 8 * E.card := by omega
    have hreal : (p : ℝ) ≤ 8 * (E.card : ℝ) := by exact_mod_cast hnat
    linarith
  obtain ⟨v, B, hBdens, hBcov⟩ := hH1' p hp E hEdens
  classical
  let q : ℕ := ⌈C * Real.log (N : ℝ)⌉₊
  let q₀ : ℕ := ⌈C₀ * Real.log (p : ℝ)⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr
    (mul_pos hC (Real.log_pos (by exact_mod_cast (show 1 < N by omega))))
  let j_of : ZMod p → Fin t := fun x =>
    if hx : x ∈ B then (hBcov x hx).choose else ⟨0, ht⟩
  have hj_of : ∀ x ∈ B, x - v (j_of x) ∈ E := by
    intro x hx
    simp only [j_of, dif_pos hx]
    exact (hBcov x hx).choose_spec
  let col_of : ZMod p → Fin q := fun x => c (x - v (j_of x)).val
  have hbudget : t * q ≤ m * q₀ := ceil_color_mul_le hC hC₀ (by omega) hNp
  let c_macro : ZMod p → Fin q₀ := fun x =>
    ⟨((j_of x).val * q + (col_of x).val) / m, by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm q₀ m]
      have h1 : (j_of x).val * q + (col_of x).val < ((j_of x).val + 1) * q := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left (col_of x).isLt _
      have h2 : ((j_of x).val + 1) * q ≤ t * q :=
        Nat.mul_le_mul_right q (j_of x).isLt
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hbudget⟩
  obtain ⟨a₀, d₀, hd₀, hAP₀⟩ := hP₀ p hP₀p hp c_macro B hBdens
  have hB₀ : ∀ i < K, a₀ + (i : ZMod p) * d₀ ∈ B := fun i hi => (hAP₀ i hi).1
  have hmacro₀ : ∀ i < K,
      ((j_of (a₀ + (i : ZMod p) * d₀)).val * q +
        (col_of (a₀ + (i : ZMod p) * d₀)).val) / m =
      ((j_of a₀).val * q + (col_of a₀).val) / m := by
    intro i hi
    exact congrArg Fin.val (hAP₀ i hi).2
  obtain ⟨a₁, d₁, hd₁, hAP₁⟩ :=
    color_fold_extract hp hk hm hq hKp hvdw_K B j_of col_of a₀ d₀ hd₀ hB₀ hmacro₀
  let a₂ : ZMod p := a₁ - v (j_of a₁)
  have hshift : ∀ i < k,
      a₂ + (i : ZMod p) * d₁ =
      (a₁ + (i : ZMod p) * d₁) - v (j_of (a₁ + (i : ZMod p) * d₁)) := by
    intro i hi
    rw [(hAP₁ i hi).2.1]
    dsimp only [a₂]
    ring
  refine freiman_lift_mono_ap (by omega) h2Np A hA c a₂ d₁ hd₁ (fun i hi => ?_) (fun i hi => ?_)
  · rw [hshift i hi]
    exact hj_of _ (hAP₁ i hi).1
  · rw [hshift i hi]
    exact (hAP₁ i hi).2.2

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1
