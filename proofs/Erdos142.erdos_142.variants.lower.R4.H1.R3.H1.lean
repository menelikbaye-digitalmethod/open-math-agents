import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3
import Mathlib

/-!
# Step: a colouring of `{1, …, N}` with at most `4 N log N / r k N` colours and no monochromatic `k`-term progression

For `k ≥ 3` and `N ≥ 3` there are `q` and `c : ℕ → Fin q` with `q · r k N ≤ 4 N log N` such that every colour
class `{x ∈ {1, …, N} | c x = j}` is `k`-AP-free (`col_class`); the statement is this fact in the form asked for.

Proof. Take a `k`-AP-free `S ⊆ {1, …, N}` with `|S| = r k N ≥ 1` (`exists_card_eq_r`, `one_le_r`). The
covering lemma `cov_col` (greedy choice of translates in `ZMod N`: some translate of `S` covers at least the
share `|S| / N` of what is still uncovered, so `q ≤ 4 N log N / |S|` translates cover everything) gives
shifts `t : Fin q → ℕ` and a colouring `c` with `x + N = b + t (c x)` for some `b ∈ S`, for each
`x ∈ {1, …, N}`. A colour class is then a subset of a translate of `S`, and a translate of a `k`-AP-free set is
`k`-AP-free (`free_of_shift'`). A monochromatic progression `a, a + d, …, a + (k - 1) d` inside `{1, …, N}`
would lie in one class (`no_mono`).
-/

namespace E142Cov

open Finset

section Cyclic

variable {N : ℕ} [NeZero N]

/-- The points of `ZMod N` not covered by the translates `A + t i`. -/
def unc (A : Finset (ZMod N)) {q : ℕ} (t : Fin q → ZMod N) : Finset (ZMod N) :=
  univ.filter (fun x => ∀ i, x - t i ∉ A)

/-- Some translate `A + s` covers at least the share `|A| / N` of a set `U`. -/
lemma pigeon (A U : Finset (ZMod N)) :
    ∃ s : ZMod N, A.card * U.card ≤ N * (U.filter (fun x => x - s ∈ A)).card := by
  have hsum : ∑ s : ZMod N, (U.filter (fun x => x - s ∈ A)).card = A.card * U.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ x ∈ U, (∑ s : ZMod N, if x - s ∈ A then 1 else 0) = A.card := by
      intro x _
      rw [← Finset.card_filter]
      have e : (univ.filter (fun s : ZMod N => x - s ∈ A)) = A.image (fun a => x - a) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro h
          exact ⟨x - s, h, by ring⟩
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
      rw [e, Finset.card_image_of_injective _ sub_right_injective]
    rw [Finset.sum_congr rfl h]
    simp [mul_comm]
  by_contra! h
  have h2 : ∑ s : ZMod N, N * (U.filter (fun x => x - s ∈ A)).card <
      ∑ _s : ZMod N, A.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  rw [← Finset.mul_sum, hsum] at h2
  simp [ZMod.card] at h2

/-- Greedy covering: `q` translates of `A` leave at most `N (1 - |A|/N)^q` points uncovered. -/
lemma greedy (A : Finset (ZMod N)) : ∀ q : ℕ, ∃ t : Fin q → ZMod N,
    ((unc A t).card : ℝ) ≤ N * (1 - (A.card : ℝ) / N) ^ q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have h0 : 0 ≤ 1 - (A.card : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  intro q
  induction q with
  | zero =>
    refine ⟨fun i => i.elim0, ?_⟩
    rw [pow_zero, mul_one]
    have h := Finset.card_le_univ (unc A (fun i : Fin 0 => i.elim0))
    rw [ZMod.card] at h
    exact_mod_cast h
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pigeon A (unc A t)
    refine ⟨Fin.cons s t, ?_⟩
    have hU : unc A (Fin.cons s t : Fin (q + 1) → ZMod N) =
        (unc A t).filter (fun x => ¬ x - s ∈ A) := by
      ext x
      simp only [unc, mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (s := unc A t) (fun x => x - s ∈ A)
    rw [hU]
    have hs' : (A.card : ℝ) * (unc A t).card ≤
        N * ((unc A t).filter (fun x => x - s ∈ A)).card := by exact_mod_cast hs
    have hsp : (((unc A t).filter (fun x => x - s ∈ A)).card : ℝ) +
        ((unc A t).filter (fun x => ¬ x - s ∈ A)).card = (unc A t).card := by
      exact_mod_cast hsplit
    have h1 : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card ≤
        (N - A.card) * (unc A t).card := by
      have e : (N : ℝ) * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          N * (unc A t).card - N * ((unc A t).filter (fun x => x - s ∈ A)).card := by
        rw [← hsp]
        ring
      rw [e]
      linarith
    have h2 : (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ) ≤
        (1 - (A.card : ℝ) / N) * (unc A t).card := by
      rw [← sub_nonneg]
      have e : (1 - (A.card : ℝ) / N) * (unc A t).card -
          ((unc A t).filter (fun x => ¬ x - s ∈ A)).card =
          ((N - A.card) * (unc A t).card -
            N * ((unc A t).filter (fun x => ¬ x - s ∈ A)).card) / N := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) hN.le
    calc (((unc A t).filter (fun x => ¬ x - s ∈ A)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / N) * (unc A t).card := h2
      _ ≤ (1 - (A.card : ℝ) / N) * (N * (1 - (A.card : ℝ) / N) ^ q) :=
          mul_le_mul_of_nonneg_left ht h0
      _ = N * (1 - (A.card : ℝ) / N) ^ (q + 1) := by ring

end Cyclic

/-- Residues: the cast `ℕ → ZMod N` is injective on `{1, …, N}`. -/
lemma cast_injOn (N : ℕ) : Set.InjOn (fun a : ℕ => (a : ZMod N)) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_Icc.1 (Finset.mem_coe.1 hb)
  have hmod : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).1 hab
  rcases le_total a b with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- With `q m > N log N` the greedy bound is below one. -/
lemma decay_lt {N m : ℝ} (q : ℕ) (hN : 0 < N) (hm : m ≤ N) (hq : N * Real.log N < q * m) :
    N * (1 - m / N) ^ q < 1 := by
  have h0 : 0 ≤ 1 - m / N := by
    rw [sub_nonneg, div_le_one hN]
    exact hm
  have h1 : (1 - m / N) ^ q ≤ Real.exp (-(m / N)) ^ q :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) q
  have h2 : Real.exp (-(m / N)) ^ q = Real.exp (q * (-(m / N))) := (Real.exp_nat_mul _ q).symm
  have h3 : (q : ℝ) * (-(m / N)) < -Real.log N := by
    have h : Real.log N < q * m / N := by
      rw [lt_div_iff₀ hN]
      linarith
    have e : (q : ℝ) * (-(m / N)) = -(q * m / N) := by ring
    rw [e]
    linarith
  have h4 : Real.exp (q * (-(m / N))) < Real.exp (-Real.log N) := Real.exp_lt_exp.2 h3
  have h5 : Real.exp (-Real.log N) = N⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have h6 : (1 - m / N) ^ q < N⁻¹ := by
    rw [← h5]
    exact lt_of_le_of_lt (h1.trans_eq h2) h4
  calc N * (1 - m / N) ^ q < N * N⁻¹ := mul_lt_mul_of_pos_left h6 hN
    _ = 1 := mul_inv_cancel₀ hN.ne'

/-- A number `q₀` of cyclic translates that suffices: `N log N < q₀ |A| ≤ N log N + |A|`. -/
lemma q0_spec (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hne : A.Nonempty) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ (N : ℝ) * Real.log N < q₀ * A.card ∧
      (q₀ : ℝ) * A.card ≤ N * Real.log N + A.card := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hx0 : 0 ≤ (N : ℝ) * Real.log N / A.card :=
    div_nonneg (mul_nonneg (by linarith) hL) (by linarith)
  have e : ((N : ℝ) * Real.log N / A.card) * A.card = N * Real.log N := by
    field_simp
  refine ⟨⌊(N : ℝ) * Real.log N / A.card⌋₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one ((N : ℝ) * Real.log N / A.card)
    have h' := (div_lt_iff₀ (by linarith : (0 : ℝ) < A.card)).1 h
    push_cast
    exact h'
  · have h := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) (by linarith : (0 : ℝ) ≤ A.card)
    push_cast
    linarith

/-- Normal form of a full cover: if `N log N < q₀ |A|` there are shifts `τ c < N` such that every
`x ∈ [1, N]` is `y + τ (j / 2)` (`j` even) or `y + τ (j / 2) - N` (`j` odd) for some `j < 2 q₀`, `y ∈ A`. -/
theorem nf1 (N : ℕ) (A : Finset ℕ) (q₀ : ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N)
    (hq : (N : ℝ) * Real.log N < q₀ * A.card) :
    ∃ τ : ℕ → ℕ, (∀ c, τ c < N) ∧ ∀ x ∈ Finset.Icc 1 N, ∃ j, j < 2 * q₀ ∧ ∃ y ∈ A,
      (j % 2 = 0 ∧ x = y + τ (j / 2)) ∨ (j % 2 = 1 ∧ x + N = y + τ (j / 2)) := by
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod N), A' = A.image (fun a : ℕ => (a : ZMod N)) := ⟨_, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn ((cast_injOn N).mono (by exact_mod_cast hA))
  have hmN : (A.card : ℝ) ≤ N := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : A.card ≤ N)
  obtain ⟨t', ht'⟩ := greedy A' q₀
  have hempty : unc A' t' = ∅ := by
    have hd := decay_lt (N := (N : ℝ)) (m := (A'.card : ℝ)) q₀ hNr
      (by rw [hcardA]; exact hmN) (by rw [hcardA]; exact hq)
    have hlt : ((unc A' t').card : ℝ) < 1 := lt_of_le_of_lt ht' hd
    have h0 : (unc A' t').card = 0 := by
      have h : (unc A' t').card < 1 := by exact_mod_cast hlt
      omega
    exact Finset.card_eq_zero.1 h0
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℕ, ∀ c, τ c = if h : c < q₀ then (t' ⟨c, h⟩).val else 0 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨τ, fun c => ?_, ?_⟩
  · rw [hτdef]
    by_cases h : c < q₀
    · rw [dif_pos h]
      exact ZMod.val_lt _
    · rw [dif_neg h]
      exact hN
  · intro x hx
    have hxu : (x : ZMod N) ∉ unc A' t' := by simp [hempty]
    simp only [unc, mem_filter, mem_univ, true_and, not_forall, not_not] at hxu
    obtain ⟨i, hi⟩ := hxu
    rw [hA'] at hi
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hi
    have hx' := Finset.mem_Icc.1 hx
    have ha' := Finset.mem_Icc.1 (hA ha)
    have hτ := ZMod.val_lt (t' i)
    have hcast : ((a + (t' i).val : ℕ) : ZMod N) = (x : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, hax]
      ring
    have hmod : a + (t' i).val ≡ x [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ N).1 hcast
    have hi2 := i.isLt
    have hval : τ i.val = (t' i).val := by
      rw [hτdef, dif_pos i.isLt]
    have e0 : 2 * i.val / 2 = i.val := by omega
    have e1 : (2 * i.val + 1) / 2 = i.val := by omega
    rcases Nat.lt_or_ge (a + (t' i).val) x with hlt | hge
    · exfalso
      have hd := (Nat.modEq_iff_dvd' hlt.le).1 hmod
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd := (Nat.modEq_iff_dvd' hge).1 hmod.symm
      obtain ⟨k, hk⟩ := hd
      have hk2 : k < 2 := by
        by_contra hk2
        have h2 : 2 ≤ k := by omega
        have h3 : N * 2 ≤ N * k := Nat.mul_le_mul_left N h2
        omega
      interval_cases k
      · refine ⟨2 * i.val, by omega, a, ha, Or.inl ⟨by omega, ?_⟩⟩
        rw [e0, hval]
        omega
      · refine ⟨2 * i.val + 1, by omega, a, ha, Or.inr ⟨by omega, ?_⟩⟩
        rw [e1, hval]
        omega

lemma card_le_N {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) : (A.card : ℝ) ≤ N := by
  have h := Finset.card_le_card hA
  rw [Nat.card_Icc] at h
  exact_mod_cast (by omega : A.card ≤ N)

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `4 N log N / |A|` shifts `t j` with `x + N = b + t j`, for `N ≥ 3`. -/
theorem cov_i : ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q,
        ∃ b ∈ A, x + N = b + t j := by
  intro N hN A hA hne
  obtain ⟨q₀, hq0, hq1, hq2⟩ := q0_spec N A (by omega) hne
  obtain ⟨τ, hτ, hcov⟩ := nf1 N A q₀ (by omega) hA hq1
  have hL := one_le_log hN
  have hmN := card_le_N hA
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hL hNr
  refine ⟨2 * q₀, by omega, ?_,
    fun j => if j.val % 2 = 0 then τ (j.val / 2) + N else τ (j.val / 2), ?_⟩
  · push_cast
    linarith
  · intro x hx
    obtain ⟨j, hj, y, hy, h⟩ := hcov x hx
    refine ⟨⟨j, hj⟩, y, hy, ?_⟩
    show x + N = y + (if j % 2 = 0 then τ (j / 2) + N else τ (j / 2))
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [if_pos h0]
      omega
    · rw [if_neg (by omega)]
      omega

/-- `cov_i` with a colouring: each `x` is given the index of a shift that covers it. -/
lemma cov_col : ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ (t : Fin q → ℕ) (c : ℕ → Fin q), ∀ x ∈ Finset.Icc 1 N, ∃ b ∈ A, x + N = b + t (c x) := by
  intro N hN A hA hne
  obtain ⟨q, hq, hb, t, ht⟩ := cov_i N hN A hA hne
  refine ⟨q, hq, hb, t,
    fun x => if h : x ∈ Finset.Icc 1 N then (ht x h).choose else ⟨0, hq⟩, fun x hx => ?_⟩
  beta_reduce
  rw [dif_pos hx]
  exact (ht x hx).choose_spec

end E142Cov

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

end E142Trans

namespace E142Trans

/-- A set each of whose points is a fixed translate of a point of a `k`-AP-free set is `k`-AP-free. -/
lemma free_of_shift' {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} {T : Set ℕ} {u v : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hT : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    T.IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff hk] at hS ⊢
  intro a d hd hall
  obtain ⟨s0, hs0, e0⟩ := hT (a + 0 * d) (hall 0 (by omega))
  apply hS s0 d hd
  intro i hi
  obtain ⟨si, hsi, ei⟩ := hT (a + i * d) (hall i hi)
  have e : s0 + i * d = si := by omega
  rw [e]
  exact Finset.mem_coe.2 hsi

/-- `r k N ≥ 1` for `k ≥ 2`, `N ≥ 1`: a singleton has no progression. -/
lemma one_le_r (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) : 1 ≤ Erdos142.r k N := by
  have h := card_le_r (k := k) (N := N) {1}
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.2 ⟨le_refl 1, hN⟩)
    (by
      rw [isAPOfLengthFree_iff hk]
      intro a d hd hall
      have h0 := hall 0 (by omega)
      have h1 := hall 1 (by omega)
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
      omega)
  simpa using h

end E142Trans

namespace E142Col

/-- Colour `{1, …, N}` with `q` colours, `q · r k N ≤ 4 N log N`, so that every colour class lies in a
translate of one fixed extremal `k`-AP-free set, hence is `k`-AP-free. -/
lemma col_class (k N : ℕ) (hk : 2 ≤ k) (hN : 3 ≤ N) :
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k := by
  obtain ⟨S, hS, hSf, hc⟩ := E142Trans.exists_card_eq_r k N
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hc]
    exact E142Trans.one_le_r k N hk (by omega)
  obtain ⟨q, hq, hb, t, c, h⟩ := E142Cov.cov_col N hN S hS hne
  rw [hc] at hb
  refine ⟨q, c, hb, fun j => ?_⟩
  refine E142Trans.free_of_shift' hk hSf (u := N) (v := t j) (fun x hx => ?_)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨b, hbS, e⟩ := h x (Finset.mem_Icc.2 ⟨hx1.1, hx1.2⟩)
  exact ⟨b, hbS, by rw [← hx2]; exact e⟩

/-- With `k`-AP-free colour classes there is no monochromatic `k`-term progression in `{1, …, N}`. -/
lemma no_mono {k N q : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin q)
    (hcl : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d)
    (hall : ∀ i < k, a + i * d ≤ N ∧ c (a + i * d) = c a) : False := by
  have h := hcl (c a)
  rw [E142Trans.isAPOfLengthFree_iff hk] at h
  refine h a d hd (fun i hi => ?_)
  show (1 ≤ a + i * d ∧ a + i * d ≤ N) ∧ c (a + i * d) = c a
  exact ⟨⟨le_trans ha (Nat.le_add_right a (i * d)), (hall i hi).1⟩, (hall i hi).2⟩

lemma no_mono' {k N q : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin q)
    (hcl : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hN : a + (k - 1) * d ≤ N)
    (hall : ∀ i < k, c (a + i * d) = c a) : False := by
  refine no_mono hk c hcl a d ha hd (fun i hi => ⟨?_, hall i hi⟩)
  have h : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem col_a : ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in Filter.atTop, ∃ q : ℕ, ∃ c : ℕ → Fin q,
    (q : ℝ) * Erdos142.r k N ≤ 4 * N * Real.log N ∧
      ¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧ ∀ i < k, c (a + i * d) = c a := by
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  obtain ⟨q, c, hb, hcl⟩ := col_class k N (by omega) hN
  refine ⟨q, c, hb, ?_⟩
  rintro ⟨a, d, ha, hd, hle, hall⟩
  exact no_mono' (by omega) c hcl a d ha hd hle hall

end E142Col

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3.H1 :=
  E142Col.col_a
