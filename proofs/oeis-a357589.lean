import OMAStatements.S_oeis_a357589
open Nat Real Set

-- Problem: A357589: a(n) = n - A130312(n).  Conjecture (Kurkov): a(n) = 2*n - 1 - A183544(n).
-- Upstream: statements/oeis-a357589.lean (declaration OMA.S_oeis_a357589.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof idea. Put N = s + 2. Kimberling's set S, shifted by 2, is the closure of {3} under the
-- lower Wythoff map N -> floor(N*phi) and the upper Wythoff map N -> N + floor(N*phi). We show
-- that this closure is exactly the union over k >= 0 of the blocks
--   [F(k+3) + 1, F(k+3) + F(k+1)].
-- Soundness: the lower map sends block k into block k+1 and the upper map sends it into
-- block k+2 (from F(m+1) - phi*F(m) = psi^m, Mathlib's fib_succ_sub_goldenRatio_mul_fib).
-- Completeness: by Rayleigh's theorem (Mathlib) every N >= 1 is a lower or an upper Wythoff
-- image; the same endpoint estimates force the preimage of an element of block k+1 to lie in
-- block k (lower) or block k-1 (upper). Finally i |-> i + A130312(i+1) is strictly increasing
-- with range S, so it is Nat.nth of S.

namespace OMA.P357589
open OMA.S_oeis_a357589
open Real

/-- The lower Wythoff map. -/
noncomputable def L (N : ℕ) : ℕ := ⌊(N : ℝ) * goldenRatio⌋₊

lemma L_le {N x : ℕ} (h : (N : ℝ) * goldenRatio < (x : ℝ) + 1) : L N ≤ x := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) * goldenRatio :=
    mul_nonneg (cast_nonneg N) goldenRatio_pos.le
  have h1 : L N < x + 1 := by
    unfold L
    rw [floor_lt h0]
    push_cast
    exact h
  omega

lemma le_L {N x : ℕ} (h : (x : ℝ) ≤ (N : ℝ) * goldenRatio) : x ≤ L N := le_floor h

lemma L_mono {a b : ℕ} (h : a ≤ b) : L a ≤ L b :=
  floor_mono (mul_le_mul_of_nonneg_right (cast_le.mpr h) goldenRatio_pos.le)

lemma psi_bounds : -(31 / 50 : ℝ) < goldenConj ∧ goldenConj < -(3 / 5 : ℝ) := by
  have h1 : (11 / 5 : ℝ) < √5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < (56 / 25 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  unfold goldenConj
  constructor <;> linarith

lemma abs_psi_pow_le (m : ℕ) : |goldenConj ^ m| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]
  have := psi_bounds
  constructor <;> linarith

lemma psi_pow_succ_le (m : ℕ) : goldenConj ^ (m + 1) ≤ -goldenConj := by
  have h1 := abs_le.mp (abs_psi_pow_le m)
  have h2 := psi_bounds
  rw [pow_succ]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ goldenConj ^ m + 1 by linarith)
    (show (0 : ℝ) ≤ -goldenConj by linarith)]

lemma psi_pow_gt (m : ℕ) : -1 < goldenConj ^ m := by
  cases m with
  | zero => norm_num
  | succ m =>
    have h1 := abs_le.mp (abs_psi_pow_le m)
    have h2 := psi_bounds
    rw [pow_succ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - goldenConj ^ m by linarith)
      (show (0 : ℝ) ≤ -goldenConj by linarith)]

lemma E1 (k : ℕ) : -1 < goldenConj ^ (k + 3) + goldenConj ^ (k + 1) := by
  have h := goldenConj_sq
  have hb := psi_bounds
  have ht := abs_le.mp (abs_psi_pow_le k)
  have e : goldenConj ^ (k + 3) + goldenConj ^ (k + 1)
      = goldenConj ^ k * (3 * goldenConj + 1) := by
    linear_combination goldenConj ^ k * (goldenConj + 1) * h
  rw [e]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - goldenConj ^ k by linarith)
    (show (0 : ℝ) ≤ -(3 * goldenConj + 1) by linarith)]

lemma E2 (k : ℕ) : goldenConj ^ (k + 3) + goldenConj ^ (k + 1) ≤ -goldenConj := by
  have h := goldenConj_sq
  have hb := psi_bounds
  cases k with
  | zero =>
    have e : goldenConj ^ (0 + 3) + goldenConj ^ (0 + 1) = 3 * goldenConj + 1 := by
      linear_combination (goldenConj + 1) * h
    rw [e]; linarith
  | succ j =>
    have ht := abs_le.mp (abs_psi_pow_le j)
    have e : goldenConj ^ (j + 1 + 3) + goldenConj ^ (j + 1 + 1)
        = goldenConj ^ j * (4 * goldenConj + 3) := by
      linear_combination goldenConj ^ j * (goldenConj ^ 2 + goldenConj + 3) * h
    rw [e]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - goldenConj ^ j by linarith)
      (show (0 : ℝ) ≤ 4 * goldenConj + 3 by linarith)]

lemma A_le (m : ℕ) : L (fib m) ≤ fib (m + 1) := by
  apply L_le
  have h := fib_succ_sub_goldenRatio_mul_fib m
  have h2 := psi_pow_gt m
  linarith

lemma B_le (m : ℕ) : fib (m + 2) + 1 ≤ L (fib (m + 1) + 1) := by
  apply le_L
  push_cast
  have h : (fib (m + 2) : ℝ) - goldenRatio * fib (m + 1) = goldenConj ^ (m + 1) :=
    fib_succ_sub_goldenRatio_mul_fib (m + 1)
  have h2 := psi_pow_succ_le m
  have h3 := goldenRatio_add_goldenConj
  linarith

lemma C_le (k : ℕ) :
    L (fib (k + 3) + fib (k + 1)) ≤ fib (k + 4) + fib (k + 2) := by
  apply L_le
  push_cast
  have h1 : (fib (k + 4) : ℝ) - goldenRatio * fib (k + 3) = goldenConj ^ (k + 3) :=
    fib_succ_sub_goldenRatio_mul_fib (k + 3)
  have h2 : (fib (k + 2) : ℝ) - goldenRatio * fib (k + 1) = goldenConj ^ (k + 1) :=
    fib_succ_sub_goldenRatio_mul_fib (k + 1)
  have h3 := E1 k
  linarith

lemma D_le (k : ℕ) :
    fib (k + 4) + fib (k + 2) + 1 ≤ L (fib (k + 3) + fib (k + 1) + 1) := by
  apply le_L
  push_cast
  have h1 : (fib (k + 4) : ℝ) - goldenRatio * fib (k + 3) = goldenConj ^ (k + 3) :=
    fib_succ_sub_goldenRatio_mul_fib (k + 3)
  have h2 : (fib (k + 2) : ℝ) - goldenRatio * fib (k + 1) = goldenConj ^ (k + 1) :=
    fib_succ_sub_goldenRatio_mul_fib (k + 1)
  have h3 := E2 k
  have h4 := goldenRatio_add_goldenConj
  linarith

lemma L_one : L 1 ≤ 2 := by
  apply L_le
  have h := psi_bounds
  have h4 := goldenRatio_add_goldenConj
  push_cast
  linarith

lemma L_two : 3 ≤ L 2 := by
  apply le_L
  have h := psi_bounds
  have h4 := goldenRatio_add_goldenConj
  push_cast
  linarith

/-- Rayleigh: every positive integer is a lower or an upper Wythoff number. -/
lemma beatty (N : ℕ) (hN : 1 ≤ N) : ∃ M : ℕ, 1 ≤ M ∧ (N = L M ∨ N = M + L M) := by
  have hc : goldenRatio.HolderConjugate (goldenRatio + 1) := by
    rw [holderConjugate_iff]
    refine ⟨one_lt_goldenRatio, ?_⟩
    have h := goldenRatio_sq
    have hp := goldenRatio_pos
    have hp1 : (0 : ℝ) < goldenRatio + 1 := by linarith
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hp.ne' hp1.ne',
      div_eq_one_iff_eq (mul_pos hp hp1).ne']
    linear_combination (-1 : ℝ) * h
  have hR := Irrational.beattySeq_symmDiff_beattySeq_pos hc goldenRatio_irrational
  have hmem : (N : ℤ) ∈ {n : ℤ | 0 < n} := by
    show (0 : ℤ) < (N : ℤ)
    omega
  rw [← hR] at hmem
  have hL : ∀ k : ℕ, ((L k : ℕ) : ℤ) = ⌊(k : ℝ) * goldenRatio⌋ := by
    intro k
    unfold L
    exact Int.natCast_floor_eq_floor
      (mul_nonneg (cast_nonneg k) goldenRatio_pos.le)
  rcases symmDiff_subset_union hmem with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
  · lift k to ℕ using hk.le
    refine ⟨k, by omega, Or.inl ?_⟩
    have h1 : ⌊(k : ℝ) * goldenRatio⌋ = (N : ℤ) := by
      simpa [beattySeq] using hk'
    have h2 := hL k
    omega
  · lift k to ℕ using hk.le
    refine ⟨k, by omega, Or.inr ?_⟩
    have h1 : ⌊(k : ℝ) * (goldenRatio + 1)⌋ = (N : ℤ) := by
      simpa [beattySeq] using hk'
    have h3 : (k : ℝ) * (goldenRatio + 1) = (k : ℝ) * goldenRatio + (k : ℕ) := by ring
    rw [h3, Int.floor_add_natCast] at h1
    have h2 := hL k
    omega

/-- Block `k` is the interval `[F(k+3) + 1, F(k+3) + F(k+1)]`. -/
def Blk (k N : ℕ) : Prop :=
  fib (k + 3) + 1 ≤ N ∧ N ≤ fib (k + 3) + fib (k + 1)

lemma blk_lower {k N : ℕ} (h : Blk k N) : Blk (k + 1) (L N) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · exact le_trans (B_le (k + 2)) (L_mono h1)
  · exact le_trans (L_mono h2) (C_le k)

lemma blk_upper {k N : ℕ} (h : Blk k N) : Blk (k + 2) (N + L N) := by
  have hl := blk_lower h
  obtain ⟨h1, h2⟩ := h
  have h3 : fib (k + 4) + 1 ≤ L N := hl.1
  have h4 : L N ≤ fib (k + 4) + fib (k + 2) := hl.2
  have e5 : fib (k + 5) = fib (k + 3) + fib (k + 4) := fib_add_two
  have e3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two
  show fib (k + 5) + 1 ≤ N + L N ∧ N + L N ≤ fib (k + 5) + fib (k + 3)
  omega

lemma sound {s : ℕ} (h : InS s) : ∃ k, Blk k (s + 2) := by
  induction h with
  | one => exact ⟨0, by unfold Blk; norm_num⟩
  | @lower n hn ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    have h := blk_lower hk
    have h' : fib (k + 4) + 1 ≤ L (n + 2) := h.1
    have hpos : 0 < fib (k + 4) := fib_pos.mpr (by omega)
    have e : L (n + 2) - 2 + 2 = L (n + 2) := by omega
    show Blk (k + 1) (L (n + 2) - 2 + 2)
    rw [e]; exact h
  | @upper n hn ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 2, ?_⟩
    have h := blk_upper hk
    have e : n + L (n + 2) + 2 = n + 2 + L (n + 2) := by omega
    show Blk (k + 2) (n + L (n + 2) + 2)
    rw [e]; exact h

lemma complete : ∀ k N, Blk k N → InS (N - 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro N hN
    obtain ⟨h1, h2⟩ := hN
    cases k with
    | zero =>
      have hN3 : N = 3 := by
        norm_num at h1 h2
        omega
      subst hN3
      exact InS.one
    | succ k' =>
      have h1' : fib (k' + 4) + 1 ≤ N := h1
      have h2' : N ≤ fib (k' + 4) + fib (k' + 2) := h2
      obtain ⟨M, hM, hcase⟩ := beatty N (by omega)
      rcases hcase with hNM | hNM
      · have hblk : Blk k' M := by
          constructor
          · by_contra hlt
            have hle : M ≤ fib (k' + 3) := by omega
            have h : L M ≤ fib (k' + 4) := le_trans (L_mono hle) (A_le (k' + 3))
            omega
          · by_contra hlt
            have hle : fib (k' + 3) + fib (k' + 1) + 1 ≤ M := by omega
            have h : fib (k' + 4) + fib (k' + 2) + 1 ≤ L M :=
              le_trans (D_le k') (L_mono hle)
            omega
        have hin := ih k' (by omega) M hblk
        have hpos : 0 < fib (k' + 3) := fib_pos.mpr (by omega)
        have hb1 := hblk.1
        have hlow := InS.lower hin
        have e : M - 2 + 2 = M := by omega
        rw [e] at hlow
        rw [hNM]
        exact hlow
      · cases k' with
        | zero =>
          exfalso
          have hN4 : N = 4 := by
            norm_num at h1' h2'
            omega
          rcases lt_or_ge M 2 with hlt | hge
          · have h : L M ≤ L 1 := L_mono (by omega)
            have h' := L_one
            omega
          · have h : L 2 ≤ L M := L_mono hge
            have h' := L_two
            omega
        | succ j =>
          have h1'' : fib (j + 5) + 1 ≤ N := h1
          have h2'' : N ≤ fib (j + 5) + fib (j + 3) := h2
          have e5 : fib (j + 5) = fib (j + 3) + fib (j + 4) := fib_add_two
          have e3 : fib (j + 3) = fib (j + 1) + fib (j + 2) := fib_add_two
          have hblk : Blk j M := by
            constructor
            · by_contra hlt
              have hle : M ≤ fib (j + 3) := by omega
              have h : L M ≤ fib (j + 4) := le_trans (L_mono hle) (A_le (j + 3))
              omega
            · by_contra hlt
              have hle : fib (j + 3) + fib (j + 1) + 1 ≤ M := by omega
              have h : fib (j + 4) + fib (j + 2) + 1 ≤ L M :=
                le_trans (D_le j) (L_mono hle)
              omega
          have hin := ih j (by omega) M hblk
          have hpos : 0 < fib (j + 3) := fib_pos.mpr (by omega)
          have hb1 := hblk.1
          have hup := InS.upper hin
          have e : M - 2 + 2 = M := by omega
          rw [e] at hup
          have e' : N - 2 = M - 2 + L M := by omega
          rw [e']
          exact hup

lemma sum_fib (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, fib j = fib (k + 2) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have e : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two
    have hp : 0 < fib (k + 2) := fib_pos.mpr (by omega)
    show fib (k + 2) - 1 + fib (k + 1) = fib (k + 3) - 1
    omega

lemma A_eq {n k : ℕ} (h1 : fib (k + 1) ≤ n) (h2 : n < fib (k + 2)) :
    A130312 n = fib k := by
  unfold A130312
  congr 1
  apply IsLeast.csInf_eq
  constructor
  · show n ≤ ∑ j ∈ Finset.Icc 1 k, fib j
    rw [sum_fib]; omega
  · intro k' hk'
    have hk'' : n ≤ ∑ j ∈ Finset.Icc 1 k', fib j := hk'
    rw [sum_fib] at hk''
    by_contra hlt
    have hm : fib (k' + 2) ≤ fib (k + 1) := fib_mono (by omega)
    have hp : 0 < fib (k' + 2) := fib_pos.mpr (by omega)
    omega

lemma lt_fib (n : ℕ) : n < fib (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : fib (n + 3) = fib (n + 1) + fib (n + 2) := fib_add_two
    have hp : 0 < fib (n + 1) := fib_pos.mpr (by omega)
    show n + 1 < fib (n + 3)
    omega

lemma ex_k (n : ℕ) (hn : 1 ≤ n) : ∃ k, Nat.fib (k + 2) ≤ n ∧ n < Nat.fib (k + 3) := by
  classical
  have hex : ∃ k, n < fib (k + 2) := ⟨n, lt_fib n⟩
  have hk := Nat.find_spec hex
  cases hkk : Nat.find hex with
  | zero =>
    rw [hkk] at hk
    norm_num at hk
    omega
  | succ k0 =>
    rw [hkk] at hk
    refine ⟨k0, ?_, hk⟩
    have hmin := Nat.find_min hex (m := k0) (by omega)
    omega

/-- The enumeration of `S`: `f i = i + A130312 (i + 1)`. -/
noncomputable def f (i : ℕ) : ℕ := i + A130312 (i + 1)

lemma f_strictMono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨a, ha1, ha2⟩ := ex_k (i + 1) (by omega)
  obtain ⟨b, hb1, hb2⟩ := ex_k (i + 2) (by omega)
  have hA : A130312 (i + 1) = fib (a + 1) := A_eq (k := a + 1) ha1 ha2
  have hB : A130312 (i + 2) = fib (b + 1) := A_eq (k := b + 1) hb1 hb2
  have hab : a ≤ b := by
    by_contra h
    have hm : fib (b + 3) ≤ fib (a + 2) := fib_mono (by omega)
    omega
  have hm : fib (a + 1) ≤ fib (b + 1) := fib_mono (by omega)
  show i + A130312 (i + 1) < i + 1 + A130312 (i + 2)
  rw [hA, hB]; omega

lemma range_f : range f = {s | InS s} := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨a, ha1, ha2⟩ := ex_k (i + 1) (by omega)
    have hA : A130312 (i + 1) = fib (a + 1) := A_eq (k := a + 1) ha1 ha2
    have e3 : fib (a + 3) = fib (a + 1) + fib (a + 2) := fib_add_two
    have hb : Blk a (f i + 2) := by
      unfold f Blk; rw [hA]; omega
    have h := complete a _ hb
    simpa using h
  · intro hs
    obtain ⟨k, h1, h2⟩ := sound hs
    have e3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two
    have hp : 0 < fib (k + 2) := fib_pos.mpr (by omega)
    refine ⟨s - fib (k + 1), ?_⟩
    have hA : A130312 (s - fib (k + 1) + 1) = fib (k + 1) :=
      A_eq (k := k + 1) (by show fib (k + 2) ≤ _; omega) (by show _ < fib (k + 3); omega)
    unfold f; rw [hA]; omega

lemma f_eq_nth : f = nth InS := by
  have hinf : {s | InS s}.Infinite := by
    rw [← range_f]
    exact infinite_range_of_injective f_strictMono.injective
  exact range_injOn_strictMono f_strictMono (nth_strictMono hinf)
    (range_f.trans (range_nth_of_infinite hinf).symm)

end OMA.P357589

open OMA.S_oeis_a357589 OMA.P357589 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357589.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  unfold a A183544
  rw [show i + 1 - 1 = i by omega, ← f_eq_nth]
  unfold f
  push_cast
  ring
