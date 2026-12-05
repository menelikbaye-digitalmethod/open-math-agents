import OMAStatements.S_oeis_a364366

namespace OMA.P_oeis_a364366

open OMA.S_oeis_a364366
open scoped Classical

/-!
## Proof of the OEIS A364366 Conjecture (`ballotCount3 n = a004148 n`)

1. **Reversed Word Encoding & Exact 2D Recurrence**:
   Reversing a `(3, n)` Fibonaccian string `S` via `b t = S(n - 1 - t) - (3(n - 1 - t) + 1) ∈ Fin 3`
   translates no-consecutive-integers to forbidding `(b t = 0, b (t + 1) = 2)` and translates
   ballot-admissibility to staying in the first quadrant `(u, v) ≥ (0, 0)` under alternating
   `sl(3)` fundamental-weight steps.
   Deleting a forbidden `(0, 2)` suffix is a bijection onto valid length-`(n - 2)` words at the
   same endpoint `(u, v)`, giving the exact `sl(3)` tensor recurrence `R_rec n u v`.

2. **One-Variable Specialization (`z = (x, x⁻¹, 1)`)**:
   Define `N_val u v k` as the coefficient of `x^k` in the antisymmetric Schur numerator
   `(x^{u+v+2} - x^{u+1} - x^{v+1}) - (x^{-(u+v+2)} - x^{-(u+1)} - x^{-(v+1)})`.
   Because `N_val (-1, v) = N_val (u, -1) = 0`, multiplying by `x + 1 + x⁻¹` reproduces the
   exact `sl(3)` Pieri rule, yielding:
     `∑_{u, v ≤ n} R_rec n u v * N_val u v k = W_val n (k - 2) - 2 W_val n (k - 1) + 2 W_val n (k + 1) - W_val n (k + 2)`,
   where `W_val` is the 1D Motzkin-Chebyshev array `W_val (n+2) k = W_val (n+1) (k-1) + W_val (n+1) k + W_val (n+1) (k+1) - W_val n k`.

3. **Positive-Power Extraction**:
   Summing over `k ∈ {1, ..., 2n + 2}` gives `-1` on every `N_val u v` and telescopes on the RHS
   to `W_val n 2 - W_val n 0`, hence `ballotCount3 n = W_val n 0 - W_val n 2`.

4. **Cauchy Power Identity for A004148**:
   For `P_seq k n = [t^n] (t^k * A(t)^{k+1})` (with `A(t) = ∑ a004148(n) t^n`), the functional
   equation `t² A² - (t² - t + 1) A + 1 = 0` yields the exact same recurrence as
   `W_val n k - W_val n (k + 2)`, so by induction `W_val n 0 - W_val n 2 = P_seq 0 n = a004148 n`.
-/

/-! ### Step 1: Reversed words in `Fin 3` and the 2D recurrence `R_rec` -/

private def dx (c : Fin 3) : ℤ :=
  if c.val = 0 then 1 else if c.val = 1 then -1 else 0

private def dy (c : Fin 3) : ℤ :=
  if c.val = 1 then 1 else if c.val = 2 then -1 else 0

private def stepU (t : ℕ) (c : Fin 3) : ℤ :=
  if t % 2 = 0 then dx c else dy c

private def stepV (t : ℕ) (c : Fin 3) : ℤ :=
  if t % 2 = 0 then dy c else dx c

private def IsBallotWord {n : ℕ} (b : Fin n → Fin 3) : Prop :=
  (∀ t : Fin n, ∀ h : t.val + 1 < n, ¬((b t).val = 0 ∧ (b ⟨t.val + 1, h⟩).val = 2)) ∧
  (∀ q : ℕ, 1 ≤ q → q ≤ n →
    0 ≤ (∑ t : Fin n, if t.val < q then stepU t.val (b t) else 0) ∧
    0 ≤ (∑ t : Fin n, if t.val < q then stepV t.val (b t) else 0))

private def totalU {n : ℕ} (b : Fin n → Fin 3) : ℤ :=
  ∑ t : Fin n, stepU t.val (b t)

private def totalV {n : ℕ} (b : Fin n → Fin 3) : ℤ :=
  ∑ t : Fin n, stepV t.val (b t)

private def fib_to_word_equiv (n : ℕ) :
    {S : Fin n → ℕ // IsBallotAdmissible3 S} ≃ {b : Fin n → Fin 3 // IsBallotWord b} := by
  refine
    { toFun := fun ⟨S, hS⟩ =>
        ⟨fun t => ⟨S ⟨n - 1 - t.val, by omega⟩ - (3 * (n - 1 - t.val) + 1), by
            have hb := hS.1.1 ⟨n - 1 - t.val, by omega⟩
            dsimp only at hb; omega⟩, ?_⟩
      invFun := fun ⟨b, hb⟩ =>
        ⟨fun j => 3 * j.val + 1 + (b ⟨n - 1 - j.val, by omega⟩).val, ?_⟩
      left_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext; funext j
        have h1 := hS.1.1 j
        have hidx : n - 1 - (n - 1 - j.val) = j.val := by omega
        have heq : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = j := Fin.ext hidx
        simp only [heq]; omega
      right_inv := fun ⟨b, hb⟩ => by
        apply Subtype.ext; funext t
        have hidx : n - 1 - (n - 1 - t.val) = t.val := by omega
        have heq : (⟨n - 1 - (n - 1 - t.val), by omega⟩ : Fin n) = t := Fin.ext hidx
        apply Fin.ext; dsimp only; rw [heq]; omega }
  · -- Forward proof: `IsBallotAdmissible3 S → IsBallotWord b`
    refine ⟨?_, ?_⟩
    · intro t ht ⟨h0, h2⟩
      have hj1 : n - 1 - (t.val + 1) + 1 < n := by omega
      have hnc := hS.1.2 ⟨n - 1 - (t.val + 1), by omega⟩ hj1
      have hidx : (⟨n - 1 - (t.val + 1) + 1, hj1⟩ : Fin n) = ⟨n - 1 - t.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hnc
      have hb1 := hS.1.1 ⟨n - 1 - t.val, by omega⟩
      have hb2 := hS.1.1 ⟨n - 1 - (t.val + 1), by omega⟩
      dsimp only at hb1 hb2 h0 h2
      omega
    · intro q hq1 hqn
      have hsum_eq : ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val),
            if (n - j.val) % 2 = 1 then
              ((if r + 3 * j.val = S j then (1 : ℤ) else 0) -
               (if r + 3 * j.val + 1 = S j then (1 : ℤ) else 0))
            else
              ((if 3 * (j.val + 1) - r = S j then (1 : ℤ) else 0) -
               (if 3 * (j.val + 1) - r + 1 = S j then (1 : ℤ) else 0))) =
          ∑ t : Fin n, if t.val < q then
            (if r = 1 then stepU t.val ⟨S ⟨n - 1 - t.val, by omega⟩ - (3 * (n - 1 - t.val) + 1), by
                have hb := hS.1.1 ⟨n - 1 - t.val, by omega⟩; dsimp only at hb; omega⟩
             else stepV t.val ⟨S ⟨n - 1 - t.val, by omega⟩ - (3 * (n - 1 - t.val) + 1), by
                have hb := hS.1.1 ⟨n - 1 - t.val, by omega⟩; dsimp only at hb; omega⟩) else 0 := by
        intro r hr1 hr2
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun j => ?_
        have hrev : (Fin.revPerm j).val = n - 1 - j.val := by simp [Fin.revPerm]; omega
        have hcond : (n - q ≤ j.val) ↔ ((Fin.revPerm j).val < q) := by rw [hrev]; omega
        by_cases hc : n - q ≤ j.val
        · rw [if_pos hc, if_pos (hcond.mp hc)]
          have hidx : (⟨n - 1 - (Fin.revPerm j).val, by omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp only; rw [hrev]; omega)
          have hpar : ((n - j.val) % 2 = 1) ↔ ((Fin.revPerm j).val % 2 = 0) := by rw [hrev]; omega
          have hbd := hS.1.1 j
          simp only [hidx, stepU, stepV, dx, dy]
          by_cases hp : (n - j.val) % 2 = 1
          · rw [if_pos hp, if_pos (hpar.mp hp)]
            interval_cases r <;> (simp only [↓reduceIte, show ¬(2 = 1) by omega]; split_ifs <;> omega)
          · rw [if_neg hp, if_neg (mt hpar.mpr hp)]
            interval_cases r <;> (simp only [↓reduceIte, show ¬(2 = 1) by omega]; split_ifs <;> omega)
        · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
      have h1 := hS.2 q hq1 hqn 1 (by omega) (by omega)
      have h2 := hS.2 q hq1 hqn 2 (by omega) (by omega)
      rw [hsum_eq 1 (by omega) (by omega)] at h1
      rw [hsum_eq 2 (by omega) (by omega)] at h2
      simpa using And.intro h1 h2
  · -- Backward proof: `IsBallotWord b → IsBallotAdmissible3 S`
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have := (b ⟨n - 1 - j.val, by omega⟩).isLt
      dsimp only; omega
    · intro j hj hEq
      have ht : n - 1 - (j.val + 1) + 1 < n := by omega
      have hforb := hb.1 ⟨n - 1 - (j.val + 1), by omega⟩ ht
      have hidx : (⟨n - 1 - (j.val + 1) + 1, ht⟩ : Fin n) = ⟨n - 1 - j.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hforb
      have hlt1 := (b ⟨n - 1 - j.val, by omega⟩).isLt
      have hlt2 := (b ⟨n - 1 - (j.val + 1), by omega⟩).isLt
      dsimp only at hEq
      apply hforb; omega
    · intro q hq1 hqn r hr1 hr2
      have hsum_eq :
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val),
            if (n - j.val) % 2 = 1 then
              ((if r + 3 * j.val = 3 * j.val + 1 + (b ⟨n - 1 - j.val, by omega⟩).val then (1 : ℤ) else 0) -
               (if r + 3 * j.val + 1 = 3 * j.val + 1 + (b ⟨n - 1 - j.val, by omega⟩).val then (1 : ℤ) else 0))
            else
              ((if 3 * (j.val + 1) - r = 3 * j.val + 1 + (b ⟨n - 1 - j.val, by omega⟩).val then (1 : ℤ) else 0) -
               (if 3 * (j.val + 1) - r + 1 = 3 * j.val + 1 + (b ⟨n - 1 - j.val, by omega⟩).val then (1 : ℤ) else 0))) =
          ∑ t : Fin n, if t.val < q then (if r = 1 then stepU t.val (b t) else stepV t.val (b t)) else 0 := by
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun j => ?_
        have hrev : (Fin.revPerm j).val = n - 1 - j.val := by simp [Fin.revPerm]; omega
        have hcond : (n - q ≤ j.val) ↔ ((Fin.revPerm j).val < q) := by rw [hrev]; omega
        by_cases hc : n - q ≤ j.val
        · rw [if_pos hc, if_pos (hcond.mp hc)]
          have hidx : (⟨n - 1 - j.val, by omega⟩ : Fin n) = Fin.revPerm j := Fin.ext hrev.symm
          have hpar : ((n - j.val) % 2 = 1) ↔ ((Fin.revPerm j).val % 2 = 0) := by rw [hrev]; omega
          have hlt := (b (Fin.revPerm j)).isLt
          rw [hidx]
          simp only [stepU, stepV, dx, dy]
          by_cases hp : (n - j.val) % 2 = 1
          · rw [if_pos hp, if_pos (hpar.mp hp)]
            interval_cases r <;> (simp only [↓reduceIte, show ¬(2 = 1) by omega]; split_ifs <;> omega)
          · rw [if_neg hp, if_neg (mt hpar.mpr hp)]
            interval_cases r <;> (simp only [↓reduceIte, show ¬(2 = 1) by omega]; split_ifs <;> omega)
        · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
      rw [hsum_eq]
      have hq := hb.2 q hq1 hqn
      interval_cases r
      · simpa using hq.1
      · simpa using hq.2

private noncomputable def ballotWordsEnd (n u v : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun b => IsBallotWord b ∧ totalU b = (u : ℤ) ∧ totalV b = (v : ℤ)

private def R_rec : ℕ → ℕ → ℕ → ℤ
  | 0, u, v => if u = 0 ∧ v = 0 then 1 else 0
  | 1, u, v => if u = 1 ∧ v = 0 then 1 else 0
  | n + 2, u, v =>
    if (n + 1) % 2 = 0 then
      (if 1 ≤ u then R_rec (n + 1) (u - 1) v else 0) +
      (if 1 ≤ v then R_rec (n + 1) (u + 1) (v - 1) else 0) +
      R_rec (n + 1) u (v + 1) - R_rec n u v
    else
      (if 1 ≤ v then R_rec (n + 1) u (v - 1) else 0) +
      (if 1 ≤ u then R_rec (n + 1) (u - 1) (v + 1) else 0) +
      R_rec (n + 1) (u + 1) v - R_rec n u v

private lemma totalU_snoc {n : ℕ} (b : Fin n → Fin 3) (c : Fin 3) :
    totalU (Fin.snoc b c) = totalU b + stepU n c := by
  unfold totalU
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma totalV_snoc {n : ℕ} (b : Fin n → Fin 3) (c : Fin 3) :
    totalV (Fin.snoc b c) = totalV b + stepV n c := by
  unfold totalV
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma isBallotWord_snoc_iff {n : ℕ} (b : Fin n → Fin 3) (c : Fin 3) :
    IsBallotWord (Fin.snoc b c) ↔
      IsBallotWord b ∧
      (∀ hn : 0 < n, ¬((b ⟨n - 1, by omega⟩).val = 0 ∧ c.val = 2)) ∧
      0 ≤ totalU b + stepU n c ∧ 0 ≤ totalV b + stepV n c := by
  let bc : Fin (n + 1) → Fin 3 := Fin.snoc b c
  change IsBallotWord bc ↔ _
  have hbc_cast : ∀ t : Fin n, bc t.castSucc = b t := fun t => by simp [bc]
  have hbc_last : bc (Fin.last n) = c := by simp [bc]
  unfold IsBallotWord
  constructor
  · rintro ⟨hforb, hq⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t ht
      have h := hforb t.castSucc (by dsimp; omega)
      have h1 : bc t.castSucc = b t := hbc_cast t
      have h2 : bc ⟨t.castSucc.val + 1, by dsimp; omega⟩ = b ⟨t.val + 1, ht⟩ := by
        have : (⟨t.castSucc.val + 1, by dsimp; omega⟩ : Fin (n + 1)) = (⟨t.val + 1, ht⟩ : Fin n).castSucc :=
          Fin.ext rfl
        rw [this, hbc_cast]
      rwa [h1, h2] at h
    · intro q hq1 hqn
      have h := hq q hq1 (by omega)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
      simp only [Fin.coe_castSucc, hbc_cast, Fin.val_last,
        show ¬(n < q) by omega, ↓reduceIte, add_zero] at h
      exact h
    · intro hn
      have h := hforb ⟨n - 1, by omega⟩ (by dsimp; omega)
      have h1 : bc ⟨n - 1, by omega⟩ = b ⟨n - 1, by omega⟩ := by
        have : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
        rw [this, hbc_cast]
      have h2 : bc ⟨n - 1 + 1, by omega⟩ = c := by
        have : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [this, hbc_last]
      rwa [h1, h2] at h
    · have h := (hq (n + 1) (by omega) le_rfl).1
      rw [show (∑ t : Fin (n + 1), if t.val < n + 1 then stepU t.val (bc t) else 0) =
          totalU bc by
            unfold totalU; refine Finset.sum_congr rfl fun t _ => if_pos t.isLt] at h
      rwa [totalU_snoc] at h
    · have h := (hq (n + 1) (by omega) le_rfl).2
      rw [show (∑ t : Fin (n + 1), if t.val < n + 1 then stepV t.val (bc t) else 0) =
          totalV bc by
            unfold totalV; refine Finset.sum_congr rfl fun t _ => if_pos t.isLt] at h
      rwa [totalV_snoc] at h
  · rintro ⟨⟨hforb, hq⟩, hlast, hu, hv⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      by_cases htn : t.val + 1 < n
      · have h := hforb ⟨t.val, by omega⟩ htn
        have h1 : bc t = b ⟨t.val, by omega⟩ :=
          (congrArg bc (Fin.ext rfl : t = (⟨t.val, by omega⟩ : Fin n).castSucc)).trans (hbc_cast _)
        have h2 : bc ⟨t.val + 1, ht⟩ = b ⟨t.val + 1, htn⟩ := by
          have : (⟨t.val + 1, ht⟩ : Fin (n + 1)) = (⟨t.val + 1, htn⟩ : Fin n).castSucc := Fin.ext rfl
          rw [this, hbc_cast]
        rwa [h1, h2]
      · have hpos : 0 < n := by omega
        have ht_eq : t.val = n - 1 := by omega
        have h1 : bc t = b ⟨n - 1, by omega⟩ :=
          (congrArg bc (Fin.ext ht_eq : t = (⟨n - 1, by omega⟩ : Fin n).castSucc)).trans (hbc_cast _)
        have h2 : bc ⟨t.val + 1, ht⟩ = c := by
          have : (⟨t.val + 1, ht⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
          rw [this, hbc_last]
        rw [h1, h2]
        exact hlast hpos
    · intro q hq1 hqn
      by_cases hqle : q ≤ n
      · have h := hq q hq1 hqle
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, hbc_cast, Fin.val_last,
          show ¬(n < q) by omega, ↓reduceIte, add_zero]
        exact h
      · have hqeq : q = n + 1 := by omega
        subst hqeq
        have eU : (∑ t : Fin (n + 1), if t.val < n + 1 then stepU t.val (bc t) else 0) =
            totalU b + stepU n c := by
          rw [← totalU_snoc]; unfold totalU
          exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
        have eV : (∑ t : Fin (n + 1), if t.val < n + 1 then stepV t.val (bc t) else 0) =
            totalV b + stepV n c := by
          rw [← totalV_snoc]; unfold totalV
          exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
        rw [eU, eV]
        exact ⟨hu, hv⟩

private lemma ballotWordsEnd_card :
    ∀ n u v : ℕ, ((ballotWordsEnd n u v).card : ℤ) = R_rec n u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v
    match n with
    | 0 =>
      unfold ballotWordsEnd R_rec
      by_cases h0 : u = 0 ∧ v = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp only [Nat.cast_zero]
        have hset : (Finset.univ.filter fun b : Fin 0 → Fin 3 =>
            IsBallotWord b ∧ totalU b = 0 ∧ totalV b = 0) = Finset.univ := by
          ext b; simp [IsBallotWord, totalU, totalV]
        rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp
      · have hset : (Finset.univ.filter fun b : Fin 0 → Fin 3 =>
            IsBallotWord b ∧ totalU b = (u : ℤ) ∧ totalV b = (v : ℤ)) = ∅ := by
          ext b; simp [totalU, totalV]; omega
        rw [hset, if_neg h0]; simp
    | 1 =>
      unfold ballotWordsEnd R_rec
      have hev : ∀ b : Fin 1 → Fin 3,
          (IsBallotWord b ∧ totalU b = (u : ℤ) ∧ totalV b = (v : ℤ)) ↔
          b = (fun _ => 0) ∧ u = 1 ∧ v = 0 := by
        intro b
        have hlt := (b 0).isLt
        have hU : totalU b = dx (b 0) := by simp [totalU, stepU]
        have hV : totalV b = dy (b 0) := by simp [totalV, stepV]
        constructor
        · rintro ⟨⟨_, hq⟩, hbu, hbv⟩
          have h1 := hq 1 le_rfl le_rfl
          simp only [Fin.sum_univ_one, Fin.val_zero, zero_lt_one, ↓reduceIte, stepU, stepV,
            Nat.zero_mod] at h1
          simp only [dx, dy] at h1 hU hV
          have hb0 : (b 0).val = 0 := by split_ifs at h1 <;> omega
          have hbf : b = fun _ => 0 := by funext i; fin_cases i; exact Fin.ext hb0
          refine ⟨hbf, ?_, ?_⟩ <;> (rw [hU] at hbu; rw [hV] at hbv; simp [hb0] at hbu hbv; omega)
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨⟨fun t ht => by omega, fun q hq1 hq2 => ?_⟩, ?_, ?_⟩
          · have : q = 1 := by omega
            subst this; simp [stepU, stepV, dx, dy]
          · simp [totalU, stepU, dx]
          · simp [totalV, stepV, dy]
      by_cases h10 : u = 1 ∧ v = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [Nat.cast_one, Nat.cast_zero] at hev ⊢
        have hset : (Finset.univ.filter fun b : Fin 1 → Fin 3 =>
            IsBallotWord b ∧ totalU b = (1 : ℤ) ∧ totalV b = (0 : ℤ)) = {fun _ => 0} := by
          ext b; simp [hev]
        rw [hset]; simp
      · have hset : (Finset.univ.filter fun b : Fin 1 → Fin 3 =>
            IsBallotWord b ∧ totalU b = (u : ℤ) ∧ totalV b = (v : ℤ)) = ∅ := by
          ext b; simp [hev]; tauto
        rw [hset, if_neg h10]; simp
    | m + 2 =>
      -- Split `ballotWordsEnd (m + 2) u v` by last coordinate `c ∈ {0, 1, 2}`
      let S := ballotWordsEnd (m + 2) u v
      let S0 := S.filter fun b => b (Fin.last (m + 1)) = 0
      let S1 := S.filter fun b => b (Fin.last (m + 1)) = 1
      let S2 := S.filter fun b => b (Fin.last (m + 1)) = 2
      have hpart : S.card = S0.card + S1.card + S2.card := by
        have hu : S = (S0 ∪ S1) ∪ S2 := by
          ext b
          simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hb
            have hlt := (b (Fin.last (m + 1))).isLt
            have h012 : b (Fin.last (m + 1)) = 0 ∨ b (Fin.last (m + 1)) = 1 ∨
                b (Fin.last (m + 1)) = 2 := by
              generalize hx : b (Fin.last (m + 1)) = x
              fin_cases x <;> simp
            rcases h012 with h | h | h
            · exact Or.inl (Or.inl ⟨hb, h⟩)
            · exact Or.inl (Or.inr ⟨hb, h⟩)
            · exact Or.inr ⟨hb, h⟩
          · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
        have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun b h0 h1 => by
          simp only [S0, S1, Finset.mem_filter] at h0 h1
          exact absurd (h0.2.symm.trans h1.2) (by decide)
        have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun b h01 h2 => by
          simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2
          rcases h01 with h0 | h1
          · exact absurd (h0.2.symm.trans h2.2) (by decide)
          · exact absurd (h1.2.symm.trans h2.2) (by decide)
        rw [hu, Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]
      -- Helper for `S0` and `S1` when the shifted coordinates are nonnegative
      have hcard_c01_pos : ∀ (c : Fin 3), c.val ≠ 2 →
          ∀ (u' v' : ℕ),
            (u : ℤ) - stepU (m + 1) c = (u' : ℤ) →
            (v : ℤ) - stepV (m + 1) c = (v' : ℤ) →
            ((S.filter fun b => b (Fin.last (m + 1)) = c).card : ℤ) = R_rec (m + 1) u' v' := by
        intro c hc u' v' hu' hv'
        rw [← ih (m + 1) (by omega) u' v']
        congr 1
        refine Finset.card_bij (fun b _ => Fin.init b) ?_ ?_ ?_
        · intro b hb
          simp only [S, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          have hsnoc : Fin.snoc (Fin.init b) c = b := by
            rw [← hb.2]; exact Fin.snoc_init_self b
          have hw := (isBallotWord_snoc_iff (Fin.init b) c).mp (hsnoc.symm ▸ hb.1.1)
          have hU := totalU_snoc (Fin.init b) c
          have hV := totalV_snoc (Fin.init b) c
          rw [hsnoc, hb.1.2.1] at hU
          rw [hsnoc, hb.1.2.2] at hV
          exact ⟨hw.1, by omega, by omega⟩
        · intro b1 hb1 b2 hb2 hEq
          simp only [Finset.mem_filter] at hb1 hb2
          rw [← Fin.snoc_init_self b1, ← Fin.snoc_init_self b2, hEq, hb1.2, hb2.2]
        · intro w hw
          simp only [ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨Fin.snoc w c, ?_, by simp⟩
          simp only [S, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.snoc_last, and_true]
          refine ⟨(isBallotWord_snoc_iff w c).mpr ⟨hw.1, fun _ h => hc h.2, by omega, by omega⟩,
            ?_, ?_⟩
          · rw [totalU_snoc, hw.2.1]; omega
          · rw [totalV_snoc, hw.2.2]; omega
      -- Helper when a shifted coordinate is negative (set is empty)
      have hcard_neg : ∀ (c : Fin 3),
          ((u : ℤ) - stepU (m + 1) c < 0 ∨ (v : ℤ) - stepV (m + 1) c < 0) →
          ((S.filter fun b => b (Fin.last (m + 1)) = c).card : ℤ) = 0 := by
        intro c hneg
        have hemp : S.filter (fun b => b (Fin.last (m + 1)) = c) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          simp only [S, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hsnoc : Fin.snoc (Fin.init b) c = b := by
            rw [← hb.2]; exact Fin.snoc_init_self b
          have hw := (isBallotWord_snoc_iff (Fin.init b) c).mp (hsnoc.symm ▸ hb.1.1)
          have hq := hw.1.2 (m + 1) (by omega) le_rfl
          have hU0 : (∑ t : Fin (m + 1), if t.val < m + 1 then stepU t.val (Fin.init b t) else 0) =
              totalU (Fin.init b) := by
            unfold totalU; exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
          have hV0 : (∑ t : Fin (m + 1), if t.val < m + 1 then stepV t.val (Fin.init b t) else 0) =
              totalV (Fin.init b) := by
            unfold totalV; exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
          rw [hU0, hV0] at hq
          have hU := totalU_snoc (Fin.init b) c
          have hV := totalV_snoc (Fin.init b) c
          rw [hsnoc, hb.1.2.1] at hU
          rw [hsnoc, hb.1.2.2] at hV
          omega
        rw [hemp]; simp
      -- Helper for `S2`: `|S2| = R_rec (m + 1) u' v' - R_rec m u v`
      have hcard_c2 : ∀ (u' v' : ℕ),
          (u : ℤ) - stepU (m + 1) 2 = (u' : ℤ) →
          (v : ℤ) - stepV (m + 1) 2 = (v' : ℤ) →
          (S2.card : ℤ) = R_rec (m + 1) u' v' - R_rec m u v := by
        intro u' v' hu' hv'
        let W := ballotWordsEnd (m + 1) u' v'
        let W0 := W.filter fun w => w (Fin.last m) = 0
        have hstep02U : stepU m 0 + stepU (m + 1) 2 = 0 := by
          simp only [stepU, dx, dy]
          by_cases hp : m % 2 = 0
          · have hp' : ¬((m + 1) % 2 = 0) := by omega
            rw [if_pos hp, if_neg hp']; norm_num
          · have hp' : (m + 1) % 2 = 0 := by omega
            rw [if_neg hp, if_pos hp']; norm_num
        have hstep02V : stepV m 0 + stepV (m + 1) 2 = 0 := by
          simp only [stepV, dx, dy]
          by_cases hp : m % 2 = 0
          · have hp' : ¬((m + 1) % 2 = 0) := by omega
            rw [if_pos hp, if_neg hp']; norm_num
          · have hp' : (m + 1) % 2 = 0 := by omega
            rw [if_neg hp, if_pos hp']; norm_num
        have hS2_eq : S2.card = (W \ W0).card := by
          refine Finset.card_bij (fun b _ => Fin.init b) ?_ ?_ ?_
          · intro b hb
            simp only [S2, S, ballotWordsEnd, W, W0, Finset.mem_sdiff, Finset.mem_filter,
              Finset.mem_univ, true_and] at hb ⊢
            have hsnoc : Fin.snoc (Fin.init b) 2 = b := by
              rw [← hb.2]; exact Fin.snoc_init_self b
            have hw := (isBallotWord_snoc_iff (Fin.init b) 2).mp (hsnoc.symm ▸ hb.1.1)
            have hU := totalU_snoc (Fin.init b) 2
            have hV := totalV_snoc (Fin.init b) 2
            rw [hsnoc, hb.1.2.1] at hU
            rw [hsnoc, hb.1.2.2] at hV
            have hlast_ne : Fin.init b (Fin.last m) ≠ 0 := by
              intro h0
              have hbad := hw.2.1 (by omega)
              apply hbad
              have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
              rw [hidx, h0]
              exact ⟨rfl, rfl⟩
            refine ⟨⟨hw.1, by omega, by omega⟩, fun h => hlast_ne h.2⟩
          · intro b1 hb1 b2 hb2 hEq
            simp only [S2, Finset.mem_filter] at hb1 hb2
            rw [← Fin.snoc_init_self b1, ← Fin.snoc_init_self b2, hEq, hb1.2, hb2.2]
          · intro w hw
            simp only [W, W0, ballotWordsEnd, Finset.mem_sdiff, Finset.mem_filter,
              Finset.mem_univ, true_and] at hw
            have hne0 : w (Fin.last m) ≠ 0 := fun h0 => hw.2 ⟨hw.1, h0⟩
            refine ⟨Fin.snoc w 2, ?_, by simp⟩
            simp only [S2, S, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.snoc_last, and_true]
            refine ⟨(isBallotWord_snoc_iff w 2).mpr ⟨hw.1.1, fun _ h => ?_, by omega, by omega⟩,
              ?_, ?_⟩
            · have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
              rw [hidx] at h
              exact hne0 (Fin.ext h.1)
            · rw [totalU_snoc, hw.1.2.1]; omega
            · rw [totalV_snoc, hw.1.2.2]; omega
        have hW0_eq : W0.card = (ballotWordsEnd m u v).card := by
          refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
          · intro w hw
            simp only [W0, W, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hsnoc : Fin.snoc (Fin.init w) 0 = w := by
              rw [← hw.2]; exact Fin.snoc_init_self w
            have hz := (isBallotWord_snoc_iff (Fin.init w) 0).mp (hsnoc.symm ▸ hw.1.1)
            have hU := totalU_snoc (Fin.init w) 0
            have hV := totalV_snoc (Fin.init w) 0
            rw [hsnoc, hw.1.2.1] at hU
            rw [hsnoc, hw.1.2.2] at hV
            exact ⟨hz.1, by omega, by omega⟩
          · intro w1 hw1 w2 hw2 hEq
            simp only [W0, Finset.mem_filter] at hw1 hw2
            rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, hEq, hw1.2, hw2.2]
          · intro z hz
            simp only [ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            refine ⟨Fin.snoc z 0, ?_, by simp⟩
            simp only [W0, W, ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.snoc_last, and_true]
            refine ⟨(isBallotWord_snoc_iff z 0).mpr ⟨hz.1, fun _ h => by simp at h, by omega, by omega⟩,
              ?_, ?_⟩
            · rw [totalU_snoc, hz.2.1]; omega
            · rw [totalV_snoc, hz.2.2]; omega
        have hsub : W0 ⊆ W := Finset.filter_subset _ W
        have hle : W0.card ≤ W.card := Finset.card_le_card hsub
        rw [hS2_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub hle, hW0_eq,
          ih (m + 1) (by omega) u' v', ih m (by omega) u v]
      -- Combine S0, S1, S2 according to parity of `m + 1`
      have hpartZ : (S.card : ℤ) = (S0.card : ℤ) + (S1.card : ℤ) + (S2.card : ℤ) := by
        exact_mod_cast hpart
      change (S.card : ℤ) = R_rec (m + 2) u v
      rw [hpartZ, R_rec]
      by_cases hp : (m + 1) % 2 = 0
      · rw [if_pos hp]
        have hs0U : stepU (m + 1) 0 = 1 := by simp [stepU, hp, dx]
        have hs0V : stepV (m + 1) 0 = 0 := by simp [stepV, hp, dy]
        have hs1U : stepU (m + 1) 1 = -1 := by simp [stepU, hp, dx]
        have hs1V : stepV (m + 1) 1 = 1 := by simp [stepV, hp, dy]
        have hs2U : stepU (m + 1) 2 = 0 := by simp [stepU, hp, dx]
        have hs2V : stepV (m + 1) 2 = -1 := by simp [stepV, hp, dy]
        have hS0 : (S0.card : ℤ) = if 1 ≤ u then R_rec (m + 1) (u - 1) v else 0 := by
          split_ifs with hu
          · exact hcard_c01_pos 0 (by decide) (u - 1) v (by rw [hs0U]; omega) (by rw [hs0V]; omega)
          · exact hcard_neg 0 (Or.inl (by rw [hs0U]; omega))
        have hS1 : (S1.card : ℤ) = if 1 ≤ v then R_rec (m + 1) (u + 1) (v - 1) else 0 := by
          split_ifs with hv
          · exact hcard_c01_pos 1 (by decide) (u + 1) (v - 1) (by rw [hs1U]; omega) (by rw [hs1V]; omega)
          · exact hcard_neg 1 (Or.inr (by rw [hs1V]; omega))
        have hS2 : (S2.card : ℤ) = R_rec (m + 1) u (v + 1) - R_rec m u v :=
          hcard_c2 u (v + 1) (by rw [hs2U]; omega) (by rw [hs2V]; omega)
        rw [hS0, hS1, hS2]; ring
      · rw [if_neg hp]
        have hs0U : stepU (m + 1) 0 = 0 := by simp [stepU, hp, dy]
        have hs0V : stepV (m + 1) 0 = 1 := by simp [stepV, hp, dx]
        have hs1U : stepU (m + 1) 1 = 1 := by simp [stepU, hp, dy]
        have hs1V : stepV (m + 1) 1 = -1 := by simp [stepV, hp, dx]
        have hs2U : stepU (m + 1) 2 = -1 := by simp [stepU, hp, dy]
        have hs2V : stepV (m + 1) 2 = 0 := by simp [stepV, hp, dx]
        have hS0 : (S0.card : ℤ) = if 1 ≤ v then R_rec (m + 1) u (v - 1) else 0 := by
          split_ifs with hv
          · exact hcard_c01_pos 0 (by decide) u (v - 1) (by rw [hs0U]; omega) (by rw [hs0V]; omega)
          · exact hcard_neg 0 (Or.inr (by rw [hs0V]; omega))
        have hS1 : (S1.card : ℤ) = if 1 ≤ u then R_rec (m + 1) (u - 1) (v + 1) else 0 := by
          split_ifs with hu
          · exact hcard_c01_pos 1 (by decide) (u - 1) (v + 1) (by rw [hs1U]; omega) (by rw [hs1V]; omega)
          · exact hcard_neg 1 (Or.inl (by rw [hs1U]; omega))
        have hS2 : (S2.card : ℤ) = R_rec (m + 1) (u + 1) v - R_rec m u v :=
          hcard_c2 (u + 1) v (by rw [hs2U]; omega) (by rw [hs2V]; omega)
        rw [hS0, hS1, hS2]; ring

private lemma stepU_le_one (t : ℕ) (c : Fin 3) : stepU t c ≤ 1 := by
  simp only [stepU, dx, dy]; split_ifs <;> omega

private lemma stepV_le_one (t : ℕ) (c : Fin 3) : stepV t c ≤ 1 := by
  simp only [stepV, dx, dy]; split_ifs <;> omega

private lemma totalU_le (n : ℕ) (b : Fin n → Fin 3) : totalU b ≤ (n : ℤ) := by
  unfold totalU
  calc ∑ t : Fin n, stepU t.val (b t) ≤ ∑ _t : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum fun t _ => stepU_le_one t.val (b t)
    _ = (n : ℤ) := by simp

private lemma totalV_le (n : ℕ) (b : Fin n → Fin 3) : totalV b ≤ (n : ℤ) := by
  unfold totalV
  calc ∑ t : Fin n, stepV t.val (b t) ≤ ∑ _t : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum fun t _ => stepV_le_one t.val (b t)
    _ = (n : ℤ) := by simp

private lemma totalUV_nonneg {n : ℕ} {b : Fin n → Fin 3} (hb : IsBallotWord b) :
    0 ≤ totalU b ∧ 0 ≤ totalV b := by
  cases n with
  | zero => simp [totalU, totalV]
  | succ m =>
    have h := hb.2 (m + 1) (by omega) le_rfl
    have hU : (∑ t : Fin (m + 1), if t.val < m + 1 then stepU t.val (b t) else 0) = totalU b := by
      unfold totalU; exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
    have hV : (∑ t : Fin (m + 1), if t.val < m + 1 then stepV t.val (b t) else 0) = totalV b := by
      unfold totalV; exact Finset.sum_congr rfl fun t _ => if_pos t.isLt
    rwa [hU, hV] at h

private lemma R_rec_eq_zero_of_gt (n u v : ℕ) (h : n < u ∨ n < v) : R_rec n u v = 0 := by
  rw [← ballotWordsEnd_card]
  have hemp : ballotWordsEnd n u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hU := totalU_le n b
    have hV := totalV_le n b
    omega
  rw [hemp]; simp

private lemma ballotCount3_eq_sum_R_rec (n : ℕ) :
    (ballotCount3 n : ℤ) =
      ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1), R_rec n u v := by
  have hcard : ballotCount3 n = (Finset.univ.filter (fun b : Fin n → Fin 3 => IsBallotWord b)).card := by
    unfold ballotCount3
    rw [Nat.card_congr (fib_to_word_equiv n), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hbiU : Finset.univ.filter (fun b : Fin n → Fin 3 => IsBallotWord b) =
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
        (fun p => ballotWordsEnd n p.1 p.2) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_range, ballotWordsEnd]
    constructor
    · intro hb
      have hnn := totalUV_nonneg hb
      have hU := totalU_le n b
      have hV := totalV_le n b
      have hUeq : ((totalU b).toNat : ℤ) = totalU b := Int.toNat_of_nonneg hnn.1
      have hVeq : ((totalV b).toNat : ℤ) = totalV b := Int.toNat_of_nonneg hnn.2
      refine ⟨((totalU b).toNat, (totalV b).toNat), ⟨by omega, by omega⟩, hb, hUeq.symm, hVeq.symm⟩
    · rintro ⟨_, _, hb, _, _⟩
      exact hb
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.range (n + 1) ×ˢ Finset.range (n + 1)) : Set (ℕ × ℕ))
      (fun p => ballotWordsEnd n p.1 p.2) := by
    intro p1 _ p2 _ hne
    refine Finset.disjoint_left.mpr fun b h1 h2 => hne ?_
    simp only [ballotWordsEnd, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext (by omega) (by omega)
  rw [hbiU, Finset.card_biUnion hdisj, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ballotWordsEnd_card n u v

/-! ### Step 2: One-variable specialization (`N_val` and `W_val`) -/

private noncomputable def iv (p : Prop) : ℤ := if p then 1 else 0

private noncomputable def N_int (u v k : ℤ) : ℤ :=
  iv (k = u + v + 2) - iv (k = u + 1) - iv (k = v + 1) -
  iv (k = -(u + v + 2)) + iv (k = -(u + 1)) + iv (k = -(v + 1))

private noncomputable def N_val (u v : ℕ) (k : ℤ) : ℤ := N_int (u : ℤ) (v : ℤ) k

private noncomputable def W_val : ℕ → ℤ → ℤ
  | 0, k => iv (k = 0)
  | 1, k => iv (k = -1) + iv (k = 0) + iv (k = 1)
  | n + 2, k =>
      W_val (n + 1) (k - 1) + W_val (n + 1) k + W_val (n + 1) (k + 1) - W_val n k

private lemma N_int_neg_one_left (v k : ℤ) : N_int (-1) v k = 0 := by
  unfold N_int iv
  have h1 : (-1 : ℤ) + v + 2 = v + 1 := by ring
  have h2 : (-1 : ℤ) + 1 = 0 := by ring
  have h3 : -(0 : ℤ) = 0 := by ring
  rw [h1, h2, h3]; ring

private lemma N_int_neg_one_right (u k : ℤ) : N_int u (-1) k = 0 := by
  unfold N_int iv
  have h1 : u + (-1 : ℤ) + 2 = u + 1 := by ring
  have h2 : (-1 : ℤ) + 1 = 0 := by ring
  have h3 : -(0 : ℤ) = 0 := by ring
  rw [h1, h2, h3]; ring

private lemma N_int_symm (u v k : ℤ) : N_int u v k = N_int v u k := by
  unfold N_int
  rw [show u + v + 2 = v + u + 2 by ring]
  ring

private lemma N_int_step (u v k : ℤ) :
    N_int u v (k - 1) + N_int u v k + N_int u v (k + 1) =
      N_int (u + 1) v k + N_int (u - 1) (v + 1) k + N_int u (v - 1) k := by
  have hsub : ∀ a : ℤ, (k - 1 = a) ↔ (k = a + 1) := fun a => by omega
  have hadd : ∀ a : ℤ, (k + 1 = a) ↔ (k = a - 1) := fun a => by omega
  unfold N_int
  simp only [hsub, hadd]
  have l1 : u + v + 2 + 1 = u + v + 3 := by ring
  have l2 : u + 1 + 1 = u + 2 := by ring
  have l3 : v + 1 + 1 = v + 2 := by ring
  have l4 : -(u + v + 2) + 1 = -u - v - 1 := by ring
  have l5 : -(u + 1) + 1 = -u := by ring
  have l6 : -(v + 1) + 1 = -v := by ring
  have l7 : -(u + v + 2) = -u - v - 2 := by ring
  have l8 : -(u + 1) = -u - 1 := by ring
  have l9 : -(v + 1) = -v - 1 := by ring
  have l10 : u + v + 2 - 1 = u + v + 1 := by ring
  have l11 : u + 1 - 1 = u := by ring
  have l12 : v + 1 - 1 = v := by ring
  have l13 : -(u + v + 2) - 1 = -u - v - 3 := by ring
  have l14 : -(u + 1) - 1 = -u - 2 := by ring
  have l15 : -(v + 1) - 1 = -v - 2 := by ring
  have r1 : u + 1 + v + 2 = u + v + 3 := by ring
  have r2 : -(u + v + 3) = -u - v - 3 := by ring
  have r3 : -(u + 2) = -u - 2 := by ring
  have r4 : u - 1 + (v + 1) + 2 = u + v + 2 := by ring
  have r5 : u - 1 + 1 = u := by ring
  have r6 : -(u + v + 2) = -u - v - 2 := by ring
  have r7 : -u = -u := rfl
  have r8 : -(v + 2) = -v - 2 := by ring
  have r9 : u + (v - 1) + 2 = u + v + 1 := by ring
  have r10 : v - 1 + 1 = v := by ring
  have r11 : -(u + v + 1) = -u - v - 1 := by ring
  rw [l1, l2, l3, l4, l5, l6, l10, l11, l12, l13, l14, l15,
    r1, r2, r3, r4, r5, r8, r9, r10, r11, l7, l8, l9]
  ring

private lemma N_val_step_even (u v : ℕ) (k : ℤ) :
    N_val u v (k - 1) + N_val u v k + N_val u v (k + 1) =
      N_val (u + 1) v k +
      (if 1 ≤ u then N_val (u - 1) (v + 1) k else 0) +
      (if 1 ≤ v then N_val u (v - 1) k else 0) := by
  unfold N_val
  rw [N_int_step]
  have h1 : N_int ((u : ℤ) + 1) (v : ℤ) k = N_int ((u + 1 : ℕ) : ℤ) (v : ℤ) k := by push_cast; rfl
  have h2 : N_int ((u : ℤ) - 1) ((v : ℤ) + 1) k =
      if 1 ≤ u then N_int ((u - 1 : ℕ) : ℤ) ((v + 1 : ℕ) : ℤ) k else 0 := by
    split_ifs with hu
    · have hu' : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
      have hv' : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by omega
      rw [hu', hv']
    · have hu0 : u = 0 := by omega
      subst hu0; simpa using N_int_neg_one_left ((v : ℤ) + 1) k
  have h3 : N_int (u : ℤ) ((v : ℤ) - 1) k =
      if 1 ≤ v then N_int (u : ℤ) ((v - 1 : ℕ) : ℤ) k else 0 := by
    split_ifs with hv
    · have hv' : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
      rw [hv']
    · have hv0 : v = 0 := by omega
      subst hv0; simpa using N_int_neg_one_right (u : ℤ) k
  rw [h1, h2, h3]

private lemma N_val_step_odd (u v : ℕ) (k : ℤ) :
    N_val u v (k - 1) + N_val u v k + N_val u v (k + 1) =
      N_val u (v + 1) k +
      (if 1 ≤ v then N_val (u + 1) (v - 1) k else 0) +
      (if 1 ≤ u then N_val (u - 1) v k else 0) := by
  have h := N_val_step_even v u k
  simp only [N_val] at h ⊢
  rw [N_int_symm (u : ℤ) (v : ℤ), N_int_symm (u : ℤ) (v : ℤ), N_int_symm (u : ℤ) (v : ℤ)]
  rw [h]
  congr 1
  · congr 1
    · exact N_int_symm _ _ _
    · split_ifs <;> [exact N_int_symm _ _ _; rfl]
  · split_ifs <;> [exact N_int_symm _ _ _; rfl]

private noncomputable def S_sum (n : ℕ) (k : ℤ) : ℤ :=
  ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1), R_rec n u v * N_val u v k

private lemma S_sum_extend (n M : ℕ) (hM : n ≤ M) (k : ℤ) :
    (∑ u ∈ Finset.range (M + 1), ∑ v ∈ Finset.range (M + 1), R_rec n u v * N_val u v k) =
      S_sum n k := by
  unfold S_sum
  have hsub : Finset.range (n + 1) ⊆ Finset.range (M + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_subset hsub]
    intro v _ hvn
    rw [R_rec_eq_zero_of_gt n u v (Or.inr (by simp only [Finset.mem_range] at hvn; omega)),
      zero_mul]
  · intro u _ hun
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [R_rec_eq_zero_of_gt n u v (Or.inl (by simp only [Finset.mem_range] at hun; omega)),
      zero_mul]

private lemma S_sum_rec (m : ℕ) (k : ℤ) :
    S_sum (m + 2) k =
      S_sum (m + 1) (k - 1) + S_sum (m + 1) k + S_sum (m + 1) (k + 1) - S_sum m k := by
  unfold S_sum
  have hR : ∀ u v : ℕ, R_rec (m + 2) u v * N_val u v k =
      if (m + 1) % 2 = 0 then
        ((if 1 ≤ u then R_rec (m + 1) (u - 1) v else 0) * N_val u v k +
         (if 1 ≤ v then R_rec (m + 1) (u + 1) (v - 1) else 0) * N_val u v k +
         R_rec (m + 1) u (v + 1) * N_val u v k) - R_rec m u v * N_val u v k
      else
        ((if 1 ≤ v then R_rec (m + 1) u (v - 1) else 0) * N_val u v k +
         (if 1 ≤ u then R_rec (m + 1) (u - 1) (v + 1) else 0) * N_val u v k +
         R_rec (m + 1) (u + 1) v * N_val u v k) - R_rec m u v * N_val u v k := by
    intro u v; rw [R_rec]; split_ifs <;> ring
  have htail : (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), R_rec m u v * N_val u v k) =
      S_sum m k := S_sum_extend m (m + 2) (by omega) k
  have hsum_add : ∀ f g : ℕ → ℕ → ℤ,
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), (f u v - g u v)) =
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), f u v) -
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), g u v) := by
    intro f g; simp only [Finset.sum_sub_distrib]
  -- Reindexing helper lemmas
  have hidx_u_minus : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3),
        (if 1 ≤ u then F (u - 1) v else 0) * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2), F a b * N_val (a + 1) b k := by
    intro F hF
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_range_succ]
    have hz : F a (m + 2) = 0 := hF a (m + 2) (Or.inr (by omega))
    simp [hz]
  have hidx_v_minus : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3),
        (if 1 ≤ v then F u (v - 1) else 0) * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2), F a b * N_val a (b + 1) k := by
    intro F hF
    rw [Finset.sum_range_succ]
    have hlast : (∑ v ∈ Finset.range (m + 3), (if 1 ≤ v then F (m + 2) (v - 1) else 0) * N_val (m + 2) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by split_ifs <;> simp [hF (m + 2) (v - 1) (Or.inl (by omega))]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ']
    simp
  have hidx_u_plus : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), F (u + 1) v * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
        F a b * (if 1 ≤ a then N_val (a - 1) b k else 0) := by
    intro F hF
    rw [Finset.sum_range_succ]
    have hlast : (∑ v ∈ Finset.range (m + 3), F (m + 3) v * N_val (m + 2) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hF (m + 3) v (Or.inl (by omega))]
    rw [hlast, add_zero]
    rw [Finset.sum_range_succ]
    have hlast2 : (∑ v ∈ Finset.range (m + 3), F (m + 2) v * N_val (m + 1) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hF (m + 2) v (Or.inl (by omega))]
    rw [hlast2, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    symm
    rw [Finset.sum_range_succ]
    have hz : F (a + 1) (m + 2) = 0 := hF (a + 1) (m + 2) (Or.inr (by omega))
    simp [hz]
  have hidx_v_plus : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3), F u (v + 1) * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
        F a b * (if 1 ≤ b then N_val a (b - 1) k else 0) := by
    intro F hF
    rw [Finset.sum_range_succ]
    have hlast : (∑ v ∈ Finset.range (m + 3), F (m + 2) (v + 1) * N_val (m + 2) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hF (m + 2) (v + 1) (Or.inl (by omega))]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ]
    have h1 : F a (m + 3) = 0 := hF a (m + 3) (Or.inr (by omega))
    rw [h1, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    have h2 : F a (m + 2) = 0 := hF a (m + 2) (Or.inr (by omega))
    rw [h2, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp
  have hidx_uv_1 : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3),
        (if 1 ≤ v then F (u + 1) (v - 1) else 0) * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
        F a b * (if 1 ≤ a then N_val (a - 1) (b + 1) k else 0) := by
    intro F hF
    rw [Finset.sum_range_succ]
    have hlast : (∑ v ∈ Finset.range (m + 3), (if 1 ≤ v then F (m + 3) (v - 1) else 0) * N_val (m + 2) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by split_ifs <;> simp [hF (m + 3) (v - 1) (Or.inl (by omega))]
    rw [hlast, add_zero]
    rw [Finset.sum_range_succ]
    have hlast2 : (∑ v ∈ Finset.range (m + 3), (if 1 ≤ v then F (m + 2) (v - 1) else 0) * N_val (m + 1) v k) = 0 :=
      Finset.sum_eq_zero fun v _ => by split_ifs <;> simp [hF (m + 2) (v - 1) (Or.inl (by omega))]
    rw [hlast2, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    symm
    rw [Finset.sum_range_succ']
    simp
  have hidx_uv_2 : ∀ (F : ℕ → ℕ → ℤ),
      (∀ a b, m + 1 < a ∨ m + 1 < b → F a b = 0) →
      (∑ u ∈ Finset.range (m + 3), ∑ v ∈ Finset.range (m + 3),
        (if 1 ≤ u then F (u - 1) (v + 1) else 0) * N_val u v k) =
      ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
        F a b * (if 1 ≤ b then N_val (a + 1) (b - 1) k else 0) := by
    intro F hF
    rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [show 1 ≤ a + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    have h1 : F a (m + 3) = 0 := hF a (m + 3) (Or.inr (by omega))
    rw [h1, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    have h2 : F a (m + 2) = 0 := hF a (m + 2) (Or.inr (by omega))
    rw [h2, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp
  have hR_zero : ∀ a b, m + 1 < a ∨ m + 1 < b → R_rec (m + 1) a b = 0 :=
    fun a b h => R_rec_eq_zero_of_gt (m + 1) a b h
  simp_rw [hR]
  by_cases hp : (m + 1) % 2 = 0
  · simp only [hp, ↓reduceIte]
    rw [hsum_add, htail]
    simp only [Finset.sum_add_distrib]
    rw [hidx_u_minus _ hR_zero, hidx_uv_1 _ hR_zero, hidx_v_plus _ hR_zero]
    congr 1
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← N_val_step_even a b k]
  · simp only [hp, ↓reduceIte]
    rw [hsum_add, htail]
    simp only [Finset.sum_add_distrib]
    rw [hidx_v_minus _ hR_zero, hidx_uv_2 _ hR_zero, hidx_u_plus _ hR_zero]
    congr 1
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← N_val_step_odd a b k]

private lemma S_sum_eq_W_comb :
    ∀ n : ℕ, ∀ k : ℤ,
      S_sum n k =
        W_val n (k - 2) - 2 * W_val n (k - 1) + 2 * W_val n (k + 1) - W_val n (k + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    match n with
    | 0 =>
      simp only [S_sum, Finset.sum_range_one, R_rec, and_self, ↓reduceIte, one_mul,
        N_val, N_int, W_val, Nat.cast_zero, zero_add]
      have e1 : (k - 2 = 0) ↔ (k = 2) := by omega
      have e2 : (k - 1 = 0) ↔ (k = 1) := by omega
      have e3 : (k + 1 = 0) ↔ (k = -1) := by omega
      have e4 : (k + 2 = 0) ↔ (k = -2) := by omega
      simp only [e1, e2, e3, e4]; ring
    | 1 =>
      simp only [S_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        R_rec, Nat.zero_ne_one, one_ne_zero, false_and, and_false, and_self, ↓reduceIte,
        zero_mul, one_mul, add_zero, N_val, N_int, W_val, Nat.cast_zero, Nat.cast_one]
      have c1 : (1 : ℤ) + 2 = 3 := by ring
      have c2 : (1 : ℤ) + 1 = 2 := by ring
      rw [c1, c2]
      have h1 : (k - 2 = -1) ↔ (k = 1) := by omega
      have h2 : (k - 2 = 0) ↔ (k = 2) := by omega
      have h3 : (k - 2 = 1) ↔ (k = 3) := by omega
      have h4 : (k - 1 = -1) ↔ (k = 0) := by omega
      have h5 : (k - 1 = 0) ↔ (k = 1) := by omega
      have h6 : (k - 1 = 1) ↔ (k = 2) := by omega
      have h7 : (k + 1 = -1) ↔ (k = -2) := by omega
      have h8 : (k + 1 = 0) ↔ (k = -1) := by omega
      have h9 : (k + 1 = 1) ↔ (k = 0) := by omega
      have h10 : (k + 2 = -1) ↔ (k = -3) := by omega
      have h11 : (k + 2 = 0) ↔ (k = -2) := by omega
      have h12 : (k + 2 = 1) ↔ (k = -1) := by omega
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]; ring
    | m + 2 =>
      rw [S_sum_rec, ih (m + 1) (by omega) (k - 1), ih (m + 1) (by omega) k,
        ih (m + 1) (by omega) (k + 1), ih m (by omega) k]
      simp only [W_val]
      have a1 : k - 1 - 2 = k - 2 - 1 := by ring
      have a2 : k - 1 - 1 = k - 2 := by ring
      have a3 : k - 1 + 1 = k := by ring
      have a4 : k - 1 + 2 = k + 1 := by ring
      have a5 : k + 1 - 2 = k - 1 := by ring
      have a6 : k + 1 - 1 = k := by ring
      have a7 : k + 1 + 1 = k + 2 := by ring
      have a8 : k + 1 + 2 = k + 2 + 1 := by ring
      have a9 : k - 2 + 1 = k - 1 := by ring
      have a10 : k + 2 - 1 = k + 1 := by ring
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      ring

/-! ### Step 3: Positive-power extraction (`ballotCount3 n = W_val n 0 - W_val n 2`) -/

private lemma W_val_neg : ∀ n : ℕ, ∀ k : ℤ, W_val n (-k) = W_val n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    match n with
    | 0 =>
      simp [W_val, iv]
    | 1 =>
      simp only [W_val, iv]
      have h1 : (-k = -1) ↔ (k = 1) := by omega
      have h2 : (-k = 0) ↔ (k = 0) := by omega
      have h3 : (-k = 1) ↔ (k = -1) := by omega
      simp only [h1, h2, h3]; ring
    | m + 2 =>
      simp only [W_val]
      rw [show -k - 1 = -(k + 1) by ring, show -k + 1 = -(k - 1) by ring]
      rw [ih (m + 1) (by omega) (k + 1), ih (m + 1) (by omega) k,
        ih (m + 1) (by omega) (k - 1), ih m (by omega) k]
      ring

private lemma W_val_eq_zero_of_gt :
    ∀ n : ℕ, ∀ k : ℤ, (n : ℤ) < |k| → W_val n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    match n with
    | 0 =>
      simp only [W_val, iv]
      have h0 : k ≠ 0 := by rcases lt_abs.mp hk with h | h <;> omega
      rw [if_neg h0]
    | 1 =>
      simp only [W_val, iv]
      have h1 : k ≠ -1 := by rcases lt_abs.mp hk with h | h <;> omega
      have h2 : k ≠ 0 := by rcases lt_abs.mp hk with h | h <;> omega
      have h3 : k ≠ 1 := by rcases lt_abs.mp hk with h | h <;> omega
      rw [if_neg h1, if_neg h2, if_neg h3]; ring
    | m + 2 =>
      simp only [W_val]
      have h1 : ((m + 1 : ℕ) : ℤ) < |k - 1| := by
        rcases lt_abs.mp hk with h | h
        · exact lt_abs.mpr (Or.inl (by push_cast at h ⊢; omega))
        · exact lt_abs.mpr (Or.inr (by push_cast at h ⊢; omega))
      have h2 : ((m + 1 : ℕ) : ℤ) < |k| := by
        rcases lt_abs.mp hk with h | h
        · exact lt_abs.mpr (Or.inl (by push_cast at h ⊢; omega))
        · exact lt_abs.mpr (Or.inr (by push_cast at h ⊢; omega))
      have h3 : ((m + 1 : ℕ) : ℤ) < |k + 1| := by
        rcases lt_abs.mp hk with h | h
        · exact lt_abs.mpr (Or.inl (by push_cast at h ⊢; omega))
        · exact lt_abs.mpr (Or.inr (by push_cast at h ⊢; omega))
      have h4 : (m : ℤ) < |k| := by
        rcases lt_abs.mp hk with h | h
        · exact lt_abs.mpr (Or.inl (by push_cast at h ⊢; omega))
        · exact lt_abs.mpr (Or.inr (by push_cast at h ⊢; omega))
      rw [ih (m + 1) (by omega) (k - 1) h1, ih (m + 1) (by omega) k h2,
        ih (m + 1) (by omega) (k + 1) h3, ih m (by omega) k h4]
      ring

private lemma sum_iv_range (M : ℕ) (a : ℤ) :
    (∑ j ∈ Finset.range M, iv ((j : ℤ) + 1 = a)) =
      if 1 ≤ a ∧ a ≤ (M : ℤ) then 1 else 0 := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [if_neg (by omega)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold iv
    split_ifs <;> omega

private lemma sum_N_val_pos (n u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) :
    (∑ j ∈ Finset.range (2 * n + 2), N_val u v ((j : ℤ) + 1)) = -1 := by
  simp only [N_val, N_int, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_iv_range]
  have hM : ((2 * n + 2 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
  rw [hM]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

private lemma ballotCount3_eq_W_diff (n : ℕ) :
    (ballotCount3 n : ℤ) = W_val n 0 - W_val n 2 := by
  have hLHS : (∑ j ∈ Finset.range (2 * n + 2), S_sum n ((j : ℤ) + 1)) = -(ballotCount3 n : ℤ) := by
    rw [ballotCount3_eq_sum_R_rec]
    simp only [S_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ u ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (2 * n + 2), ∑ v ∈ Finset.range (n + 1), R_rec n u v * N_val u v ((j : ℤ) + 1)) =
        ∑ v ∈ Finset.range (n + 1), (-R_rec n u v) := by
      intro u hu
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.mul_sum, sum_N_val_pos n u v (by simp only [Finset.mem_range] at hu; omega)
        (by simp only [Finset.mem_range] at hv; omega)]
      ring
    rw [Finset.sum_congr rfl hswap]
    simp only [Finset.sum_neg_distrib]
  have hRHS : (∑ j ∈ Finset.range (2 * n + 2), S_sum n ((j : ℤ) + 1)) = W_val n 2 - W_val n 0 := by
    let g : ℕ → ℤ := fun j =>
      W_val n ((j : ℤ) - 1) - W_val n (j : ℤ) - W_val n ((j : ℤ) + 1) + W_val n ((j : ℤ) + 2)
    have hterm : ∀ j : ℕ, S_sum n ((j : ℤ) + 1) = g j - g (j + 1) := by
      intro j
      rw [S_sum_eq_W_comb]
      dsimp only [g]
      push_cast
      have e1 : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by ring
      have e2 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
      have e3 : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
      have e4 : (j : ℤ) + 1 + 2 = (j : ℤ) + 3 := by ring
      rw [e1, e2, e3, e4]
      ring
    simp_rw [hterm]
    have htele : ∀ M : ℕ, (∑ j ∈ Finset.range M, (g j - g (j + 1))) = g 0 - g M := by
      intro M
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele (2 * n + 2)]
    have hg0 : g 0 = W_val n 2 - W_val n 0 := by
      dsimp only [g]
      have hneg : W_val n (-1) = W_val n 1 := by simpa using W_val_neg n 1
      norm_num
      rw [hneg]; ring
    have hgM : g (2 * n + 2) = 0 := by
      dsimp only [g]
      rw [W_val_eq_zero_of_gt n _ (by push_cast; rw [abs_of_nonneg (by omega)]; omega),
          W_val_eq_zero_of_gt n _ (by push_cast; rw [abs_of_nonneg (by omega)]; omega),
          W_val_eq_zero_of_gt n _ (by push_cast; rw [abs_of_nonneg (by omega)]; omega),
          W_val_eq_zero_of_gt n _ (by push_cast; rw [abs_of_nonneg (by omega)]; omega)]
      ring
    rw [hg0, hgM, sub_zero]
  omega

/-! ### Step 4: Cauchy power recurrence for `a004148` -/

private def A_pow : ℕ → ℕ → ℕ
  | 0, n => a004148 n
  | m + 1, n => ∑ i ∈ Finset.range (n + 1), a004148 i * A_pow m (n - i)

private lemma a004148_zero : a004148 0 = 1 := by rw [a004148]

private lemma a004148_one : a004148 1 = 1 := by
  rw [a004148]; simp [a004148_zero]

private lemma A_pow_zero (m : ℕ) : A_pow m 0 = 1 := by
  induction m with
  | zero => exact a004148_zero
  | succ k ih => simp [A_pow, a004148_zero, ih]

private lemma A_pow_add_one_eq (m n : ℕ) :
    A_pow (m + 2) n = ∑ j ∈ Finset.range (n + 1), A_pow 1 j * A_pow m (n - j) := by
  -- Both sides equal `∑_{a + b ≤ n} a(a) * a(b) * A_pow m (n - a - b)`
  simp only [A_pow]
  have hLHS :
      (∑ i ∈ Finset.range (n + 1), a004148 i *
        ∑ b ∈ Finset.range (n - i + 1), a004148 b * A_pow m (n - i - b)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        a004148 p.1 * a004148 p.2 * A_pow m (n - (p.1 + p.2)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_range] at hi hb
      rw [if_pos (by omega), mul_assoc, Nat.sub_sub]
    · intro b hb1 hb2
      simp only [Finset.mem_range] at hi hb1 hb2
      rw [if_neg (by omega)]
  have hRHS :
      (∑ j ∈ Finset.range (n + 1),
        (∑ a ∈ Finset.range (j + 1), a004148 a * a004148 (j - a)) * A_pow m (n - j)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        a004148 p.1 * a004148 p.2 * A_pow m (n - (p.1 + p.2)) := by
    simp_rw [Finset.sum_mul]
    have hbij :
        (∑ j ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (j + 1),
          a004148 a * a004148 (j - a) * A_pow m (n - j)) =
        ∑ q ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (j + 1)),
          a004148 q.2 * a004148 (q.1 - q.2) * A_pow m (n - q.1) := by
      rw [Finset.sum_sigma]
    rw [hbij]
    refine Finset.sum_nbij (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro q1 hq1 q2 hq2 hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq1 hq2
      simp only [Prod.mk.injEq] at hEq
      cases q1; cases q2; dsimp at hq1 hq2 hEq
      have : _ = _ := hEq.1
      subst this
      congr 1; omega
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> dsimp <;> omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have : q.2 + (q.1 - q.2) = q.1 := by omega
      rw [this]
  rw [hLHS, hRHS]

private lemma a004148_step_A_pow (n : ℕ) :
    a004148 (n + 2) + a004148 n = a004148 (n + 1) + A_pow 1 n := by
  have hdef : a004148 (n + 2) =
      a004148 (n + 1) + ∑ k ∈ Finset.Icc 1 n, a004148 k * a004148 (n - k) := by
    conv_lhs => rw [a004148]
    simp only [Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dif_pos (Finset.mem_Icc.mp hk).2]
  have hpow : A_pow 1 n =
      a004148 n + ∑ k ∈ Finset.Icc 1 n, a004148 k * a004148 (n - k) := by
    simp only [A_pow]
    rw [Finset.sum_range_succ', Nat.sub_zero, a004148_zero, one_mul, add_comm]
    congr 1
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j1 _ j2 _ h; dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro j _; rfl
  omega

private lemma A_pow_rec (k r : ℕ) :
    A_pow (k + 1) (r + 2) + A_pow (k + 1) r =
      A_pow k (r + 2) + A_pow (k + 1) (r + 1) + A_pow (k + 2) r := by
  have h1 : A_pow (k + 1) (r + 2) =
      A_pow k (r + 2) + A_pow k (r + 1) +
        ∑ j ∈ Finset.range (r + 1), a004148 (j + 2) * A_pow k (r - j) := by
    conv_lhs => rw [A_pow]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, a004148_zero, one_mul, Nat.add_sub_add_right]
    have ha1 : a004148 (0 + 1) = 1 := a004148_one
    have e1 : r + 2 - 1 = r + 1 := by omega
    rw [ha1, one_mul, e1]
    have hsum : (∑ x ∈ Finset.range (r + 1), a004148 (x + 1 + 1) * A_pow k (r - x)) =
        ∑ j ∈ Finset.range (r + 1), a004148 (j + 2) * A_pow k (r - j) := rfl
    rw [hsum]; ring
  have h2 : A_pow (k + 1) (r + 1) =
      A_pow k (r + 1) + ∑ j ∈ Finset.range (r + 1), a004148 (j + 1) * A_pow k (r - j) := by
    conv_lhs => rw [A_pow]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, a004148_zero, one_mul]
    have hsum : (∑ x ∈ Finset.range (r + 1), a004148 (x + 1) * A_pow k (r + 1 - (x + 1))) =
        ∑ j ∈ Finset.range (r + 1), a004148 (j + 1) * A_pow k (r - j) :=
      Finset.sum_congr rfl fun j _ => by congr 2; omega
    rw [hsum]; ring
  have h3 : A_pow (k + 1) r = ∑ j ∈ Finset.range (r + 1), a004148 j * A_pow k (r - j) := by
    rw [A_pow]
  have h4 := A_pow_add_one_eq k r
  have hsum_eq :
      (∑ j ∈ Finset.range (r + 1), a004148 (j + 2) * A_pow k (r - j)) +
      (∑ j ∈ Finset.range (r + 1), a004148 j * A_pow k (r - j)) =
      (∑ j ∈ Finset.range (r + 1), a004148 (j + 1) * A_pow k (r - j)) +
      (∑ j ∈ Finset.range (r + 1), A_pow 1 j * A_pow k (r - j)) := by
    simp only [← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [a004148_step_A_pow j]
  rw [h1, h2, h3, h4]
  omega

private def P_seq (k n : ℕ) : ℤ :=
  if n < k then 0 else (A_pow k (n - k) : ℤ)

private lemma P_seq_zero_rec (n : ℕ) :
    P_seq 0 (n + 2) = P_seq 0 (n + 1) + P_seq 1 (n + 1) - P_seq 0 n := by
  simp only [P_seq, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    show ¬(n + 1 < 1) by omega, Nat.add_sub_cancel]
  have h := a004148_step_A_pow n
  have h0 : A_pow 0 (n + 2) = a004148 (n + 2) := rfl
  have h1 : A_pow 0 (n + 1) = a004148 (n + 1) := rfl
  have h2 : A_pow 0 n = a004148 n := rfl
  rw [h0, h1, h2]
  omega

private lemma P_seq_succ_rec (k n : ℕ) :
    P_seq (k + 1) (n + 2) =
      P_seq k (n + 1) + P_seq (k + 1) (n + 1) + P_seq (k + 2) (n + 1) - P_seq (k + 1) n := by
  unfold P_seq
  by_cases h1 : n + 1 < k
  · rw [if_pos (by omega), if_pos h1, if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring
  · by_cases h2 : n + 1 = k
    · subst h2
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp [A_pow_zero]
    · by_cases h3 : n = k
      · subst h3
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        have e1 : n + 2 - (n + 1) = 1 := by omega
        have e2 : n + 1 - n = 1 := by omega
        have e3 : n + 1 - (n + 1) = 0 := by omega
        rw [e1, e2, e3, A_pow, Finset.sum_range_succ, Finset.sum_range_one]
        simp [a004148_zero, a004148_one, A_pow_zero]
      · have hge : k + 1 ≤ n := by omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
        set r := n - (k + 1) with hr
        have e1 : n + 2 - (k + 1) = r + 2 := by omega
        have e2 : n + 1 - k = r + 2 := by omega
        have e3 : n + 1 - (k + 1) = r + 1 := by omega
        have e4 : n + 1 - (k + 2) = r := by omega
        rw [e1, e2, e3, e4]
        have hrec := A_pow_rec k r
        omega

private lemma W_diff_eq_P_seq :
    ∀ n k : ℕ, W_val n (k : ℤ) - W_val n ((k : ℤ) + 2) = P_seq k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    match n with
    | 0 =>
      cases k with
      | zero =>
        simp only [W_val, iv, P_seq, Nat.cast_zero, zero_add, lt_self_iff_false, ↓reduceIte,
          Nat.sub_zero, A_pow_zero]
        norm_num
      | succ k' =>
        simp only [W_val, iv, P_seq, show 0 < k' + 1 by omega, ↓reduceIte]
        rw [if_neg (by omega), if_neg (by omega)]; ring
    | 1 =>
      match k with
      | 0 =>
        simp only [W_val, iv, P_seq, Nat.cast_zero, zero_add, Nat.not_lt_zero, ↓reduceIte,
          Nat.sub_zero, A_pow, a004148_one]
        norm_num
      | 1 =>
        simp only [W_val, iv, P_seq, Nat.cast_one, lt_self_iff_false, ↓reduceIte,
          Nat.sub_self, A_pow_zero]
        norm_num
      | k' + 2 =>
        simp only [W_val, iv, P_seq, show 1 < k' + 2 by omega, ↓reduceIte]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
    | m + 2 =>
      cases k with
      | zero =>
        rw [P_seq_zero_rec, ← ih (m + 1) (by omega) 0, ← ih (m + 1) (by omega) 1,
            ← ih m (by omega) 0]
        simp only [W_val, Nat.cast_zero, Nat.cast_one, zero_add]
        have hneg : W_val (m + 1) (-1) = W_val (m + 1) 1 := by simpa using W_val_neg (m + 1) 1
        norm_num
        rw [hneg]; ring
      | succ k' =>
        rw [P_seq_succ_rec, ← ih (m + 1) (by omega) k', ← ih (m + 1) (by omega) (k' + 1),
            ← ih (m + 1) (by omega) (k' + 2), ← ih m (by omega) (k' + 1)]
        simp only [W_val]
        push_cast
        have e1 : (k' : ℤ) + 1 - 1 = (k' : ℤ) := by ring
        have e2 : (k' : ℤ) + 1 + 1 = (k' : ℤ) + 2 := by ring
        have e3 : (k' : ℤ) + 1 + 2 - 1 = (k' : ℤ) + 2 := by ring
        have e4 : (k' : ℤ) + 1 + 2 = (k' : ℤ) + 3 := by ring
        have e5 : (k' : ℤ) + 1 + 2 + 1 = (k' : ℤ) + 4 := by ring
        have e6 : (k' : ℤ) + 2 + 2 = (k' : ℤ) + 4 := by ring
        rw [e1, e3, e5, e2, e4, e6]; ring

theorem main_proof : ∀ n : ℕ, ballotCount3 n = a004148 n := by
  intro n
  have h1 := ballotCount3_eq_W_diff n
  have h2 := W_diff_eq_P_seq n 0
  simp only [Nat.cast_zero, zero_add, P_seq, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, A_pow] at h2
  have h3 : (ballotCount3 n : ℤ) = (a004148 n : ℤ) := h1.trans h2
  exact_mod_cast h3

end OMA.P_oeis_a364366

theorem OMA.solution : type_of% @OMA.S_oeis_a364366.main :=
  OMA.P_oeis_a364366.main_proof
