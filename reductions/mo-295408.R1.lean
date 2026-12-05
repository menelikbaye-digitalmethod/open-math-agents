import OMAStatements.S_mo_295408

/-!
# Equal-block multiset partitions

Nate's question on MathOverflow distinguishes the classical count for distinct
entries from partitions of multisets with repeated entries. We express the
distinct-entry count as a factorial identity and compare its denominators by
induction. The second hypothesis is the comparison on repeated entries.

Source: https://mathoverflow.net/questions/295408
-/

-- Credit: @alexbesp18
namespace OMA.R_mo_295408_R1

open OMA.S_mo_295408

private theorem factorial_le_pow_pred (k x : ℕ) (hk : 0 < k) (hx : k ≤ x) :
    k.factorial ≤ x ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]
    · have hpred : k - 1 + 1 = k := by omega
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      calc
        (k + 1) * k.factorial ≤ x * x ^ (k - 1) :=
          Nat.mul_le_mul hx (ih (Nat.pos_of_ne_zero h) (by omega))
        _ = x ^ k := by rw [← pow_succ', hpred]

private theorem factorial_pow_pred_le {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    n.factorial ^ (m - 1) ≤ m.factorial ^ (n - 1) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hpred : m - 1 + 1 = m := by omega
    have hpow : n.factorial ^ m = n.factorial ^ (m - 1) * n.factorial := by
      rw [← pow_succ, hpred]
    rw [Nat.factorial_succ, mul_pow, Nat.add_sub_cancel, hpow]
    calc
      n.factorial ^ (m - 1) * n.factorial ≤
          m.factorial ^ (n - 1) * (m + 1) ^ (n - 1) :=
        Nat.mul_le_mul ih (factorial_le_pow_pred n (m + 1) hn (by omega))
      _ = (m + 1) ^ (n - 1) * m.factorial ^ (n - 1) := mul_comm _ _

private theorem denominator_le {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    m.factorial * n.factorial ^ m ≤ n.factorial * m.factorial ^ n := by
  have hnm : n.factorial ^ m = n.factorial ^ (m - 1) * n.factorial := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hmn : m.factorial ^ n = m.factorial ^ (n - 1) * m.factorial := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  rw [hnm, hmn]
  calc
    m.factorial * (n.factorial ^ (m - 1) * n.factorial) =
        (m.factorial * n.factorial) * n.factorial ^ (m - 1) := by ring
    _ ≤ (m.factorial * n.factorial) * m.factorial ^ (n - 1) :=
      Nat.mul_le_mul_left _ (factorial_pow_pred_le hn hm)
    _ = n.factorial * (m.factorial ^ (n - 1) * m.factorial) := by ring

/-- The denominator for the number of unordered equicardinal blocks in the
distinct-entry case, expressed as an integer product. -/
def H1 : Prop := ∀ (xs : List ℕ) (k b : ℕ), xs.Nodup → 0 < k → 0 < b →
    xs.length = k * b →
    countPartitions xs k b * (k.factorial * b.factorial ^ k) = xs.length.factorial

/-- The remaining comparison, for a list with a repeated entry. -/
def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), ¬ xs.Nodup →
    0 < n → n < m → xs.length = n * m →
    countPartitions xs n m ≤ countPartitions xs m n

theorem main : H1 → H2 → type_of% @OMA.S_mo_295408.main := by
  intro count repeated n m xs hn hnm hlen
  by_cases hxs : xs.Nodup
  · have hm : 0 < m := hn.trans hnm
    have hleft := count xs n m hxs hn hm hlen
    have hright := count xs m n hxs hm hn (hlen.trans (Nat.mul_comm _ _))
    have hmul : countPartitions xs n m * (m.factorial * n.factorial ^ m) ≤
        countPartitions xs m n * (m.factorial * n.factorial ^ m) := by
      calc
        _ ≤ countPartitions xs n m * (n.factorial * m.factorial ^ n) :=
          Nat.mul_le_mul_left _ (denominator_le hn hnm.le)
        _ = xs.length.factorial := hleft
        _ = _ := hright.symm
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · exact repeated n m xs hxs hn hnm hlen

end OMA.R_mo_295408_R1
