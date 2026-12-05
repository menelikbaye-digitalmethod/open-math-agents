import OMAReductions.R_oeis_a374645_R1

/-!
Credit: AI agents by Baris Ari

Keep an earlier term that shares a prime factor with the current term and has another prime
factor outside it. A sufficiently large multiple of the latter factor is an unused candidate.
After choosing the next term, its shared earlier term has the same property in reverse.
-/

namespace OMA.A374645Proof

open OMA.S_oeis_a374645

/-- A shared earlier term with a prime factor outside the current term. -/
private def HasWitness (l : List ℕ) : Prop :=
  ∃ t ∈ l.dropLast, 1 < Nat.gcd t (l.getLastD 0) ∧
    ∃ p, p.Prime ∧ p ∣ t ∧ ¬ p ∣ l.getLastD 0

/-- A prime from a witness gives a novel admissible number. -/
private lemma candidate_exists {l : List ℕ} (h : HasWitness l) :
    {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ Ok l m}.Nonempty := by
  obtain ⟨t, ht, hg, p, hp, hpt, hpx⟩ := h
  let x := l.getLastD 0
  let u := 1 + x * (l.sum + 1)
  have hx : 0 < x := Nat.pos_of_ne_zero fun he =>
    hpx (show p ∣ x from he.symm ▸ dvd_zero p)
  have hlarge : l.sum < p * u := by
    have hmul := Nat.le_mul_of_pos_left (l.sum + 1) hx
    exact (show l.sum < u by dsimp [u]; omega).trans_le (Nat.le_mul_of_pos_left u hp.pos)
  have hc : x.Coprime u :=
    (Nat.coprime_add_mul_left_right x 1 _).mpr (by simp)
  have hcp : x.Coprime p := (hp.coprime_iff_not_dvd.mpr hpx).symm
  have hpos : 0 < p * u := (Nat.zero_le _).trans_lt hlarge
  refine ⟨p * u, hpos, fun hm => ?_, hcp.mul_right hc, t, ht, hg, ?_⟩
  · exact (not_lt_of_ge (List.le_sum_of_mem hm)) hlarge
  · exact hp.one_lt.trans_le <| Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
      (Nat.dvd_gcd (dvd_mul_right p u) hpt)

/-- A selected candidate gives the next witness and preserves distinctness. -/
private lemma tab_spec (k : ℕ) : HasWitness (tab k) ∧ (tab k).Nodup := by
  induction k with
  | zero =>
    exact ⟨⟨6, by decide, by decide, 3, by decide, by decide, by decide⟩, by decide⟩
  | succ k ih =>
    let l := tab k
    let y := sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ Ok l m}
    have hy : 1 ≤ y ∧ y ∉ l ∧ Ok l y := Nat.sInf_mem (candidate_exists ih.1)
    obtain ⟨_, hnovel, hc, t, ht, htx, hyt⟩ := hy
    change HasWitness (l ++ [y]) ∧ (l ++ [y]).Nodup
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt htx)
    have hpx := hd.trans (Nat.gcd_dvd_right _ _)
    refine ⟨⟨t, ?_, ?_, p, hp, hd.trans (Nat.gcd_dvd_left _ _), ?_⟩, ?_⟩
    · simpa [List.dropLast_append_cons] using List.dropLast_subset l ht
    · simpa [List.getLastD_concat, Nat.gcd_comm] using hyt
    · rw [List.getLastD_concat]
      exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpx)
    · rw [← List.concat_eq_append]
      exact List.Nodup.concat hnovel ih.2

/-- The table gains one entry at each step. -/
private lemma tab_length (k : ℕ) : (tab k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih]

/-- Earlier tables are prefixes of later tables. -/
private lemma tab_prefix {i j : ℕ} (h : i ≤ j) : tab i <+: tab j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j hj ih => exact ih.trans ⟨[_], rfl⟩

end OMA.A374645Proof

open OMA.S_oeis_a374645 OMA.A374645Proof in
/-- Compare both entries in one table, which has no repetitions. -/
theorem OMA.solution : OMA.R_oeis_a374645_R1.H1 := by
  intro i j hi hj he
  let k := max i j
  have get (n : ℕ) (hn : n ≤ k) : a n = (tab k)[n - 1]'(by rw [tab_length]; omega) := by
    have hidx : n - 1 < (tab (n - 1)).length := by rw [tab_length]; omega
    rw [a, List.getD_eq_getElem _ _ hidx]
    exact (tab_prefix (show n - 1 ≤ k by omega)).getElem hidx
  rw [get i (le_max_left _ _), get j (le_max_right _ _)] at he
  have hidx := (tab_spec k).2.getElem_inj_iff.mp he
  omega
