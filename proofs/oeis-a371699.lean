import OMAStatements.S_oeis_a371699

-- DuYeon
open OMA.S_oeis_a371699

private def descending (n : ℕ) := 1 < n ∧ ¬ n.Prime ∧ n ∣ concat 136 n.primeFactorsList.reverse

private instance (n : ℕ) : Decidable (descending n) := by unfold descending; infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371699.main) := by
  intro h
  have hn : {n | descending n}.Nonempty := ⟨342, (by decide +kernel : descending 342)⟩
  have hm : descending (a 136) := Nat.sInf_mem hn
  have hb : A371641 136 ≤ 105 := by
    apply Nat.sInf_le
    change 1 < 105 ∧ ¬ Nat.Prime 105 ∧ 105 ∣ concat 136 (Nat.primeFactorsList 105)
    decide +kernel
  have upper := (h 136 (by decide)).trans hb
  exact (show ∀ n < 106, ¬ descending n by decide +kernel) (a 136) (by omega) hm
