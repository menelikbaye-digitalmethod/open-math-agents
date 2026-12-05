import OMAStatements.S_oeis_a358208

/-!
The minimum-eligible choice in OEIS A358208 can be eliminated from the
conjecture. The monotonicity of the prefixes gives an equivalence between
covering all positive integers and recurrent divisibility of the ordinary
summatory aliquot function by each prime. The reverse implication is
included as `recurrence_necessary`, so the two arithmetic hypotheses
together are precisely as strong as the original target.
-/
namespace OMA.R_oeis_a358208_R1
open OMA.S_oeis_a358208

lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hl := ih h; simp only [List.sum_cons]; omega

lemma prefix_mono {u v x : ℕ} (huv : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => exact hx
  | succ d ih => exact List.mem_append_left _ (ih (by omega))

/-- At some finite stage, every value below m that ever occurs has appeared. -/
lemma finite_prefix (m : ℕ) : ∃ t, ∀ y < m, (∃ j, y ∈ terms j) → y ∈ terms t := by
  induction m with
  | zero => exact ⟨0,by omega⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases h : ∃ j, m ∈ terms j
    · obtain ⟨j,hj⟩ := h
      refine ⟨max t j,fun y hy hev => ?_⟩
      rcases Nat.lt_or_ge y m with hl | hh
      · exact prefix_mono (le_max_left _ _) (ht y hl hev)
      · have he : y=m := by omega
        exact he ▸ prefix_mono (le_max_right _ _) hj
    · refine ⟨t,fun y hy hev => ?_⟩
      by_cases hl : y < m
      · exact ht y hl hev
      · have he : y=m := by omega
        exact (h (he ▸ hev)).elim

/-- A positive multiple of p appears if p divides arbitrarily late aliquot totals. -/
theorem covers_multiples {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hrec : ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ p ∣ aliquotTotal N) : ∃ j, m ∈ terms j := by
  by_contra hmiss
  obtain ⟨T,hT⟩ := finite_prefix (m+1)
  obtain ⟨N,hN,hpN⟩ := hrec (T+3)
  let j := N-3
  have he : j+3=N := by dsimp [j];omega
  have hTj : T ≤ j := by omega
  let A : Set ℕ := {y | 1 ≤ y ∧ y ∉ terms j ∧ 1 < Nat.gcd y (aliquotTotal (j+3))}
  have hdm : p ∣ Nat.gcd m (aliquotTotal (j+3)) := Nat.dvd_gcd hpm (by rwa [he])
  have hmem : m ∈ A := ⟨hm,fun h => hmiss ⟨j,h⟩,
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hdm)⟩
  have hs : sInf A ∈ A := Nat.sInf_mem ⟨m,hmem⟩
  have hle : sInf A ≤ m := Nat.sInf_le hmem
  have happ : sInf A ∈ terms (j+1) := by
    rw [terms]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact hs.2.1 (prefix_mono hTj (hT _ (by omega) ⟨j+1,happ⟩))

/-- Conversely, occurrence of all positive integers forces every prime to divide
arbitrarily late totals, by looking for a sufficiently large power of the prime. -/
theorem recurrence_necessary
    (hall : ∀ m : ℕ, 1 ≤ m → ∃ j, m ∈ terms j) (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n := by
  let E := (terms B).sum+1
  let v := p^E
  have hvpos : 0 < v := pow_pos hp.pos _
  have hbig : (terms B).sum < v := by
    have hx : E < p^E := Nat.lt_pow_self hp.one_lt
    dsimp [v,E] at *;omega
  have hnold : v ∉ terms B := fun h => (not_le.mpr hbig) (member_le_sum _ h)
  have hev := hall v hvpos
  let t := Nat.find hev
  have hAt : v ∈ terms t := Nat.find_spec hev
  have hBt : B < t := by
    by_contra! hb
    exact hnold (prefix_mono hb hAt)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hnot : v ∉ terms j := Nat.find_min hev (show j < t by omega)
  rw [hj,terms,List.mem_append] at hAt
  rcases hAt with ha | ha
  · exact (hnot ha).elim
  let A : Set ℕ := {y | 1 ≤ y ∧ y ∉ terms j ∧ 1 < Nat.gcd y (aliquotTotal (j+3))}
  have heq : v = sInf A := List.mem_singleton.mp ha
  have hne : A.Nonempty := by
    by_contra hh
    have hz : A=∅ := Set.not_nonempty_iff_eq_empty.mp hh
    simp [hz] at heq
    omega
  have hvA : v ∈ A := heq ▸ Nat.sInf_mem hne
  refine ⟨j+3,by omega,?_⟩
  by_contra hbad
  have cop : p.Coprime (aliquotTotal (j+3)) := hp.coprime_iff_not_dvd.mpr hbad
  have hc : v.Coprime (aliquotTotal (j+3)) := cop.pow_left E
  exact (ne_of_gt hvA.2.2) hc

/-- Static congruences for the small prime moduli. -/
def H1 : Prop := ∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n

/-- Static congruences for all remaining prime moduli. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ p ∣ aliquotTotal n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358208.main := by
  intro hsmall hbig m hm
  by_cases ho : m=1
  · exact ⟨0,by simp [terms,ho]⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime ho
  refine covers_multiples hp hm (Nat.minFac_dvd _) ?_
  by_cases h : 7 ≤ p
  · exact hbig p hp h
  · have hh : p ∈ ({2,3,5} : Finset ℕ) := by
      have hh : p ≤ 6 := by omega
      interval_cases p <;> norm_num at *
    exact hsmall p hh

end OMA.R_oeis_a358208_R1
