import OMAStatements.S_oeis_a241206

/-!
# Prime competitors for the greatest almost-repdigit

Source: https://oeis.org/A241206
Credit: @ijohanne

A candidate with too few nines can be maximal only if no larger candidate
exists. For a leading nine, the remaining digits must all coincide, and
primality leaves only ones or sevens. The number of remaining digits cannot
be a multiple of three. The other hypothesis addresses smaller leading digits.
The digit-sum observation excluding a zero was also recorded by
@perturbedmuffin in desk note 439418.
-/

namespace OMA.R_oeis_a241206_R2

open OMA.S_oeis_a241206

private lemma no_zero {p : ℕ} (hp : p.Prime)
    (hn : (Nat.digits 10 p).length - 1 ≤ (Nat.digits 10 p).count 9) :
    0 ∉ Nat.digits 10 p := by
  intro hz
  let ds := Nat.digits 10 p
  have heq : (ds.erase 0).count 9 = (ds.erase 0).length := by
    have ha := List.count_le_length (a := 9) (l := ds.erase 0)
    rw [List.count_erase_of_ne (by decide : (9 : ℕ) ≠ 0), List.length_erase_of_mem hz] at ha ⊢
    exact le_antisymm ha hn
  have hd : 9 ∣ (ds.erase 0).sum :=
    List.dvd_sum (fun x hx => (List.count_eq_length.mp heq x hx) ▸ dvd_refl _)
  have hsum := List.sum_erase hz
  have hp9 : 9 ∣ p := (Nat.nine_dvd_iff p).mpr (by simpa [ds, ← hsum] using hd)
  rcases hp.eq_one_or_self_of_dvd 9 hp9 with h | h
  · omega
  · exact (by decide : ¬ Nat.Prime 9) (h ▸ hp)

private lemma leading_nine {n p : ℕ} (hc : IsCandidate n p)
    (low : (Nat.digits 10 p).count 9 < n-1)
    (lead : (Nat.digits 10 p).getLast? = some 9) :
    ∃ k d : ℕ, n = k + 1 ∧ 2 ≤ k ∧ ¬ 3 ∣ k ∧ (d = 1 ∨ d = 7) ∧
      Nat.digits 10 p = List.replicate k d ++ [9] := by
  obtain ⟨hp, hlen, d, hcount⟩ := hc
  obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp lead
  have hlen' : xs.length + 1 = n := by simpa [hxs] using hlen
  have h9 : d ≠ 9 := by intro h; subst d; omega
  have hc9 : 1 ≤ (Nat.digits 10 p).count 9 := by simp [hxs]
  have hk : 2 ≤ xs.length := by omega
  have hdcount : xs.count d = xs.length := by
    rw [hxs] at hcount
    have hle := List.count_le_length (a := d) (l := xs)
    simp [List.count_append, Ne.symm h9] at hcount
    omega
  have hrep := List.eq_replicate_of_mem (fun x hx => (List.count_eq_length.mp hdcount x hx).symm)
  have digits : Nat.digits 10 p = List.replicate xs.length d ++ [9] := hxs.trans (congrArg (· ++ [9]) hrep)
  have dmem : d ∈ Nat.digits 10 p := by simp [digits, show xs.length ≠ 0 by omega]
  have dlt := Nat.digits_lt_base (by decide : 1 < 10) dmem
  have large : 9 < p := by
    by_contra! h
    have hs : (Nat.digits 10 p).length ≤ 1 := by interval_cases p <;> decide
    omega
  have ndvd (t : ℕ) (ht : 1 < t) (ht' : t ≤ 9) : ¬ t ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd t hd with h | h <;> omega
  have units : p % 10 = d := by
    rw [← Nat.head!_digits (by decide : (10 : ℕ) ≠ 1), digits]
    cases he : xs.length with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have oddp := ndvd 2 (by decide) (by decide)
  have five := ndvd 5 (by decide) (by decide)
  have three := ndvd 3 (by decide) (by decide)
  have hsum : (Nat.digits 10 p).sum = xs.length * d + 9 := by
    simp [digits, List.sum_replicate]
  have hsum3 : ¬ 3 ∣ xs.length * d + 9 := by
    rw [← hsum, ← Nat.three_dvd_iff]
    exact three
  have dn3 : d ≠ 3 := by
    intro hd
    exact hsum3 ⟨xs.length + 3, by rw [hd]; ring⟩
  have choice : d = 1 ∨ d = 7 := by omega
  have k3 : ¬ 3 ∣ xs.length := by
    rintro ⟨z, hz⟩
    exact hsum3 ⟨z*d+3, by rw [hz]; ring⟩
  exact ⟨xs.length, d, hlen'.symm, hk, k3, choice, digits⟩

/-- Candidates with a smaller leading digit and too few nines can be exceeded. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → IsCandidate n p →
    (Nat.digits 10 p).count 9 < n - 1 →
    (Nat.digits 10 p).getLast? ≠ some 9 →
    ∃ q, p < q ∧ IsCandidate n q

/-- The only competing leading-nine patterns are 911…1 and 977…7. -/
def H2 : Prop :=
  ∀ k d p : ℕ, 2 ≤ k → ¬ 3 ∣ k → (d = 1 ∨ d = 7) → p.Prime →
    Nat.digits 10 p = List.replicate k d ++ [9] →
    ∃ q, p < q ∧ IsCandidate (k + 1) q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241206.main := by
  intro below top n p hn greatest
  have hc : IsCandidate n p := greatest.1
  have enough : n - 1 ≤ (Nat.digits 10 p).count 9 := by
    by_contra! low
    have improve : ∃ q, p < q ∧ IsCandidate n q := by
      by_cases lead : (Nat.digits 10 p).getLast? = some 9
      · obtain ⟨k, d, rfl, hk, h3, hd, digits⟩ := leading_nine hc low lead
        exact top k d p hk h3 hd hc.1 digits
      · exact below n p hn hc low lead
    obtain ⟨q, hq, cand⟩ := improve
    exact (Nat.not_lt_of_ge (greatest.2 cand)) hq
  exact ⟨enough, no_zero hc.1 (hc.2.1 ▸ enough)⟩

end OMA.R_oeis_a241206_R2
