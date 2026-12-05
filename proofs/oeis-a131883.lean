import OMAStatements.S_oeis_a131883
import Mathlib

/-!
OEIS A131883: the minimum of `φ` over `[n + 1, 2 n]` is nondecreasing in `n`, and its values are the
indices of the left-to-right maxima of `M(t) = max {m : φ(m) = t}`.

Descent: for `m ≥ 2` with least prime factor `p` and `m = p r`, the number `m' = (p - 1) r`
satisfies `m / 2 ≤ m' < m` and `φ(m') = φ(p - 1) φ(r) ≤ (p - 1) φ(r) ≤ φ(m)` (`p - 1` is prime to
`r`, all of whose prime factors are at least `p`). Iterating, every `m ≥ n + 1` has some
`j ∈ [n + 1, 2 n]` with `φ(j) ≤ φ(m)`, so `a(n) ≤ φ(m)` for all `m ≥ n + 1`; in particular
`a(n) ≤ a(n + 1)`.

Also `m ≤ 2 φ(m)^2` (and `m ≤ φ(m)^2` for odd `m`), so each set `{m : φ(m) = t}` is bounded.

If `v = a(n) = φ(k₀)` with `k₀ ∈ [n + 1, 2 n]`, every `m` with `φ(m) < v` is at most `n`, so
`M(k) ≤ n < k₀ ≤ M(v)` for `k < v`. Conversely, if `t` is a left-to-right maximum and `m = M(t)`,
then `m ≥ 2`, `φ(m) = t`, and `φ(k) ≥ t` for every `k ≥ m` (otherwise `k ≤ M(φ(k)) < m`), so
`a(m - 1) = t`.
-/

namespace OMA.A131883

open OMA.S_oeis_a131883

/-- Below any `m ≥ 2` there is `m' ≥ m / 2` with `φ(m') ≤ φ(m)`. -/
lemma descent (m : ℕ) (hm : 2 ≤ m) :
    ∃ m' : ℕ, m ≤ 2 * m' ∧ m' < m ∧ Nat.totient m' ≤ Nat.totient m := by
  obtain ⟨p, hp⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
  have hpp : p.Prime := by
    rw [hp]
    exact Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ : p ∣ m := by
    rw [hp]
    exact Nat.minFac_dvd m
  have hp2 := hpp.two_le
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, mul_zero] at hr
      omega
    · exact h
  refine ⟨(p - 1) * r, ?_, ?_, ?_⟩
  · rw [hr]
    calc p * r ≤ 2 * (p - 1) * r := Nat.mul_le_mul_right r (by omega)
      _ = 2 * ((p - 1) * r) := Nat.mul_assoc _ _ _
  · rw [hr]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hr0
  · have hcop : Nat.Coprime (p - 1) r := by
      refine Nat.coprime_of_dvd fun q hq hq1 hq2 => ?_
      have h1 : q ∣ m := by
        rw [hr]
        exact Dvd.dvd.mul_left hq2 p
      have h2 : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le h1
      have h3 : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq1
      omega
    rw [Nat.totient_mul hcop, hr]
    calc Nat.totient (p - 1) * Nat.totient r ≤ (p - 1) * Nat.totient r :=
          Nat.mul_le_mul_right _ (Nat.totient_le _)
      _ = Nat.totient p * Nat.totient r := by rw [Nat.totient_prime hpp]
      _ ≤ Nat.totient (p * r) := Nat.totient_super_multiplicative p r

/-- Every `m ≥ n + 1` has some `j ∈ [n + 1, 2 n]` with `φ(j) ≤ φ(m)`. -/
lemma reach (n : ℕ) (hn : 1 ≤ n) : ∀ m, n + 1 ≤ m →
    ∃ j, n + 1 ≤ j ∧ j ≤ 2 * n ∧ Nat.totient j ≤ Nat.totient m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m ≤ 2 * n
    · exact ⟨m, hm, h, le_refl _⟩
    · obtain ⟨m', h1, h2, h3⟩ := descent m (by omega)
      obtain ⟨j, hj1, hj2, hj3⟩ := ih m' h2 (by omega)
      exact ⟨j, hj1, hj2, le_trans hj3 h3⟩

/-- `m ≤ 2 φ(m)^2`, and `m ≤ φ(m)^2` for odd `m`. -/
lemma totient_bound : ∀ m : ℕ,
    m ≤ 2 * Nat.totient m ^ 2 ∧ (Odd m → m ≤ Nat.totient m ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp
      · simp
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | hodd
      · have hm2 : m = 2 * r := by omega
        obtain ⟨ih1, ih2⟩ := ih r (by omega)
        refine ⟨?_, fun ho => ?_⟩
        · rcases Nat.even_or_odd r with he | ho
          · rw [hm2, Nat.totient_two_mul_of_even he]
            nlinarith [ih1]
          · rw [hm2, Nat.totient_two_mul_of_odd ho]
            have h1 := ih2 ho
            nlinarith [h1]
        · obtain ⟨s, hs⟩ := ho
          omega
      · obtain ⟨p, hp⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
        have hpp : p.Prime := by
          rw [hp]
          exact Nat.minFac_prime (by omega)
        obtain ⟨r, hr⟩ : p ∣ m := by
          rw [hp]
          exact Nat.minFac_dvd m
        have hp2 := hpp.two_le
        have hpne : p ≠ 2 := by
          rintro rfl
          obtain ⟨s, hs⟩ := hodd
          omega
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have hq2 : 2 ≤ q := by omega
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · rw [h, mul_zero] at hr
            omega
          · exact h
        have hrodd : Odd r := by
          rw [hr] at hodd
          exact (Nat.odd_mul.1 hodd).2
        have hrlt : r < m := by
          rw [hr]
          exact lt_mul_of_one_lt_left hr0 (by omega)
        have ih2 := (ih r hrlt).2 hrodd
        have hφ : q * Nat.totient r ≤ Nat.totient m := by
          have h1 := Nat.totient_super_multiplicative p r
          rw [Nat.totient_prime hpp, ← hr, hq, Nat.add_sub_cancel] at h1
          exact h1
        have hkey : m ≤ Nat.totient m ^ 2 := by
          calc m = (q + 1) * r := by rw [hr, hq]
            _ ≤ (q + 1) * Nat.totient r ^ 2 := Nat.mul_le_mul_left _ ih2
            _ ≤ q ^ 2 * Nat.totient r ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = (q * Nat.totient r) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ Nat.totient m ^ 2 := Nat.pow_le_pow_left hφ 2
        exact ⟨by omega, fun _ => hkey⟩

lemma bdd (v : ℕ) : BddAbove {m : ℕ | Nat.totient m = v} := by
  refine ⟨2 * v ^ 2, fun m hm => ?_⟩
  have hm' : Nat.totient m = v := hm
  have h1 := (totient_bound m).1
  rw [hm'] at h1
  exact h1

lemma a_le (n k : ℕ) (h1 : n + 1 ≤ k) (h2 : k ≤ 2 * n) : a n ≤ Nat.totient k :=
  Nat.sInf_le ⟨k, h1, h2, rfl⟩

lemma a_le_of_ge (n m : ℕ) (hn : 1 ≤ n) (hm : n + 1 ≤ m) : a n ≤ Nat.totient m := by
  obtain ⟨j, hj1, hj2, hj3⟩ := reach n hn m hm
  exact le_trans (a_le n j hj1 hj2) hj3

lemma a_attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = a n :=
  Nat.sInf_mem (s := {v : ℕ | ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = v})
    ⟨Nat.totient (n + 1), n + 1, le_refl _, by omega, rfl⟩

end OMA.A131883

open OMA.S_oeis_a131883 OMA.A131883 in
theorem OMA.solution : type_of% @OMA.S_oeis_a131883.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk1, hk2, hk3⟩ := a_attained (n + 1) (by omega)
    rw [← hk3]
    exact a_le_of_ge n k hn (by omega)
  · ext v
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k₀, hk1, hk2, hk3⟩ := a_attained n hn
      refine ⟨?_, ?_⟩
      · rw [← hk3]
        exact Nat.totient_pos.2 (by omega)
      · intro k hk1' hklt
        have hMv : k₀ ≤ M (a n) := le_csSup (bdd (a n)) hk3
        have hMk : M k ≤ n := by
          have hall : ∀ m ∈ {m : ℕ | Nat.totient m = k}, m ≤ n := by
            intro m hm
            have hm' : Nat.totient m = k := hm
            by_contra hcon
            have h1 := a_le_of_ge n m hn (by omega)
            omega
          by_cases hne : {m : ℕ | Nat.totient m = k}.Nonempty
          · exact csSup_le hne hall
          · unfold M
            rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
            exact bot_le
        omega
    · rintro ⟨ht1, hrec⟩
      have hne : {m : ℕ | Nat.totient m = v}.Nonempty := by
        by_contra hE
        have hM0 : M v = 0 := by
          unfold M
          rw [Set.not_nonempty_iff_eq_empty.1 hE, csSup_empty]
          rfl
        rcases Nat.lt_or_ge 1 v with h1 | h1
        · have h2 := hrec 1 (le_refl 1) h1
          omega
        · have hv1 : v = 1 := by omega
          exact hE ⟨1, by rw [hv1]; exact Nat.totient_one⟩
      have hmem : Nat.totient (M v) = v := Nat.sSup_mem hne (bdd v)
      have hm2 : 2 ≤ M v := by
        rcases Nat.lt_or_ge (M v) 2 with h | h
        · exfalso
          have h0 : M v ≠ 0 := by
            intro h0
            rw [h0, Nat.totient_zero] at hmem
            omega
          have h1 : M v = 1 := by omega
          rw [h1, Nat.totient_one] at hmem
          have h2 : (2 : ℕ) ≤ M v :=
            le_csSup (bdd v) (by rw [← hmem]; exact Nat.totient_two)
          omega
        · exact h
      refine ⟨M v - 1, by omega, ?_⟩
      apply le_antisymm
      · have h1 := a_le (M v - 1) (M v) (by omega) (by omega)
        rw [hmem] at h1
        exact h1
      · obtain ⟨k₀, hk1, hk2, hk3⟩ := a_attained (M v - 1) (by omega)
        rw [← hk3]
        by_contra hlt
        have hj : Nat.totient k₀ < v := Nat.lt_of_not_le hlt
        have hpos : 1 ≤ Nat.totient k₀ := Nat.totient_pos.2 (by omega)
        have h1 := hrec (Nat.totient k₀) hpos hj
        have h2 : k₀ ≤ M (Nat.totient k₀) := le_csSup (bdd _) rfl
        omega
