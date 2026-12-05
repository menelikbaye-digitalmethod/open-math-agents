import OMAStatements.S_oeis_a301479

open OMA.S_oeis_a301479

namespace A301479

def norm (x y : ℕ) := x ^ 2 + 2 * y ^ 2

lemma liftResidues {q : ℕ} (hq : 0 < q) (P : ℕ → Prop)
    (table : ∀ a b : Fin q, P (norm a.val b.val % q)) (x y : ℕ) :
    P (norm x y % q) := by
  have h : norm (x % q) (y % q) ≡ norm x y [MOD q] :=
    ((Nat.mod_modEq _ _).pow 2).add ((Nat.ModEq.refl 2).mul ((Nat.mod_modEq _ _).pow 2))
  rw [← show norm (x % q) (y % q) % q = norm x y % q from h]
  exact table ⟨_, Nat.mod_lt x hq⟩ ⟨_, Nat.mod_lt y hq⟩

lemma base : T 106 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, y, z, h⟩
  change 106 ^ 3 = norm x y + 3 * 2 ^ z at h
  -- Modulo 128 the power term vanishes for z ≥ 7. Modulo 25 handles z = 1, 5.
  have h₁ := liftResidues (q := 128) (by decide)
    (fun r => r ≠ 101 ∧ r ≠ 92 ∧ r ≠ 80 ∧ r ≠ 56 ∧ r ≠ 40 ∧ r ≠ 104)
    (by decide +kernel) x y
  have h₂ := liftResidues (q := 25) (by decide)
    (fun r => r ≠ 10 ∧ r ≠ 20) (by decide +kernel) x y
  by_cases hz : z < 7
  · interval_cases z <;> norm_num at h <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, z = 7 + k := ⟨z - 7, by omega⟩
    rw [pow_add] at h
    norm_num at h
    omega

def Rep (n : ℕ) := ∃ x y, n = norm x y

lemma halve {n : ℕ} : Rep (2 * n) → Rep n := by
  rintro ⟨x, y, h⟩
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' x
  · subst x
    refine ⟨y, a, ?_⟩
    dsimp [norm] at *
    nlinarith only [h]
  · subst x
    dsimp [norm] at h
    ring_nf at h
    omega

lemma double_term {m : ℕ} (hm : Even m) (ht : T m) : T (2 * m) := by
  obtain ⟨hmpos, hno⟩ := ht
  refine ⟨by omega, ?_⟩
  rintro ⟨x, y, z, h⟩
  change (2 * m) ^ 3 = norm x y + 3 * 2 ^ z at h
  have hd : 32 ∣ (2 * m) ^ 3 := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨2 * k ^ 3, by ring⟩
  have hz : 3 ≤ z := by
    by_contra! hz
    have hr := liftResidues (q := 32) (by decide)
      (fun r => r ≠ 29 ∧ r ≠ 26 ∧ r ≠ 20) (by decide +kernel) x y
    interval_cases z <;> norm_num at h <;> omega
  obtain ⟨w, rfl⟩ : ∃ w, z = 3 + w := ⟨z - 3, by omega⟩
  rw [mul_pow, pow_add] at h
  norm_num at h
  let n := m ^ 3 - 3 * 2 ^ w
  have hn : 2 * (2 * (2 * n)) = norm x y := by dsimp [n]; omega
  obtain ⟨a, b, hab⟩ := halve (halve (halve ⟨x, y, hn⟩))
  apply hno
  refine ⟨a, b, w, ?_⟩
  change m ^ 3 = norm a b + 3 * 2 ^ w
  dsimp [n] at hab
  omega

lemma unbounded (n : ℕ) : ∃ m, n + 1 < m ∧ Even m ∧ T m := by
  induction n with
  | zero => exact ⟨106, by decide, by decide, base⟩
  | succ n ih =>
    obtain ⟨m, h, he, ht⟩ := ih
    exact ⟨2 * m, by omega, ⟨m, by omega⟩, double_term he ht⟩

end A301479

theorem OMA.solution : type_of% @OMA.S_oeis_a301479.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨m, h, _, ht⟩ := A301479.unbounded n
  exact ⟨m, ht, by omega⟩
