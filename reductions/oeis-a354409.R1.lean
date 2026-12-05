import OMAStatements.S_oeis_a354409

/-!
# Reduction of A354409 (the prime case of both conjectures)

For a prime `p` and `1 ≤ k < p`, multiplication by `k` is a bijection `e` of `Fin p`
(`k` is a unit mod `p`). Conjugating by it, `π ↦ e π e⁻¹`, turns the conditions
`π(x) ≠ x`, `π(x) ≠ x + 1` into `σ(y) ≠ y`, `σ(y) ≠ y + k`, so `T(p, k) = T(p, 1)` for every
`k`. Hence the row maximum is `T(p, 1) = menage p`, and since `p / p.minFac = 1` this is also
the second conjecture for primes. What is left is the composite case of each conjecture.
-/

namespace OMA.R_oeis_a354409_R1

open OMA.S_oeis_a354409

/-- Composite `n`: the row maximum is not the menage number. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → a n ≠ menage n

/-- Composite `n ≠ 6`: the row maximum is attained at the largest proper divisor. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → n ≠ 6 → a n = T n (n / n.minFac)

theorem cancel (p k : ℕ) (hc : Nat.Coprime p k) (a b : ℕ) (ha : a < p) :
    k * a % p = k * b % p ↔ a = b % p := by
  constructor
  · intro h
    have h2 : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime hc h
    unfold Nat.ModEq at h2
    rw [Nat.mod_eq_of_lt ha] at h2
    exact h2
  · intro h
    have h2 : a ≡ b [MOD p] := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt ha]; exact h
    exact Nat.ModEq.mul_left k h2

theorem mulMap_inj (p k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p k) :
    Function.Injective (fun x : Fin p => (⟨k * x.val % p, Nat.mod_lt _ hp⟩ : Fin p)) := by
  intro x y h
  have h1 : k * x.val % p = k * y.val % p := congrArg Fin.val h
  rw [cancel p k hc _ _ x.isLt, Nat.mod_eq_of_lt y.isLt] at h1
  exact Fin.ext h1

theorem T_eq (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) : T p 1 = T p k := by
  have hp0 : 0 < p := hp.pos
  have hc : Nat.Coprime p k := Nat.coprime_of_lt_prime (by omega) hkp hp
  let e : Fin p ≃ Fin p :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (mulMap_inj p k hp0 hc))
  have he : ∀ x, (e x).val = k * x.val % p := fun x => rfl
  unfold T
  refine Finset.card_equiv (Equiv.permCongr e) fun π => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_rhs => rw [← e.forall_congr_right]
  refine forall_congr' fun x => ?_
  have hs : (Equiv.permCongr e π) (e x) = e (π x) := by
    simp
  rw [hs, he, he]
  have h1 : k * (π x).val % p = k * x.val % p ↔ (π x).val = x.val :=
    (cancel p k hc _ _ (π x).isLt).trans (by rw [Nat.mod_eq_of_lt x.isLt])
  have h2 : k * (π x).val % p = (k * x.val % p + k) % p ↔ (π x).val = (x.val + 1) % p := by
    rw [Nat.mod_add_mod, show k * x.val + k = k * (x.val + 1) by ring]
    exact cancel p k hc _ _ (π x).isLt
  rw [Ne, Ne, Ne, Ne, h1, h2]

theorem a_prime (p : ℕ) (hp : p.Prime) : a p = T p 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [T_eq p k hp hk.1 hk.2]
  · exact Finset.le_sup (f := fun k => T p k) (Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354409.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn h6 => ?_⟩
  · by_cases hp : n.Prime
    · simp only [hp, iff_true]
      exact a_prime n hp
    · simp only [hp, iff_false]
      exact h1 n hn hp
  · by_cases hp : n.Prime
    · rw [hp.minFac_eq, Nat.div_self hp.pos]
      exact a_prime n hp
    · exact h2 n hn hp h6

end OMA.R_oeis_a354409_R1
