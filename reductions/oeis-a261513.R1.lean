import OMAStatements.S_oeis_a261513
import Mathlib

/-! A split into the supply of cube-root-rough values and a density bound
for the semiprimes among them. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a261513_R1

open OMA.S_oeis_a261513 Filter

private theorem cube_rough_prime_or_semiprime {N : ℕ} (hN : 1 < N)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ N → N < p ^ 3) :
    N.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p * q ∧ N < p ^ 3 ∧ N < q ^ 3 := by
  by_cases hpN : N.Prime
  · exact Or.inl hpN
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  obtain ⟨d, hd⟩ := hpdvd
  have hdpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp_all
  have hdne : d ≠ 1 := by
    intro h
    apply hpN
    simpa [hd, h] using hp
  have hdPrime : d.Prime := by
    by_contra hdc
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime hdne
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqN : q ∣ N := hd ▸ hqd.mul_left p
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqN
    have hqbound : q ^ 2 ≤ d := Nat.minFac_sq_le_self hdpos hdc
    have hpbound : p ^ 2 ≤ d := (Nat.pow_le_pow_left hpq 2).trans hqbound
    have hp3 : p ^ 3 ≤ N := by
      rw [hd, pow_succ']
      exact Nat.mul_le_mul_left p hpbound
    exact (hrough p hp ⟨d, hd⟩).not_ge hp3
  have hdN : d ∣ N := hd ▸ dvd_mul_left d p
  exact Or.inr ⟨p, d, hp, hdPrime, hd, hrough p hp ⟨d, hd⟩, hrough d hdPrime hdN⟩

private theorem scale_ratio (a b k : ℕ) (hk : 0 < k) :
    ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = (a : ℚ) / b := by
  push_cast
  field_simp

private theorem from_ordered_rays
    (rays : ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
      ∃ k : ℕ, 0 < k ∧
        (partitionCount (Nat.nth Nat.Prime (k * a - 1)) +
          partitionCount (Nat.nth Nat.Prime (k * b - 1))).Prime) :
    type_of% @OMA.S_oeis_a261513.main := by
  intro r hr hr1
  let a := r.num.natAbs
  let b := r.den
  have haInt := Rat.num_pos.mpr hr
  have ha : 0 < a := Int.natAbs_pos.mpr haInt.ne'
  have hb : 0 < b := r.den_pos
  have hcoprime : a.Coprime b := r.reduced
  have hval : (a : ℚ) / b = r := by
    have habs : (a : ℤ) = r.num := Int.natAbs_of_nonneg haInt.le
    rw [← Rat.num_div_den r, ← habs, Int.cast_natCast]
  have hne : a ≠ b := by
    intro h
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [h, div_self hbq] at hval
    exact hr1 hval.symm
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, hk, hprime⟩ := rays a b ha h hcoprime
    exact ⟨k * a, k * b, Nat.mul_pos hk ha, Nat.mul_pos hk hb,
      hval.symm.trans (scale_ratio a b k hk).symm, hprime⟩
  · obtain ⟨k, hk, hprime⟩ := rays b a hb h hcoprime.symm
    exact ⟨k * a, k * b, Nat.mul_pos hk ha, Nat.mul_pos hk hb,
      hval.symm.trans (scale_ratio a b k hk).symm, by simpa [add_comm] using hprime⟩

/-- There are infinitely many indices whose partition sum has no prime factor
at most its cube root. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
    let value (k : ℕ) := partitionCount (Nat.nth Nat.Prime (k * a - 1)) +
      partitionCount (Nat.nth Nat.Prime (k * b - 1))
    {k : ℕ | 0 < k ∧ 1 < value k ∧
      ∀ p : ℕ, p.Prime → p ∣ value k → value k < p ^ 3}.Infinite

/-- Among the cube-root-rough sums, the upper proportion of products of two
primes is bounded away from one. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
    let value (k : ℕ) := partitionCount (Nat.nth Nat.Prime (k * a - 1)) +
      partitionCount (Nat.nth Nat.Prime (k * b - 1))
    let rough (k : ℕ) := 1 < value k ∧
      ∀ p : ℕ, p.Prime → p ∣ value k → value k < p ^ 3
    let semiprime (k : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      value k = p * q ∧ value k < p ^ 3 ∧ value k < q ^ 3
    ∃ u v : ℕ, u < v ∧ ∀ᶠ X : ℕ in atTop,
      v * (@Finset.filter ℕ semiprime (Classical.decPred semiprime) (.Icc 1 X)).card ≤
        u * (@Finset.filter ℕ rough (Classical.decPred rough) (.Icc 1 X)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261513.main := by
  classical
  intro supply gap
  apply from_ordered_rays
  intro a b ha hab hcoprime
  let value (k : ℕ) := partitionCount (Nat.nth Nat.Prime (k * a - 1)) +
    partitionCount (Nat.nth Nat.Prime (k * b - 1))
  let rough (k : ℕ) := 1 < value k ∧
    ∀ p : ℕ, p.Prime → p ∣ value k → value k < p ^ 3
  let semiprime (k : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    value k = p * q ∧ value k < p ^ 3 ∧ value k < q ^ 3
  let roughIndices (X : ℕ) := @Finset.filter ℕ rough (Classical.decPred rough) (.Icc 1 X)
  let semiIndices (X : ℕ) := @Finset.filter ℕ semiprime (Classical.decPred semiprime) (.Icc 1 X)
  obtain ⟨u, v, huv, hlarge⟩ := gap a b ha hab hcoprime
  change ∀ᶠ X : ℕ in atTop, v * (semiIndices X).card ≤ u * (roughIndices X).card at hlarge
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlarge
  obtain ⟨X, hX, hBX⟩ := (supply a b ha hab hcoprime).exists_gt B
  change 0 < X ∧ rough X at hX
  have memRough (k : ℕ) : k ∈ roughIndices X ↔ k ∈ Finset.Icc 1 X ∧ rough k :=
    @Finset.mem_filter ℕ rough (Classical.decPred rough) _ k
  have memSemi (k : ℕ) : k ∈ semiIndices X ↔ k ∈ Finset.Icc 1 X ∧ semiprime k :=
    @Finset.mem_filter ℕ semiprime (Classical.decPred semiprime) _ k
  have hpos : 0 < (roughIndices X).card := by
    apply Finset.card_pos.mpr
    exact ⟨X, (memRough X).mpr ⟨Finset.mem_Icc.mpr ⟨hX.1, le_rfl⟩, hX.2⟩⟩
  by_contra! hnone
  have hsubset : roughIndices X ⊆ semiIndices X := by
    intro k hk
    obtain ⟨hmem, hrough⟩ := (memRough k).mp hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hmem).1
    have hsemi := (cube_rough_prime_or_semiprime hrough.1 hrough.2).resolve_left (hnone k hkpos)
    exact (memSemi k).mpr ⟨hmem, hsemi⟩
  have hcard := Nat.mul_le_mul_left v (Finset.card_le_card hsubset)
  exact (Nat.mul_lt_mul_of_pos_right huv hpos).not_ge (hcard.trans (hB X hBX.le))

end OMA.R_oeis_a261513_R1
