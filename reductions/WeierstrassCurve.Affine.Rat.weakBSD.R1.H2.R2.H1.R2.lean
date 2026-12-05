import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

/-! For a torsion abelian group with finite 2-torsion, it suffices that a
biadditive pairing detect every nonzero point of order two. Each detector
has finite order, so it detects its point within bounded division depth.
The remaining arithmetic input is the radical condition on the registered
Tate–Shafarevich group. -/
-- Credit: @Jerry1-cell

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2

private theorem detection_depth {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    (b : A →+ A →+ D) (x y : A) (hx : (2 : ℕ) • x = 0) (hxy : b x y ≠ 0)
    (hy : IsOfFinAddOrder y) {n : ℕ} (hn : addOrderOf y ≤ n) (z : A) :
    (2 ^ n : ℕ) • z ≠ x := by
  rintro rfl
  have val (m : ℕ) : b (m • z) y = m • b z y := by rw [map_nsmul]; rfl
  have full : (2 ^ (n + 1) : ℕ) • b z y = 0 := by
    rw [← val, pow_succ', mul_smul, hx, map_zero]; rfl
  have exactOrder : addOrderOf (b z y) = 2 ^ (n+1) :=
    addOrderOf_eq_prime_pow (fun h => hxy ((val _).trans h)) full
  have divides : addOrderOf (b z y) ∣ addOrderOf y :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  have := Nat.le_of_dvd hy.addOrderOf_pos divides
  rw [exactOrder] at this
  have large : n + 1 < 2 ^ (n+1) := Nat.lt_two_pow_self
  omega

private theorem bounded_layers {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    [Finite {x : A // (2 : ℕ) • x = 0}] (ht : ∀ y : A, IsOfFinAddOrder y)
    (b : A →+ A →+ D)
    (detect : ∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0) :
    ∃ B, ∀ n : ℕ, Nat.card {x : A // (2^n : ℕ) • x = 0} ≤ B := by
  classical
  let T := {x : A // (2 : ℕ) • x = 0}
  let witness (x : T) : A := if h : x.val = 0 then 0 else (detect x.val x.property h).choose
  obtain ⟨N, hN⟩ := (Set.finite_range (fun x : T => addOrderOf (witness x))).bddAbove
  have step (n : ℕ) (hn : N ≤ n) (z : A) (hz : (2^(n+1) : ℕ) • z = 0) :
      (2^n : ℕ) • z = 0 := by
    let x : T := ⟨(2^n : ℕ) • z, by rw [← mul_smul, ← pow_succ']; exact hz⟩
    by_contra h
    have hdet : b x.val (witness x) ≠ 0 := by
      simpa [witness, show x.val ≠ 0 from h] using (detect x.val x.property h).choose_spec
    exact detection_depth b x.val (witness x) x.property hdet (ht _)
      ((hN (Set.mem_range_self x)).trans hn) z rfl
  let s (n : ℕ) := Nat.card {z : A // (2^n : ℕ) • z = 0}
  have stable (n : ℕ) (hn : N ≤ n) : s (n+1) = s n := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro z
    refine ⟨step n hn z, fun h => ?_⟩
    rw [pow_succ', mul_smul, h, smul_zero]
  refine ⟨(Finset.range (N+1)).sup s, ?_⟩
  intro n
  by_cases hn : n ≤ N
  · exact Finset.le_sup (f := s) (Finset.mem_range.mpr (by omega : n < N+1))
  · have hn' : N ≤ n := by omega
    clear hn
    have eq : s n = s N := by
      induction n, hn' using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (stable k hk).trans ih
    change s n ≤ _
    rw [eq]
    exact Finset.le_sup (f := s) (Finset.mem_range.mpr (Nat.lt_succ_self N))

/-- Finiteness of the first layer and elementwise torsion of Sha. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
    ∀ y : E.tateShafarevich, IsOfFinAddOrder y

/-- A Cassels–Tate type detection property, required only on order-two
elements. Constructing such a pairing with this radical condition is
the arithmetic problem. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro ht hp E _
  obtain ⟨hfinite, htorsion⟩ := ht E
  obtain ⟨b, hb⟩ := hp E
  exact bounded_layers htorsion b hb

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2
