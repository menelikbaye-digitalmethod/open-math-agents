import OMAStatements.S_mo_144090

/-!
# Counterexample to generation by the penultimate left Engel complement

We realize `UT(6, 2)` as `{N : Matrix (Fin 6) (Fin 6) (ZMod 2) // IsAbove 1 N}`,
identifying `N` with `1 + N`. Every element satisfies `(1 + N)^8 = 1` in
characteristic 2, giving `IsPGroup 2` and nilpotency directly, while the
superdiagonal commutator filtration yields `comm x y 5 = 1` and forces
`comm x y 4 = 1` outside the index-2 subgroup `{N | N 1 2 = N 2 3}`.
-/

namespace OMA.P_mo_144090

open OMA.S_mo_144090

private abbrev Mat := Matrix (Fin 6) (Fin 6) (ZMod 2)

private def IsAbove (k : ℕ) (M : Mat) : Prop :=
  ∀ i j : Fin 6, j.val < i.val + k → M i j = 0

private lemma add_self (A : Mat) : A + A = 0 :=
  Matrix.ext fun i j => CharTwo.add_self_eq_zero (A i j)

private lemma above_add {k : ℕ} {A B : Mat} (hA : IsAbove k A) (hB : IsAbove k B) :
    IsAbove k (A + B) := fun i j h => by simp [hA i j h, hB i j h]

private lemma above_mul {a b c : ℕ} {A B : Mat} (hA : IsAbove a A) (hB : IsAbove b B)
    (hc : c ≤ a + b) : IsAbove c (A * B) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : t.val < i.val + a
  · rw [hA i t h, zero_mul]
  · rw [hB t j (by omega), mul_zero]

private lemma above_pow {N : Mat} (hN : IsAbove 1 N) : ∀ k, IsAbove k (N ^ k)
  | 0 => fun _ _ h => Matrix.one_apply_ne (by omega)
  | k + 1 => by rw [pow_succ]; exact above_mul (above_pow hN k) hN le_rfl

private lemma above_six {M : Mat} (hM : IsAbove 6 M) : M = 0 :=
  Matrix.ext fun i j => hM i j (by omega)

private lemma mul_diag {a b : ℕ} {A B : Mat} (hA : IsAbove a A) (hB : IsAbove b B)
    {i t j : Fin 6} (ht : t.val = i.val + a) (hj : j.val = t.val + b) :
    (A * B) i j = A i t * B t j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · intro s _ hst
    by_cases h : s.val < i.val + a
    · rw [hA i s h, zero_mul]
    · rw [hB s j (by omega), mul_zero]
  · simp

private abbrev UT := {N : Mat // IsAbove 1 N}

private def mat (g : UT) : Mat := 1 + g.1

private lemma one_add_sq (A : Mat) : (1 + A) ^ 2 = 1 + A ^ 2 := by
  calc (1 + A) ^ 2 = 1 + (A + A) + A ^ 2 := by noncomm_ring
    _ = 1 + A ^ 2 := by rw [add_self, add_zero]

private instance : Group UT where
  one := ⟨0, fun _ _ _ => rfl⟩
  mul a b := ⟨a.1 + b.1 + a.1 * b.1,
    above_add (above_add a.2 b.2) (above_mul a.2 b.2 (by decide))⟩
  inv a := ⟨a.1 + a.1 ^ 2 + a.1 ^ 3 + a.1 ^ 4 + a.1 ^ 5, by
    have hp (k : ℕ) (hk : 1 ≤ k) : IsAbove 1 (a.1 ^ k) := fun i j h => above_pow a.2 k i j (by omega)
    exact above_add (above_add (above_add (above_add a.2 (hp 2 (by decide)))
      (hp 3 (by decide))) (hp 4 (by decide))) (hp 5 (by decide))⟩
  mul_assoc a b c := Subtype.ext (by
    change (a.1 + b.1 + a.1 * b.1) + c.1 + (a.1 + b.1 + a.1 * b.1) * c.1 =
      a.1 + (b.1 + c.1 + b.1 * c.1) + a.1 * (b.1 + c.1 + b.1 * c.1)
    noncomm_ring)
  one_mul a := Subtype.ext (by change 0 + a.1 + 0 * a.1 = a.1; noncomm_ring)
  mul_one a := Subtype.ext (by change a.1 + 0 + a.1 * 0 = a.1; noncomm_ring)
  inv_mul_cancel a := Subtype.ext (by
    have h6 : a.1 ^ 6 = 0 := above_six (above_pow a.2 6)
    change (a.1 + a.1 ^ 2 + a.1 ^ 3 + a.1 ^ 4 + a.1 ^ 5) + a.1 +
      (a.1 + a.1 ^ 2 + a.1 ^ 3 + a.1 ^ 4 + a.1 ^ 5) * a.1 = 0
    calc _ = (a.1 + a.1) + (a.1 ^ 2 + a.1 ^ 2) + (a.1 ^ 3 + a.1 ^ 3) +
          (a.1 ^ 4 + a.1 ^ 4) + (a.1 ^ 5 + a.1 ^ 5) + a.1 ^ 6 := by noncomm_ring
      _ = 0 := by simp [add_self, h6])

private lemma mat_one : mat 1 = 1 := add_zero (1 : Mat)

private lemma mat_mul (a b : UT) : mat (a * b) = mat a * mat b := by
  change 1 + (a.1 + b.1 + a.1 * b.1) = (1 + a.1) * (1 + b.1); noncomm_ring

private lemma mat_pow (a : UT) : ∀ n : ℕ, mat (a ^ n) = mat a ^ n
  | 0 => mat_one
  | n + 1 => by rw [pow_succ, pow_succ, mat_mul, mat_pow a n]

private lemma nil_UT : Group.IsNilpotent UT := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (show IsPGroup 2 UT from fun g => ⟨3, Subtype.ext ?_⟩).isNilpotent
  have h8 : g.1 ^ 8 = 0 := by
    rw [show (8 : ℕ) = 6 + 2 by decide, pow_add, above_six (above_pow g.2 6), zero_mul]
  have hm : mat (g ^ (2 ^ 3)) = 1 := by
    rw [mat_pow, mat, show (2 ^ 3 : ℕ) = 2 * 2 * 2 by decide, pow_mul, pow_mul,
      one_add_sq, one_add_sq, one_add_sq, ← pow_mul, ← pow_mul, h8, add_zero]
  exact add_left_cancel (hm.trans (add_zero 1).symm)

private lemma comm_eq (a y : UT) :
    (a⁻¹ * y⁻¹ * a * y).1 = mat (y * a)⁻¹ * (a.1 * y.1 + y.1 * a.1) := by
  have hrel : mat (y * a * (a⁻¹ * y⁻¹ * a * y)) = mat (a * y) := congrArg mat (by group)
  have h1 : mat (y * a) * (a⁻¹ * y⁻¹ * a * y).1 = a.1 * y.1 + y.1 * a.1 := by
    have h2 : mat (y * a) * (a⁻¹ * y⁻¹ * a * y).1 = mat (a * y) + mat (y * a) := by
      have h3 : mat (a * y) = mat (y * a) + mat (y * a) * (a⁻¹ * y⁻¹ * a * y).1 := by
        rw [← hrel, mat_mul (y * a), show mat (a⁻¹ * y⁻¹ * a * y) = 1 + (a⁻¹ * y⁻¹ * a * y).1 from rfl,
          mul_add, mul_one]
      rw [h3, add_comm (mat (y * a)), add_assoc, add_self, add_zero]
    rw [h2, mat_mul, mat_mul, mat, mat]
    calc (1 + a.1) * (1 + y.1) + (1 + y.1) * (1 + a.1)
        = (1 + 1) + (a.1 + a.1) + (y.1 + y.1) + (a.1 * y.1 + y.1 * a.1) := by noncomm_ring
      _ = a.1 * y.1 + y.1 * a.1 := by simp [add_self]
  calc (a⁻¹ * y⁻¹ * a * y).1
      = mat ((y * a)⁻¹ * (y * a)) * (a⁻¹ * y⁻¹ * a * y).1 := by
          rw [inv_mul_cancel, mat_one, Matrix.one_mul]
    _ = mat (y * a)⁻¹ * (mat (y * a) * (a⁻¹ * y⁻¹ * a * y).1) := by rw [mat_mul, Matrix.mul_assoc]
    _ = mat (y * a)⁻¹ * (a.1 * y.1 + y.1 * a.1) := by rw [h1]

private lemma comm_above (x y : UT) : ∀ n, IsAbove (n + 1) (comm x y n).1
  | 0 => x.2
  | n + 1 => by
    change IsAbove (n + 2) ((comm x y n)⁻¹ * y⁻¹ * comm x y n * y).1
    rw [comm_eq, mat, add_mul, Matrix.one_mul]
    have hD : IsAbove (n + 2) ((comm x y n).1 * y.1 + y.1 * (comm x y n).1) :=
      above_add (above_mul (comm_above x y n) y.2 (by omega))
        (above_mul y.2 (comm_above x y n) (by omega))
    exact above_add hD (above_mul (y * comm x y n)⁻¹.2 hD (by omega))

private lemma comm_step (x y : UT) (n : ℕ) {i j : Fin 6} (t₁ t₂ : Fin 6)
    (ht₁ : t₁.val = i.val + n + 1) (ht₂ : t₂.val = i.val + 1) (hj : j.val = i.val + n + 2) :
    (comm x y (n + 1)).1 i j =
      (comm x y n).1 i t₁ * y.1 t₁ j + y.1 i t₂ * (comm x y n).1 t₂ j := by
  change ((comm x y n)⁻¹ * y⁻¹ * comm x y n * y).1 i j = _
  rw [comm_eq, mat, add_mul, Matrix.one_mul]
  have hD : IsAbove (n + 2) ((comm x y n).1 * y.1 + y.1 * (comm x y n).1) :=
    above_add (above_mul (comm_above x y n) y.2 (by omega))
      (above_mul y.2 (comm_above x y n) (by omega))
  have hrem : ((y * comm x y n)⁻¹.1 * ((comm x y n).1 * y.1 + y.1 * (comm x y n).1)) i j = 0 :=
    above_mul (y * comm x y n)⁻¹.2 hD (le_refl _) i j (by omega)
  rw [Matrix.add_apply, hrem, add_zero, Matrix.add_apply,
    mul_diag (comm_above x y n) y.2 (by omega) (by omega),
    mul_diag y.2 (comm_above x y n) ht₂ (by omega)]

private lemma comm_four_entry (x y : UT) :
    (comm x y 4).1 0 5 =
      x.1 0 1 * y.1 1 2 * y.1 2 3 * y.1 3 4 * y.1 4 5 +
      y.1 0 1 * y.1 1 2 * y.1 2 3 * y.1 3 4 * x.1 4 5 := by
  rw [comm_step x y 3 4 1 rfl rfl rfl,
    comm_step x y 2 3 1 rfl rfl rfl, comm_step x y 2 4 2 rfl rfl rfl,
    comm_step x y 1 2 1 rfl rfl rfl, comm_step x y 1 3 2 rfl rfl rfl,
    comm_step x y 1 4 3 rfl rfl rfl, comm_step x y 0 1 1 rfl rfl rfl,
    comm_step x y 0 2 2 rfl rfl rfl, comm_step x y 0 3 3 rfl rfl rfl,
    comm_step x y 0 4 4 rfl rfl rfl]
  dsimp only [S_mo_144090.comm]
  ring_nf
  simp only [show (4 : ZMod 2) = 0 by decide, show (6 : ZMod 2) = 0 by decide,
    mul_zero, add_zero]

private lemma mul_super (u v : UT) {i j : Fin 6} (h : j.val = i.val + 1) :
    (u * v).1 i j = u.1 i j + v.1 i j := by
  change (u.1 + v.1 + u.1 * v.1) i j = _
  rw [Matrix.add_apply, Matrix.add_apply, above_mul u.2 v.2 (le_refl _) i j (by omega), add_zero]

private def middle : Subgroup UT where
  carrier := {u | u.1 1 2 = u.1 2 3}
  one_mem' := rfl
  mul_mem' {u v} hu hv := by
    show (u * v).1 1 2 = (u * v).1 2 3
    rw [mul_super u v rfl, mul_super u v rfl, hu, hv]
  inv_mem' {u} hu := by
    have h12 : u⁻¹.1 1 2 + u.1 1 2 = 0 := by rw [← mul_super u⁻¹ u rfl, inv_mul_cancel]; rfl
    have h23 : u⁻¹.1 2 3 + u.1 2 3 = 0 := by rw [← mul_super u⁻¹ u rfl, inv_mul_cancel]; rfl
    have h : u.1 1 2 = u.1 2 3 := hu
    show u⁻¹.1 1 2 = u⁻¹.1 2 3
    linear_combination h12 - h23 - h

private lemma four_trivial {y : UT} (hy : y ∉ middle) (x : UT) : comm x y 4 = 1 := by
  have hmul : y.1 1 2 * y.1 2 3 = 0 := (by decide : ∀ a b : ZMod 2, a ≠ b → a * b = 0) _ _ hy
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  by_cases hij : i = 0 ∧ j = 5
  · rcases hij with ⟨rfl, rfl⟩
    change (comm x y 4).1 0 5 = 0
    rw [comm_four_entry]
    linear_combination (x.1 0 1 * y.1 3 4 * y.1 4 5 + y.1 0 1 * y.1 3 4 * x.1 4 5) * hmul
  · exact comm_above x y 4 i j (by omega)

private def elem (a b : Fin 6) (hab : a.val + 1 ≤ b.val) : UT :=
  ⟨Matrix.of fun i j => if i = a ∧ j = b then 1 else 0, fun i j hij => by
    simp only [Matrix.of_apply]; split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; rfl]; omega⟩

private def wy : UT :=
  ⟨Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0, fun i j hij => by
    simp only [Matrix.of_apply]; split_ifs <;> [omega; rfl]⟩

private lemma comm_stable (x y : UT) {m : ℕ} (hm : comm x y m = 1) :
    ∀ r, comm x y (m + r) = 1
  | 0 => hm
  | r + 1 => by
    change (comm x y (m + r))⁻¹ * y⁻¹ * comm x y (m + r) * y = 1
    rw [comm_stable x y hm r]; simp

end OMA.P_mo_144090

open OMA.S_mo_144090 OMA.P_mo_144090 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144090.main) := by
  intro hmain
  have : Group.IsNilpotent UT := nil_UT
  have h5 : leftEngel UT 5 = Set.univ := Set.eq_univ_iff_forall.mpr fun y x =>
    Subtype.ext (above_six (comm_above x y 5))
  let wx := elem 0 1 (by decide)
  let wout := elem 1 2 (by decide)
  have h4ne : comm wx wy 4 ≠ 1 := fun h => by
    have h0 : (comm wx wy 4).1 0 5 = 0 := congrArg (fun u : UT => u.1 0 5) h
    rw [comm_four_entry] at h0
    simp [wx, elem, wy] at h0
  have hmin : ∀ m, 0 < m → m < 5 → leftEngel UT m ≠ Set.univ := fun m _ hm hall => by
    have h4 := comm_stable wx wy (Set.eq_univ_iff_forall.mp hall wy wx) (4 - m)
    exact h4ne (by rwa [show m + (4 - m) = 4 by omega] at h4)
  have hle : Subgroup.closure (leftEngel UT 4)ᶜ ≤ middle := by
    rw [Subgroup.closure_le]
    intro y hy
    by_contra hout
    exact hy fun x => four_trivial hout x
  have hmem : wout.1 1 2 = wout.1 2 3 := hle (by rw [hmain UT 5 (by decide) h5 hmin]; trivial)
  simp [wout, elem] at hmem
