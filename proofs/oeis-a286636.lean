import OMAStatements.S_oeis_a286636
import Mathlib

/-!
OEIS A286636, assuming the stated conference matrix conjecture for the inclusion from right to left.

Right to left: if `k` is even and `k = x ^ 2 + y ^ 2 + 1` then `x ^ 2 + y ^ 2` is odd, hence
`1 (mod 4)`, so `k % 4 = 2` and the conjecture gives the matrix.

Left to right is the classical necessary condition (Belevitch, Raghavarao), proved as in the
Bruck-Ryser-Chowla theorem. Let `w = k - 1` and `k = 4 t + 2`. From `A Aᵀ = w` the `k` linear forms
`x ↦ (Aᵀ x)_i` satisfy `∑ (Aᵀ x)_i ^ 2 = w ∑ x_i ^ 2` over the rationals. Write
`w = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2` and substitute, in each of the `t` blocks of four variables,
`x = H u / w` with `H` the matrix of the four-square identity: then `w ∑ x_i ^ 2` becomes
`∑ u_i ^ 2` on these `4 t` variables. A variable `u_0` with coefficient one can be removed together
with one form `L`: on a suitable hyperplane `u_0 = ℓ(rest)` one has `L = ± u_0`. After `4 t` such
steps two linear forms in two variables remain with `M_0 ^ 2 + M_1 ^ 2 = w (z_0 ^ 2 + z_1 ^ 2)`, so
`w` is a sum of two rational squares, hence of two integer squares (its primes `3 (mod 4)` occur to
even powers).
-/

namespace OMA.A286636

open OMA.S_oeis_a286636

/-- Removing one variable with coefficient one together with one linear form. -/
lemma elim {V : Type} [AddCommGroup V] [Module ℚ V] (Q : V → ℚ) (n : ℕ)
    (L : Fin (n + 1) → (ℚ × V →ₗ[ℚ] ℚ))
    (h : ∀ (t : ℚ) (x : V), ∑ i, (L i (t, x)) ^ 2 = t ^ 2 + Q x) :
    ∃ L' : Fin n → (V →ₗ[ℚ] ℚ), ∀ x : V, ∑ i, (L' i x) ^ 2 = Q x := by
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = L 0 (1, 0) := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : V →ₗ[ℚ] ℚ, ∀ x, ℓ₀ x = L 0 (0, x) :=
    ⟨(L 0).comp (LinearMap.inr ℚ ℚ V), fun x => rfl⟩
  have hdecomp : ∀ (t : ℚ) (x : V), L 0 (t, x) = t * c + ℓ₀ x := by
    intro t x
    have e : ((t, x) : ℚ × V) = t • ((1 : ℚ), (0 : V)) + ((0 : ℚ), x) := by
      ext <;> simp
    rw [e, map_add, map_smul, hc, hℓ₀]
    rfl
  obtain ⟨α, hα⟩ : ∃ α : ℚ, (α * c + 1) ^ 2 = α ^ 2 := by
    by_cases h1 : c = 1
    · exact ⟨-1 / 2, by rw [h1]; norm_num⟩
    · have h1' : (1 - c) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      refine ⟨1 / (1 - c), ?_⟩
      have e : 1 / (1 - c) * c + 1 = 1 / (1 - c) := by
        field_simp
        ring
      rw [e]
  refine ⟨fun i => (L i.succ).comp (LinearMap.prod (α • ℓ₀) LinearMap.id), ?_⟩
  intro x
  have h0 := h (α * ℓ₀ x) x
  rw [Fin.sum_univ_succ] at h0
  have h1 : (L 0 (α * ℓ₀ x, x)) ^ 2 = (α * ℓ₀ x) ^ 2 := by
    rw [hdecomp]
    have e2 : α * ℓ₀ x * c + ℓ₀ x = (α * c + 1) * ℓ₀ x := by ring
    rw [e2, mul_pow, hα, mul_pow]
  have h2 : ∑ i : Fin n, ((L i.succ).comp (LinearMap.prod (α • ℓ₀) LinearMap.id) x) ^ 2 =
      ∑ i : Fin n, (L i.succ (α * ℓ₀ x, x)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [h2]
  linarith

/-- Removing `j` variables with coefficient one together with `j` linear forms. -/
lemma remove_ones : ∀ (j : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V] (Q : V → ℚ) (n : ℕ)
    (L : Fin (n + j) → ((Fin j → ℚ) × V →ₗ[ℚ] ℚ)),
    (∀ (u : Fin j → ℚ) (x : V), ∑ i, (L i (u, x)) ^ 2 = ∑ a, (u a) ^ 2 + Q x) →
    ∃ L' : Fin n → (V →ₗ[ℚ] ℚ), ∀ x : V, ∑ i, (L' i x) ^ 2 = Q x := by
  intro j
  induction j with
  | zero =>
    intro V _ _ Q n L h
    refine ⟨fun i => (L i).comp (LinearMap.inr ℚ (Fin 0 → ℚ) V), ?_⟩
    intro x
    have h0 := h 0 x
    simpa using h0
  | succ j ih =>
    intro V _ _ Q n L h
    obtain ⟨ι, hι⟩ : ∃ ι : ℚ × ((Fin j → ℚ) × V) →ₗ[ℚ] (Fin (j + 1) → ℚ) × V,
        ∀ t u x, ι (t, (u, x)) = (Fin.cons t u, x) := by
      refine ⟨LinearMap.prod (LinearMap.pi
        (Fin.cons (LinearMap.fst ℚ ℚ ((Fin j → ℚ) × V))
          (fun a => (LinearMap.proj a).comp ((LinearMap.fst ℚ (Fin j → ℚ) V).comp
            (LinearMap.snd ℚ ℚ ((Fin j → ℚ) × V)))) :
          Fin (j + 1) → (ℚ × ((Fin j → ℚ) × V) →ₗ[ℚ] ℚ)))
        ((LinearMap.snd ℚ (Fin j → ℚ) V).comp (LinearMap.snd ℚ ℚ ((Fin j → ℚ) × V))), ?_⟩
      intro t u x
      refine Prod.ext ?_ rfl
      funext i
      refine Fin.cases ?_ (fun a => ?_) i
      · simp
      · simp
    obtain ⟨L1, hL1⟩ := elim (V := (Fin j → ℚ) × V) (fun p => ∑ a, (p.1 a) ^ 2 + Q p.2) (n + j)
      (fun i => (L i).comp ι) (by
        intro t p
        obtain ⟨u, x⟩ := p
        simp only [LinearMap.comp_apply, hι]
        refine (h (Fin.cons t u) x).trans ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring)
    exact ih Q n L1 (fun u x => hL1 (u, x))

/-- The matrix of the four-square identity. -/
def Hmat (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

lemma Hmat_sq (a b c d : ℚ) (v : Fin 4 → ℚ) :
    ∑ pos : Fin 4, ((Hmat a b c d).mulVec v pos) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ l : Fin 4, (v l) ^ 2 := by
  simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma rat_two_squares (t : ℕ) (B : Matrix (Fin (t * 4 + 2)) (Fin (t * 4 + 2)) ℚ) (w : ℚ)
    (hw : w ≠ 0) (hB : B * B.transpose = w • (1 : Matrix (Fin (t * 4 + 2)) (Fin (t * 4 + 2)) ℚ))
    (a b c d : ℚ) (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = w) :
    ∃ x y : ℚ, w = x ^ 2 + y ^ 2 := by
  have hid : ∀ x : Fin (t * 4 + 2) → ℚ,
      ∑ i, (B.transpose.mulVec x i) ^ 2 = w * ∑ i, (x i) ^ 2 := by
    intro x
    have h1 : ∑ i, (B.transpose.mulVec x i) ^ 2 =
        dotProduct (B.transpose.mulVec x) (B.transpose.mulVec x) := by
      simp [dotProduct, sq]
    have h2 : ∑ i, (x i) ^ 2 = dotProduct x x := by
      simp [dotProduct, sq]
    rw [h1, h2]
    calc dotProduct (B.transpose.mulVec x) (B.transpose.mulVec x)
        = dotProduct (Matrix.vecMul x B) (B.transpose.mulVec x) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct x (B.mulVec (B.transpose.mulVec x)) :=
          (Matrix.dotProduct_mulVec x B _).symm
      _ = dotProduct x ((B * B.transpose).mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = w * dotProduct x x := by
          rw [hB]
          simp [Matrix.smul_mulVec, dotProduct_smul]
  obtain ⟨e, he⟩ : ∃ e : (Fin t × Fin 4) ⊕ Fin 2 ≃ Fin (t * 4 + 2), True :=
    ⟨(Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv, trivial⟩
  obtain ⟨τ', hτ'l, hτ'r⟩ : ∃ τ' : (Fin (t * 4) → ℚ) × (Fin 2 → ℚ) →ₗ[ℚ]
      ((Fin t × Fin 4) ⊕ Fin 2 → ℚ),
      (∀ (p : (Fin (t * 4) → ℚ) × (Fin 2 → ℚ)) (blk : Fin t) (pos : Fin 4),
        τ' p (Sum.inl (blk, pos)) =
          (1 / w) * (Hmat a b c d).mulVec (fun l => p.1 (finProdFinEquiv (blk, l))) pos) ∧
      (∀ (p : (Fin (t * 4) → ℚ) × (Fin 2 → ℚ)) (cc : Fin 2), τ' p (Sum.inr cc) = p.2 cc) := by
    refine ⟨LinearMap.pi (fun s => Sum.elim
      (fun bp : Fin t × Fin 4 => (1 / w) • ((LinearMap.proj bp.2).comp
        ((Matrix.mulVecLin (Hmat a b c d)).comp
          ((LinearMap.funLeft ℚ ℚ (fun l : Fin 4 => finProdFinEquiv (bp.1, l))).comp
            (LinearMap.fst ℚ (Fin (t * 4) → ℚ) (Fin 2 → ℚ))))))
      (fun cc : Fin 2 => (LinearMap.proj cc).comp
        (LinearMap.snd ℚ (Fin (t * 4) → ℚ) (Fin 2 → ℚ))) s), ?_, ?_⟩
    · intro p blk pos
      rfl
    · intro p cc
      rfl
  have hτ : ∀ p : (Fin (t * 4) → ℚ) × (Fin 2 → ℚ),
      w * ∑ i, (τ' p (e.symm i)) ^ 2 = ∑ a, (p.1 a) ^ 2 + w * ∑ cc, (p.2 cc) ^ 2 := by
    intro p
    have h1 : ∑ i, (τ' p (e.symm i)) ^ 2 = ∑ s, (τ' p s) ^ 2 :=
      Equiv.sum_comp e.symm (fun s => (τ' p s) ^ 2)
    have h2 : ∀ blk : Fin t, ∑ pos : Fin 4,
        ((1 / w) * (Hmat a b c d).mulVec (fun l => p.1 (finProdFinEquiv (blk, l))) pos) ^ 2 =
        (1 / w) * ∑ l : Fin 4, (p.1 (finProdFinEquiv (blk, l))) ^ 2 := by
      intro blk
      simp only [mul_pow]
      rw [← Finset.mul_sum, Hmat_sq, habcd]
      field_simp
    have h3 : ∑ blk : Fin t, ∑ l : Fin 4, (p.1 (finProdFinEquiv (blk, l))) ^ 2 =
        ∑ a, (p.1 a) ^ 2 := by
      rw [← Fintype.sum_prod_type (f := fun bp : Fin t × Fin 4 => (p.1 (finProdFinEquiv bp)) ^ 2)]
      exact Equiv.sum_comp finProdFinEquiv (fun a => (p.1 a) ^ 2)
    rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hτ'l, hτ'r, h2]
    rw [← Finset.mul_sum, h3, mul_add, ← mul_assoc, mul_one_div_cancel hw, one_mul]
  obtain ⟨M, hM⟩ := remove_ones (t * 4) (V := Fin 2 → ℚ) (fun z => w * ∑ cc, (z cc) ^ 2) 2
    (fun i => (LinearMap.proj (finCongr (Nat.add_comm 2 (t * 4)) i)).comp
      ((Matrix.mulVecLin B.transpose).comp ((LinearMap.funLeft ℚ ℚ e.symm).comp τ'))) (by
      intro u z
      have h1 := hid (fun i => τ' (u, z) (e.symm i))
      have h2 := hτ (u, z)
      have h3 : ∑ i : Fin (2 + t * 4),
          (B.transpose.mulVec (fun i => τ' (u, z) (e.symm i))
            (finCongr (Nat.add_comm 2 (t * 4)) i)) ^ 2 =
          ∑ i', (B.transpose.mulVec (fun i => τ' (u, z) (e.symm i)) i') ^ 2 :=
        Equiv.sum_comp (finCongr (Nat.add_comm 2 (t * 4)))
          (fun i' => (B.transpose.mulVec (fun i => τ' (u, z) (e.symm i)) i') ^ 2)
      refine Eq.trans ?_ (h3.trans (h1.trans h2))
      rfl)
  have hfin := hM (Pi.single 0 1)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hfin
  refine ⟨M 0 (Pi.single 0 1), M 1 (Pi.single 0 1), ?_⟩
  simp at hfin
  linarith

lemma nat_of_rat (w : ℕ) (x y : ℚ) (h : (w : ℚ) = x ^ 2 + y ^ 2) :
    ∃ a b : ℕ, w = a ^ 2 + b ^ 2 := by
  have h1 : (w : ℚ) * ((x.den : ℚ) * y.den) ^ 2 =
      ((x.num : ℚ) * y.den) ^ 2 + ((y.num : ℚ) * x.den) ^ 2 := by
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y, h]
    ring
  have h2 : (w : ℤ) * ((x.den : ℤ) * y.den) ^ 2 =
      (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 := by exact_mod_cast h1
  have hN : w * (x.den * y.den) ^ 2 =
      (x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs]
    exact h2
  have hsum : ∃ a b : ℕ, w * (x.den * y.den) ^ 2 = a ^ 2 + b ^ 2 := ⟨_, _, hN⟩
  rw [Nat.eq_sq_add_sq_iff] at hsum ⊢
  intro q hq hq3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : Fact q.Prime := ⟨hqp⟩
  have hw0 : w ≠ 0 := (Nat.mem_primeFactors.1 hq).2.2
  have hc0 : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_ne_zero y.den_ne_zero
  have hmem : q ∈ (w * (x.den * y.den) ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hqp, Dvd.dvd.mul_right (Nat.dvd_of_mem_primeFactors hq) _,
      Nat.mul_ne_zero hw0 (pow_ne_zero 2 hc0)⟩
  have h3 := hsum q hmem hq3
  rw [padicValNat.mul hw0 (pow_ne_zero 2 hc0), padicValNat.pow (x.den * y.den) 2] at h3
  rcases h3 with ⟨r, hr⟩
  exact ⟨r - padicValNat q (x.den * y.den), by omega⟩

end OMA.A286636

open OMA.S_oeis_a286636 OMA.A286636 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286636.main := by
  intro hC
  ext k
  constructor
  · rintro ⟨hk4, A, -, hA⟩
    have heven : Even k := ⟨k / 2, by omega⟩
    refine ⟨heven, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = t * 4 + 2 := ⟨k / 4, by omega⟩
    have hB : A.map (Int.castRingHom ℚ) * (A.map (Int.castRingHom ℚ)).transpose =
        ((t * 4 + 1 : ℕ) : ℚ) • (1 : Matrix (Fin (t * 4 + 2)) (Fin (t * 4 + 2)) ℚ) := by
      have h1 : (A * A.transpose).map (Int.castRingHom ℚ) =
          A.map (Int.castRingHom ℚ) * (A.map (Int.castRingHom ℚ)).transpose := by
        rw [Matrix.map_mul, Matrix.transpose_map]
      rw [← h1, hA]
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        simp only [smul_eq_mul, mul_one, map_sub, map_natCast, map_one]
        push_cast
        ring
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
        simp
    obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (t * 4 + 1)
    obtain ⟨x, y, hxy⟩ := rat_two_squares t _ ((t * 4 + 1 : ℕ) : ℚ)
      (by exact_mod_cast Nat.succ_ne_zero (t * 4)) hB a b c d (by exact_mod_cast habcd)
    obtain ⟨x', y', h'⟩ := nat_of_rat (t * 4 + 1) x y hxy
    exact ⟨x', y', by omega⟩
  · rintro ⟨heven, x, y, hxy⟩
    have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      have h4 : x % 4 < 4 := Nat.mod_lt x (by norm_num)
      rw [Nat.pow_mod]
      interval_cases x % 4 <;> simp
    have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      have h4 : y % 4 < 4 := Nat.mod_lt y (by norm_num)
      rw [Nat.pow_mod]
      interval_cases y % 4 <;> simp
    obtain ⟨r, hr⟩ := heven
    have hk4 : k % 4 = 2 := by omega
    exact ⟨hk4, hC k hk4 ⟨x, y, by omega⟩⟩
