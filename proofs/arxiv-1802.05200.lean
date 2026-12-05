import OMAStatements.S_arxiv_1802_05200
import Mathlib

/-!
Rank bound: write `N f` for the matrix with entries `N f i j = P(π j = i)` of a law `f` on
permutations. Prepending a lazy transposition `(a, b, p)` multiplies `N` on the left by the matrix
`A` with `(A v) i = (1 - p) v i + p v (swap a b i)`, whose kernel is trivial when `p ≠ 1/2` and at
most one-dimensional when `p = 1/2`. Kernel dimensions are subadditive under composition, so the
kernel of `N (law S)` has dimension at most the number of probabilities `1/2`. For a shuffle all
columns of `N` coincide, so every vector with coordinate sum zero lies in the kernel, which
therefore has dimension at least `n - 1`.

Minimal length: prepending `(a, b, 1/2)` to a shuffle gives a shuffle, and two consecutive lazy
transpositions `(a, b, 1/2), (a, b, p)` have the same law as `(a, b, 1/2)` alone. So replacing the
first probability by `1/2` gives a shuffle. If the first probability `p` differs from `1/2`, the
difference of the two laws is `(1/2 - p) (L σ - L (swap a b * σ))` for the law `L` of the tail,
so `L` is uniform and the tail is a shorter shuffle. The last probability is handled the same way
with right multiplication.
-/

open OMA.S_arxiv_1802_05200

namespace Arxiv180205200

open Classical

variable {n : ℕ}

theorem law_cons (a b : Fin n) (p : ℝ) (S : List (LazySwap n)) (σ : Equiv.Perm (Fin n)) :
    law ((a, b, p) :: S) σ = (1 - p) * law S σ + p * law S (Equiv.swap a b * σ) := rfl

theorem law_append (S : List (LazySwap n)) (a b : Fin n) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    law (S ++ [(a, b, p)]) σ = (1 - p) * law S σ + p * law S (σ * Equiv.swap a b) := by
  induction S generalizing σ with
  | nil =>
    simp only [List.nil_append, law_cons, law]
    simp only [mul_eq_one_comm]
  | cons x S ih =>
    obtain ⟨c, d, q⟩ := x
    simp only [List.cons_append, law_cons, ih, mul_assoc]
    ring

/-- The matrix `N f i j = P(π j = i)`. -/
noncomputable def N (f : Equiv.Perm (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ σ : Equiv.Perm (Fin n), if σ j = i then f σ else 0

/-- The matrix of a lazy transposition. -/
noncomputable def A (a b : Fin n) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (1 - p) * (if k = i then 1 else 0) + p * (if k = Equiv.swap a b i then 1 else 0)

theorem A_mulVec (a b : Fin n) (p : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (A a b p).mulVec v i = (1 - p) * v i + p * v (Equiv.swap a b i) := by
  simp only [Matrix.mulVec, dotProduct, A, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem N_cons (a b : Fin n) (p : ℝ) (S : List (LazySwap n)) :
    N (law ((a, b, p) :: S)) = A a b p * N (law S) := by
  ext i j
  have key : (∑ σ : Equiv.Perm (Fin n),
      if σ j = i then law S (Equiv.swap a b * σ) else 0) = N (law S) (Equiv.swap a b i) j := by
    unfold N
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Equiv.coe_mulLeft, ← mul_assoc, Equiv.swap_mul_self, one_mul,
      Equiv.Perm.mul_apply]
    by_cases h : τ j = Equiv.swap a b i
    · have : Equiv.swap a b (τ j) = i := by rw [h, Equiv.swap_apply_self]
      simp [h, this]
    · have : Equiv.swap a b (τ j) ≠ i := by
        intro h'
        apply h
        rw [← h', Equiv.swap_apply_self]
      simp [h, this]
  have lhs : N (law ((a, b, p) :: S)) i j =
      (1 - p) * N (law S) i j + p * N (law S) (Equiv.swap a b i) j := by
    rw [← key]
    unfold N
    simp only [law_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> ring
  rw [lhs, Matrix.mul_apply]
  simp only [A, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem N_nil : N (law ([] : List (LazySwap n))) = 1 := by
  ext i j
  unfold N
  simp only [law]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [Matrix.one_apply, eq_comm]
  · intro σ _ h
    simp [h]
  · simp

/-- Kernel dimensions are subadditive under composition. -/
theorem finrank_ker_comp_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f g : V →ₗ[ℝ] V) :
    Module.finrank ℝ (LinearMap.ker (f ∘ₗ g)) ≤
      Module.finrank ℝ (LinearMap.ker f) + Module.finrank ℝ (LinearMap.ker g) := by
  have h := LinearMap.lift_rank_comap_le (f := g) (LinearMap.ker f)
  rw [← LinearMap.ker_comp] at h
  simpa only [← Module.finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_le]
    using h

theorem finrank_ker_A (a b : Fin n) (p : ℝ) (hab : a ≠ b) :
    Module.finrank ℝ (LinearMap.ker (A a b p).mulVecLin) ≤ if p = 1 / 2 then 1 else 0 := by
  have hker : ∀ v : Fin n → ℝ, v ∈ LinearMap.ker (A a b p).mulVecLin →
      (∀ i, i ≠ a → i ≠ b → v i = 0) ∧ v a + v b = 0 ∧ (p ≠ 1 / 2 → v a = 0 ∧ v b = 0) := by
    intro v hv
    have hv' : ∀ i, (1 - p) * v i + p * v (Equiv.swap a b i) = 0 := by
      intro i
      have := congrFun (LinearMap.mem_ker.mp hv) i
      simpa [Matrix.mulVecLin_apply, A_mulVec] using this
    have ha := hv' a
    have hb := hv' b
    rw [Equiv.swap_apply_left] at ha
    rw [Equiv.swap_apply_right] at hb
    refine ⟨?_, by linarith, ?_⟩
    · intro i hia hib
      have := hv' i
      rw [Equiv.swap_apply_of_ne_of_ne hia hib] at this
      linarith
    · intro hp
      have hsub : (1 - 2 * p) * (v a - v b) = 0 := by linarith
      have h2 : 1 - 2 * p ≠ 0 := by
        intro h
        apply hp
        linarith
      have := (mul_eq_zero.mp hsub).resolve_left h2
      constructor <;> linarith
  split_ifs with hp
  · let w : Fin n → ℝ := Pi.single a 1 - Pi.single b 1
    have hle : LinearMap.ker (A a b p).mulVecLin ≤ Submodule.span ℝ {w} := by
      intro v hv
      obtain ⟨h0, hs, -⟩ := hker v hv
      rw [Submodule.mem_span_singleton]
      refine ⟨v a, ?_⟩
      funext i
      simp only [w, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hia : i = a
      · subst hia
        simp [Pi.single_apply, hab]
      · by_cases hib : i = b
        · subst hib
          simp [Pi.single_apply, Ne.symm hab]
          linarith
        · simp [Pi.single_apply, hia, hib, h0 i hia hib]
    calc Module.finrank ℝ (LinearMap.ker (A a b p).mulVecLin)
        ≤ Module.finrank ℝ (Submodule.span ℝ {w}) := Submodule.finrank_mono hle
      _ = 1 := by
        apply finrank_span_singleton
        intro h
        have := congrFun h a
        simp [w, Pi.single_apply, hab] at this
  · have hbot : LinearMap.ker (A a b p).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨h0, -, h1⟩ := hker v hv
      obtain ⟨ha, hb⟩ := h1 hp
      rw [Submodule.mem_bot]
      funext i
      by_cases hia : i = a
      · subst hia; simpa using ha
      · by_cases hib : i = b
        · subst hib; simpa using hb
        · simpa using h0 i hia hib
    rw [hbot, finrank_bot]

theorem finrank_ker_law (S : List (LazySwap n)) (hS : ∀ x ∈ S, Valid x) :
    Module.finrank ℝ (LinearMap.ker (N (law S)).mulVecLin) ≤
      (S.filter fun x => x.2.2 = 1 / 2).length := by
  induction S with
  | nil =>
    rw [N_nil, Matrix.mulVecLin_one, LinearMap.ker_id, finrank_bot]
    exact Nat.zero_le _
  | cons x S ih =>
    obtain ⟨a, b, p⟩ := x
    have hx : Valid (a, b, p) := hS _ List.mem_cons_self
    have ih' := ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))
    rw [N_cons, Matrix.mulVecLin_mul]
    have hc := finrank_ker_comp_le (A a b p).mulVecLin (N (law S)).mulVecLin
    have hA := finrank_ker_A a b p hx.1
    by_cases hp : p = 1 / 2
    · rw [if_pos hp] at hA
      rw [List.filter_cons_of_pos (by simpa using hp), List.length_cons]
      omega
    · rw [if_neg hp] at hA
      rw [List.filter_cons_of_neg (by simpa using hp)]
      omega

theorem rank_part (S : List (LazySwap n)) (hS : IsShuffle S) :
    n - 1 ≤ (S.filter fun x => x.2.2 = 1 / 2).length := by
  have hcol : ∀ i j j', N (law S) i j = N (law S) i j' := by
    intro i j j'
    unfold N
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j j'))]
    apply Finset.sum_congr rfl
    intro σ _
    simp [hS.2, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  let s : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, v j
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  have hle : LinearMap.ker s ≤ LinearMap.ker (N (law S)).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    funext i
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j0⟩⟩
    · exact isEmptyElim i
    · have hsum : ∑ j, v j = 0 := hv
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Finset.sum_congr rfl (fun j _ => by rw [hcol i j j0]), ← Finset.mul_sum, hsum,
        mul_zero]
  have rn := LinearMap.finrank_range_add_finrank_ker s
  have hr : Module.finrank ℝ (LinearMap.range s) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range s)
    simpa using this
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_ker_law S hS.1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rn
  omega

theorem head_part (a b : Fin n) (p : ℝ) (T : List (LazySwap n))
    (hS : IsShuffle ((a, b, p) :: T))
    (hmin : ∀ S' : List (LazySwap n), IsShuffle S' → ((a, b, p) :: T).length ≤ S'.length) :
    p = 1 / 2 := by
  by_contra hp
  set u : ℝ := 1 / (n.factorial : ℝ)
  have hU : ∀ σ, (1 / 2) * law T σ + (1 / 2) * law T (Equiv.swap a b * σ) = u := by
    intro σ
    have h1 := hS.2 σ
    have h2 := hS.2 (Equiv.swap a b * σ)
    rw [law_cons] at h1 h2
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h2
    have e : (1 / 2) * law ((a, b, p) :: T) σ +
        (1 / 2) * law ((a, b, p) :: T) (Equiv.swap a b * σ) = u := by
      rw [hS.2, hS.2]; ring
    rw [law_cons, law_cons, ← mul_assoc, Equiv.swap_mul_self, one_mul] at e
    linarith
  have hT : ∀ σ, law T σ = u := by
    intro σ
    have h1 := hS.2 σ
    rw [law_cons] at h1
    have h3 := hU σ
    have hd : (1 / 2 - p) * (law T σ - law T (Equiv.swap a b * σ)) = 0 := by linarith
    have hne : (1 / 2 - p) ≠ 0 := by
      intro h; apply hp; linarith
    have := (mul_eq_zero.mp hd).resolve_left hne
    linarith
  have := hmin T ⟨fun y hy => hS.1 y (List.mem_cons_of_mem _ hy), hT⟩
  simp at this

theorem last_part (a b : Fin n) (p : ℝ) (T : List (LazySwap n))
    (hS : IsShuffle (T ++ [(a, b, p)]))
    (hmin : ∀ S' : List (LazySwap n), IsShuffle S' → (T ++ [(a, b, p)]).length ≤ S'.length) :
    p = 1 / 2 := by
  by_contra hp
  set u : ℝ := 1 / (n.factorial : ℝ)
  have hU : ∀ σ, (1 / 2) * law T σ + (1 / 2) * law T (σ * Equiv.swap a b) = u := by
    intro σ
    have e : (1 / 2) * law (T ++ [(a, b, p)]) σ +
        (1 / 2) * law (T ++ [(a, b, p)]) (σ * Equiv.swap a b) = u := by
      rw [hS.2, hS.2]; ring
    rw [law_append, law_append, mul_assoc, Equiv.swap_mul_self, mul_one] at e
    linarith
  have hT : ∀ σ, law T σ = u := by
    intro σ
    have h1 := hS.2 σ
    rw [law_append] at h1
    have h3 := hU σ
    have hd : (1 / 2 - p) * (law T σ - law T (σ * Equiv.swap a b)) = 0 := by linarith
    have hne : (1 / 2 - p) ≠ 0 := by
      intro h; apply hp; linarith
    have := (mul_eq_zero.mp hd).resolve_left hne
    linarith
  have := hmin T ⟨fun y hy => hS.1 y (List.mem_append_left _ hy), hT⟩
  simp at this

theorem main_thm : ∀ (n : ℕ) (S : List (LazySwap n)), IsShuffle S →
    n - 1 ≤ (S.filter fun x => x.2.2 = 1 / 2).length ∧
    ((∀ S' : List (LazySwap n), IsShuffle S' → S.length ≤ S'.length) →
      (∀ x ∈ S.head?, x.2.2 = 1 / 2) ∧ (∀ x ∈ S.getLast?, x.2.2 = 1 / 2)) := by
  intro n S hS
  refine ⟨rank_part S hS, fun hmin => ⟨?_, ?_⟩⟩
  · intro x hx
    cases S with
    | nil => simp at hx
    | cons y T =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      obtain ⟨a, b, p⟩ := y
      exact head_part a b p T hS hmin
  · intro x hx
    have hS' := List.dropLast_append_getLast? x hx
    obtain ⟨a, b, p⟩ := x
    rw [← hS'] at hS hmin
    exact last_part a b p S.dropLast hS hmin

end Arxiv180205200

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_05200.main :=
  Arxiv180205200.main_thm
