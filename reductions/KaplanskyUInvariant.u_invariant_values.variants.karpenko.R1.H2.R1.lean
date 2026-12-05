import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1
import Mathlib

/-!
# Countable generic-quadric towers for odd u-invariants

This reduction separates a maximal-index diagonal seed from its geometric
preservation criterion. For a nondegenerate form of odd dimension, the even
Clifford algebra has maximal index when it is a division algebra. Its
finite-dimensionality makes absence of zero divisors an equivalent seed condition.
Karpenko, *Fields of any u-invariant but a 2-power minus 1 or 3*, conditions
(4.1), (4.2), (5.1) and Theorem 5.2, motivates the two hypotheses.

The chart, formation of the square-root field, diagonal restriction, and
passage to a single limit field are proved below. The tower enumeration and
diagonal restriction generalize the nine-dimensional arguments in
`reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.lean`
(blob f85ee1fc0045ca44307b7a842ea74b6794aab156). The limit uses Mathlib's
field direct limit. All fields in the construction have universe zero.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1

open KaplanskyUInvariant

/-- Countable maximal-index seeds of the required dimensions. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd (k + 1) → 9 ≤ k + 1 →
    (∀ r, 2^r ≠ k + 2) → (∀ r, 2^r ≠ k + 4) →
    ∃ (K : Type) (_ : Field K) (_ : NeZero (2 : K)) (_ : Countable K)
      (a : Fin (k+1) → K),
      (∀ i, a i ≠ 0) ∧
      (∀ x : Fin (k+1) → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a))

/-- An anisotropy criterion containing the maximal-index seeds and stable
under passage to the field of a generic point of a nondegenerate quadric.
Here the projective chart has first coordinate 1, then k algebraically
independent coordinates, and a last coordinate which generates the
remaining extension subject to the quadric equation. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd (k + 1) → 9 ≤ k + 1 →
    (∀ r, 2^r ≠ k + 2) → (∀ r, 2^r ≠ k + 4) →
    ∃ P : ∀ (K : Type), Field K → (Fin (k+1) → K) → Prop,
      (∀ (K : Type) [hF : Field K] [NeZero (2 : K)] [Countable K] (a : Fin (k+1) → K),
        (∀ i, a i ≠ 0) →
        (∀ x : Fin (k+1) → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
        NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) → P K hF a) ∧
      (∀ (K : Type) [hF : Field K] [NeZero (2 : K)] [Countable K] (a : Fin (k+1) → K),
        P K hF a → ∀ x : Fin (k+1) → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
      ∀ (K : Type) [hF : Field K] [NeZero (2 : K)] [Countable K] (a : Fin (k+1) → K),
        P K hF a → ∀ b : Fin (k+2) → K, (∀ i, b i ≠ 0) →
        ∀ (B : Type) [Field B] [Countable B] [Algebra K B] (t : Fin k → B),
          AlgebraicIndependent K t → IntermediateField.adjoin K (Set.range t) = ⊤ →
        ∀ (L : Type) [hL : Field L] [Countable L] [Algebra B L] (z : L),
          IntermediateField.adjoin B {z} = ⊤ →
          let f := (algebraMap B L).comp (algebraMap K B)
          let y := Fin.snoc (α := fun _ => L)
            (fun i : Fin (k+1) => algebraMap B L (Fin.cons (α := fun _ => B) 1 t i)) z
          (∑ i, f (b i) * (y i)^2) = 0 → P L hL (fun i => f (a i))


/- Transition homomorphism family for a countable directed sequence of fields. -/
lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · have hln : l ≤ n := le_trans h₁ hmn
        rw [trans_succ hmn, trans_succ hln, ih h₁ hmn x]
      · have hm : m = n + 1 := by omega
        subst hm
        exact trans_self (n + 1) (trans l (n + 1) h₁ x)
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

/- Direct limit (colimit) field of a countable directed sequence of fields in Type 0,
with compatible stage embeddings and finite-tuple lifting to a common stage. -/
lemma exists_direct_limit_field (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let _ : DirectedSystem K (fun i j h => trans i j h) :=
    ⟨fun {_} x => trans_self _ x, fun {_ _ _} h₁ h₂ x => trans_comp h₁ h₂ x⟩
  let emb := DirectLimit.Ring.of K trans
  refine ⟨DirectLimit K trans, inferInstance, emb, ?_, ?_⟩
  · intro n x
    have h : trans n (n + 1) (Nat.le_succ n) x = step n x := by
      rw [trans_succ (le_refl n), trans_self]
    rw [← h]
    exact DirectLimit.Ring.of_f _ _
  · intro d v
    choose stage repr hrepr using fun i => DirectLimit.exists_eq_mk trans (v i)
    let N := Finset.univ.sup stage
    have hstage (i : Fin d) : stage i ≤ N := Finset.le_sup (Finset.mem_univ i)
    refine ⟨N, fun i => trans (stage i) N (hstage i) (repr i), fun i => ?_⟩
    exact (hrepr i).trans (DirectLimit.Ring.of_f (hstage i) (repr i)).symm

/-- Generalization of the countable tower proof of
`exists_u_invariant_nine_field_of_H1_H2` in the nine-dimensional reduction. -/
lemma exists_field_of_preserved_diagonal_predicate (d : ℕ)
    (P : ∀ (K : Type), Field K → (Fin d → K) → Prop)
    (hseed : ∃ (K : Type) (hF : Field K) (_ : NeZero (2 : K)) (_ : Countable K)
      (a : Fin d → K), P K hF a)
    (han : ∀ (K : Type) [hF : Field K] [NeZero (2 : K)] [Countable K]
      (a : Fin d → K), P K hF a →
      ∀ x : Fin d → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hext : ∀ (K : Type) [hF : Field K] [NeZero (2 : K)] [Countable K]
      (a : Fin d → K), P K hF a → ∀ b : Fin (d + 1) → K, (∀ j, b j ≠ 0) →
      ∃ (K' : Type) (hF' : Field K') (_ : Countable K') (f : K →+* K'),
        (∃ y : Fin (d + 1) → K', y ≠ 0 ∧ (∑ j, f (b j) * y j ^ 2) = 0) ∧
        P K' hF' (fun i => f (a i))) :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)) (a : Fin d → F),
      (∀ x : Fin d → F, (∑ i : Fin d, a i * x i ^ 2) = 0 → x = 0) ∧
      (∀ b : Fin (d + 1) → F, ∃ y : Fin (d + 1) → F, y ≠ 0 ∧ (∑ j : Fin (d + 1), b j * y j ^ 2) = 0) := by
  classical
  let Stage : Type 1 :=
    Σ (K : Type) (hF : Field K),
      let _ : Field K := hF
      Σ (a : Fin d → K),
        PLift (NeZero (2 : K) ∧ Countable K ∧ P K hF a) × (ℕ → ℕ → (Fin (d + 1) → K))
  have hex_enum : ∀ (K : Type) [Field K] [Countable K],
      ∃ e : ℕ → (Fin (d + 1) → K), Function.Surjective e := by
    intro K _ _
    have : Nonempty (Fin (d + 1) → K) := ⟨0⟩
    exact exists_surjective_nat (Fin (d + 1) → K)
  obtain ⟨K₀, hF₀, h2₀, hC₀, a₀, ha₀⟩ := hseed
  let enum₀ : ℕ → (Fin (d + 1) → K₀) := Classical.choose (hex_enum K₀)
  have henum₀ : Function.Surjective enum₀ := Classical.choose_spec (hex_enum K₀)
  let base : Stage :=
    ⟨K₀, hF₀, a₀, ⟨⟨h2₀, hC₀, ha₀⟩⟩, fun _ m => enum₀ m⟩
  have hadv : ∀ (n : ℕ) (st : Stage),
      let _ : Field st.1 := st.2.1
      ∃ (st' : Stage),
        let _ : Field st'.1 := st'.2.1
        ∃ (f : st.1 →+* st'.1),
          (∀ i : Fin d, st'.2.2.1 i = f (st.2.2.1 i)) ∧
          (∃ y : Fin (d + 1) → st'.1, y ≠ 0 ∧
            (∑ j : Fin (d + 1), f (st.2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective (st'.2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → st'.2.2.2.2 r m j = f (st.2.2.2.2 r m j)) := by
    intro n st
    rcases st with ⟨K, hF, a, ⟨⟨h2, hC, ha_ess⟩⟩, S⟩
    let _ : Field K := hF
    have : NeZero (2 : K) := h2
    have : Countable K := hC
    let b : Fin (d + 1) → K := S (Nat.unpair n).1 (Nat.unpair n).2
    by_cases hb : ∀ j : Fin (d + 1), b j ≠ 0
    · obtain ⟨K', hF', hC', f, ⟨y, hy0, hy_eq⟩, ha'⟩ :=
        hext K a ha_ess b hb
      let _ : Field K' := hF'
      have : Countable K' := hC'
      have h2' : NeZero (2 : K') := by
        refine ⟨fun h => ?_⟩
        have hmap : f (2 : K) = (0 : K') := by
          rw [map_ofNat]
          exact h
        exact NeZero.ne (2 : K) (f.injective (by rw [hmap, map_zero]))
      obtain ⟨e', he'⟩ := hex_enum K'
      let S' : ℕ → ℕ → (Fin (d + 1) → K') := fun r m =>
        if r = n + 1 then e' m else fun j => f (S r m j)
      let st' : Stage :=
        ⟨K', hF', fun i => f (a i), ⟨⟨h2', hC', ha'⟩⟩, S'⟩
      refine ⟨st', f, fun _ => rfl, ⟨y, hy0, hy_eq⟩, ?_, ?_⟩
      · intro w
        obtain ⟨m, hm⟩ := he' w
        refine ⟨m, ?_⟩
        change S' (n + 1) m = w
        simp [S', hm]
      · intro r m j hr
        change S' r m j = f (S r m j)
        simp [S', hr]
    · push Not at hb
      obtain ⟨j₀, hj₀⟩ := hb
      obtain ⟨e', he'⟩ := hex_enum K
      let S' : ℕ → ℕ → (Fin (d + 1) → K) := fun r m =>
        if r = n + 1 then e' m else S r m
      let st' : Stage := ⟨K, hF, a, ⟨⟨h2, hC, ha_ess⟩⟩, S'⟩
      refine ⟨st', RingHom.id K, fun _ => rfl, ?_, ?_, ?_⟩
      · refine ⟨Pi.single j₀ (1 : K), ?_, ?_⟩
        · intro h
          have h0 : (Pi.single j₀ (1 : K) : Fin (d + 1) → K) j₀ = 0 := congrFun h j₀
          simp only [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        · rw [Finset.sum_eq_single j₀]
          · change b j₀ * ((Pi.single j₀ (1 : K) : Fin (d + 1) → K) j₀) ^ 2 = 0
            rw [hj₀, zero_mul]
          · intro j _ hj
            simp only [RingHom.id_apply, Pi.single_eq_of_ne hj]
            ring
          · intro h
            exact absurd (Finset.mem_univ j₀) h
      · intro w
        obtain ⟨m, hm⟩ := he' w
        refine ⟨m, ?_⟩
        change S' (n + 1) m = w
        simp [S', hm]
      · intro r m j hr
        change S' r m j = S r m j
        simp [S', hr]
  have htower_ex : ∃ (tower : ℕ → Stage),
      Function.Surjective ((tower 0).2.2.2.2 0) ∧
      ∀ n : ℕ,
        let _ : Field (tower n).1 := (tower n).2.1
        let _ : Field (tower (n + 1)).1 := (tower (n + 1)).2.1
        ∃ f : (tower n).1 →+* (tower (n + 1)).1,
          (∀ i : Fin d, (tower (n + 1)).2.2.1 i = f ((tower n).2.2.1 i)) ∧
          (∃ y : Fin (d + 1) → (tower (n + 1)).1, y ≠ 0 ∧
            (∑ j : Fin (d + 1), f ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective ((tower (n + 1)).2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → (tower (n + 1)).2.2.2.2 r m j = f ((tower n).2.2.2.2 r m j)) :=
    ⟨Nat.rec base fun n st => Classical.choose (hadv n st), henum₀,
      fun n => Classical.choose_spec (hadv n _)⟩
  obtain ⟨tower, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun n => (tower n).1
  let _ : ∀ n, Field (K n) := fun n => (tower n).2.1
  let step : ∀ n, K n →+* K (n + 1) := fun n => Classical.choose (hstep_ex n)
  have hstep_a : ∀ n (i : Fin d), (tower (n + 1)).2.2.1 i = step n ((tower n).2.2.1 i) :=
    fun n => (Classical.choose_spec (hstep_ex n)).1
  have hstep_kill : ∀ n, ∃ y : Fin (d + 1) → K (n + 1), y ≠ 0 ∧
      (∑ j : Fin (d + 1), step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.1
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ n => exact (Classical.choose_spec (hstep_ex n)).2.2.1
  have hstep_S : ∀ n r m j, r ≠ n + 1 →
      (tower (n + 1)).2.2.2.2 r m j = step n ((tower n).2.2.2.2 r m j) :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.2.2
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_field K step
  let _ : Field F := hFieldF
  have h2F : NeZero (2 : F) := by
    refine ⟨fun h => ?_⟩
    have hmap : emb 0 (2 : K 0) = (0 : F) := by
      rw [map_ofNat]
      exact h
    have h20 : (2 : K 0) ≠ 0 := (tower 0).2.2.2.1.down.1.out
    exact h20 ((emb 0).injective (by rw [hmap, map_zero]))
  have hemb_a : ∀ n (i : Fin d), emb n ((tower n).2.2.1 i) = emb 0 ((tower 0).2.2.1 i) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro i
      rw [hstep_a n i, hemb_step n, ih i]
  have hemb_S : ∀ {r n : ℕ} (h : r ≤ n) (m : ℕ) (j : Fin (d + 1)),
      emb n ((tower n).2.2.2.2 r m j) = emb r ((tower r).2.2.2.2 r m j) := by
    intro r n
    induction n with
    | zero =>
      intro h m j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ n ih =>
      intro h m j
      by_cases hrn : r ≤ n
      · have hne : r ≠ n + 1 := by omega
        rw [hstep_S n r m j hne, hemb_step n, ih hrn m j]
      · have hr : r = n + 1 := by omega
        subst hr
        rfl
  let aF : Fin d → F := fun i => emb 0 ((tower 0).2.2.1 i)
  refine ⟨F, hFieldF, h2F, aF, ?_, ?_⟩
  · intro x hx
    obtain ⟨N, w, hw⟩ := hlift d x
    have hsum_emb : emb N (∑ i : Fin d, (tower N).2.2.1 i * w i ^ 2) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin d,
          emb N ((tower N).2.2.1 i * w i ^ 2) = aF i * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, hemb_a N i, hw i]
      simp only [hterm]
      exact hx
    have hsum_N : (∑ i : Fin d, (tower N).2.2.1 i * w i ^ 2) = 0 :=
      (emb N).injective (by rw [hsum_emb, map_zero])
    let : NeZero (2 : K N) := (tower N).2.2.2.1.down.1
    let : Countable (K N) := (tower N).2.2.2.1.down.2.1
    have hw0 : w = 0 := han (K N) _ (tower N).2.2.2.1.down.2.2 w hsum_N
    funext i
    rw [hw i, hw0]
    exact map_zero (emb N)
  · intro b
    obtain ⟨r, b₀, hb₀⟩ := hlift (d + 1) b
    obtain ⟨m, hm⟩ := hstep_surj r b₀
    let n : ℕ := Nat.pair r m
    have hrn : r ≤ n := Nat.left_le_pair r m
    have hunp : Nat.unpair n = (r, m) := Nat.unpair_pair r m
    obtain ⟨y, hy0, hy_eq⟩ := hstep_kill n
    refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
    · intro h
      apply hy0
      funext j
      have hj : emb (n + 1) (y j) = 0 := congrFun h j
      exact (emb (n + 1)).injective (by rw [hj, Pi.zero_apply, map_zero])
    · have hpush : emb (n + 1) (∑ j : Fin (d + 1),
          step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 := by
        rw [hy_eq, map_zero]
      rw [map_sum] at hpush
      have hterm : ∀ j : Fin (d + 1),
          emb (n + 1) (step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
            b j * (emb (n + 1) (y j)) ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_step n, hunp, hemb_S hrn m j]
        have hbj : (tower r).2.2.2.2 r m j = b₀ j := congrFun hm j
        rw [hbj, ← hb₀ j]
      simp only [hterm] at hpush
      exact hpush

/- Generalizes `isGreatest_anisotropicDims_nine_of_forms` from the Open Math Agents
reduction `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.lean`. -/
lemma isGreatest_anisotropicDims_of_forms (F : Type*) [Field F] [NeZero (2 : F)]
    {d : ℕ} (a : Fin d → F)
    (ha : ∀ x : Fin d → F, (∑ i : Fin d, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin (d + 1) → F, ∃ y : Fin (d + 1) → F, y ≠ 0 ∧ (∑ j : Fin (d + 1), b j * y j ^ 2) = 0) :
    IsGreatest (QuadraticForm.anisotropicDims F) d := by
  refine ⟨?_, ?_⟩
  · rw [QuadraticForm.mem_anisotropicDims_iff]
    refine ⟨QuadraticMap.weightedSumSquares F a, fun x hx => ha x ?_⟩
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  · intro n hn
    rcases QuadraticForm.mem_anisotropicDims_iff.mp hn with ⟨Q, hQ⟩
    by_contra hlt
    have hnNext : d + 1 ≤ n := by omega
    let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hfr : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    let emb : Fin (d + 1) ↪ Fin (Module.finrank F (Fin n → F)) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h =>
        Fin.ext (congrArg (Fin.val (n := Module.finrank F (Fin n → F))) h)⟩
    let b : Fin (d + 1) → F := fun j => w (emb j)
    obtain ⟨y, hy0, hy_eq⟩ := hb b
    let z : Fin (Module.finrank F (Fin n → F)) → F := fun i =>
      if hi : i.val < d + 1 then y ⟨i.val, hi⟩ else 0
    have hz_emb : ∀ j : Fin (d + 1), z (emb j) = y j := by
      intro j
      change (if hi : j.val < d + 1 then y ⟨j.val, hi⟩ else 0) = y j
      split_ifs with hi
      · rfl
      · exact absurd j.isLt hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy0
      funext j
      have h0 : z (emb j) = 0 := congrFun hz0 (emb j)
      rwa [hz_emb j] at h0
    have hz_val : QuadraticMap.weightedSumSquares F w z = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      have hsub : (Finset.univ.map emb) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hterm : ∀ j : Fin (d + 1), w (emb j) • (z (emb j) * z (emb j)) = b j * y j ^ 2 := by
          intro j
          rw [hz_emb j, smul_eq_mul, sq]
        simp only [hterm]
        exact hy_eq
      · intro i _ hi
        have hge : ¬ i.val < d + 1 := by
          intro hltNext
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hltNext⟩, Finset.mem_univ _, Fin.ext rfl⟩
        change w i • ((if h : i.val < d + 1 then y ⟨i.val, h⟩ else 0) *
          (if h : i.val < d + 1 then y ⟨i.val, h⟩ else 0)) = 0
        simp [hge]
    have hv0 : e.symm z = 0 := hQ (e.symm z) (by rw [e.symm.map_app, hz_val])
    have hz0 : z = 0 := by
      have h1 : e (e.symm z) = e 0 := congrArg e hv0
      simpa using h1
    exact hz_ne hz0

/-- A square root over a countable field can be taken in a countable field it generates. -/
theorem exists_countable_adjoin_sqRoot (B : Type) [Field B] [Countable B] (c : B) :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : Algebra B L) (z : L),
      z ^ 2 = algebraMap B L c ∧ IntermediateField.adjoin B {z} = ⊤ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap B (AlgebraicClosure B) c) (n := 2) (by decide)
  let K : IntermediateField B (AlgebraicClosure B) := IntermediateField.adjoin B {r}
  let z : K := ⟨r, IntermediateField.subset_adjoin B {r} (Set.mem_singleton r)⟩
  let : FiniteDimensional B K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  refine ⟨K, inferInstance, Finsupp.Countable.of_moduleFinite (R := B), inferInstance, z, ?_, ?_⟩
  · exact Subtype.ext hr
  · apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, Set.image_singleton, IntermediateField.lift_top]

lemma exists_countable_rational_extension (K : Type) [Field K] [Countable K] (k : ℕ) :
    ∃ (B : Type) (_ : Field B) (_ : Countable B) (_ : Algebra K B) (t : Fin k → B),
      AlgebraicIndependent K t ∧ IntermediateField.adjoin K (Set.range t) = ⊤ := by
  classical
  let A := MvPolynomial (Fin k) K
  have : Countable A := AddMonoidAlgebra.coeff_injective.countable
  let B := FractionRing A
  let φ : A →ₐ[K] B := IsScalarTower.toAlgHom K A B
  let t : Fin k → B := φ ∘ MvPolynomial.X
  have heval : φ = MvPolynomial.aeval t := MvPolynomial.aeval_unique φ
  refine ⟨B, inferInstance, ?_, inferInstance, t, ?_, ?_⟩
  · apply Function.Surjective.countable (f := fun p : A × A =>
      algebraMap A B p.1 / algebraMap A B p.2)
    intro z
    obtain ⟨x, y, _, h⟩ := IsFractionRing.div_surjective A z
    exact ⟨(x, y), h⟩
  · rw [algebraicIndependent_iff_injective_aeval, ← heval]
    exact IsFractionRing.injective A B
  · apply top_unique
    intro z _
    rw [IntermediateField.mem_adjoin_range_iff, ← heval]
    obtain ⟨x, y, _, h⟩ := IsFractionRing.div_surjective A z
    exact ⟨x, y, h.symm⟩

/-- The affine chart of a diagonal quadric fixes the first coordinate at one
and solves the last coordinate by a single square-root extension. -/
theorem generic_point (k : ℕ) (K B L : Type) [Field K] [Field B] [Field L]
    [Algebra K B] [Algebra B L] (b : Fin (k+2) → K) (hb : ∀ i, b i ≠ 0)
    (t : Fin k → B) (z : L)
    (hz : z^2 = algebraMap B L
      (-(∑ i : Fin (k+1), algebraMap K B (b i.castSucc) * (Fin.cons (α := fun _ => B) 1 t i)^2) /
        algebraMap K B (b (Fin.last (k+1))))) :
    let f := (algebraMap B L).comp (algebraMap K B)
    let y := Fin.snoc (α := fun _ => L) (fun i : Fin (k+1) => algebraMap B L (Fin.cons (α := fun _ => B) 1 t i)) z
    y ≠ 0 ∧ (∑ i, f (b i) * (y i)^2) = 0 := by
  dsimp only
  constructor
  · intro h
    have h0 := congrFun h ((0 : Fin (k+1)).castSucc)
    simp at h0
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, RingHom.comp_apply, hz]
    have he : algebraMap K B (b (Fin.last (k+1))) ≠ 0 :=
      (map_ne_zero (algebraMap K B)).2 (hb _)
    have hsum (s c : B) (hc : c ≠ 0) : s + c * (-s / c) = 0 := by field_simp; ring
    have h := congrArg (algebraMap B L) (hsum
      (∑ i : Fin (k+1), algebraMap K B (b i.castSucc) * (Fin.cons (α := fun _ => B) 1 t i)^2) _ he)
    simpa only [map_zero, map_add, map_mul, map_sum, map_pow] using h

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1.H2 := by
  intro hseed hgeom n hn h9 hp1 hp3
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨K₀, hf₀, h2₀, hc₀, a₀, hnz, ha₀, hCl⟩ := hseed k hn h9 hp1 hp3
  obtain ⟨P, hstart, han, hstable⟩ := hgeom k hn h9 hp1 hp3
  have hbase : ∃ (K : Type) (hF : Field K) (_ : NeZero (2 : K)) (_ : Countable K)
      (a : Fin (k+1) → K), P K hF a :=
    ⟨K₀, hf₀, h2₀, hc₀, a₀, hstart K₀ a₀ hnz ha₀ hCl⟩
  apply Exists.elim (exists_field_of_preserved_diagonal_predicate (k+1) P hbase han ?_)
  · rintro F ⟨hF, h2, a, ha, hb⟩
    exact ⟨F, hF, h2, isGreatest_anisotropicDims_of_forms F a ha hb⟩
  · intro K hF h2 hC a hP b hb
    obtain ⟨B, hB, hcB, algB, t, ht, hgen⟩ := exists_countable_rational_extension K k
    let c : B := -(∑ i : Fin (k+1), algebraMap K B (b i.castSucc) *
      (Fin.cons (α := fun _ => B) 1 t i)^2) / algebraMap K B (b (Fin.last (k+1)))
    obtain ⟨L, hL, hcL, algL, z, hz, htop⟩ := exists_countable_adjoin_sqRoot B c
    obtain ⟨hy, heq⟩ := generic_point k K B L b hb t z hz
    exact ⟨L, hL, hcL, (algebraMap B L).comp (algebraMap K B),
      ⟨_, hy, heq⟩, hstable K a hP b hb B t ht hgen L z htop heq⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1

