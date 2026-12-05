import OMAStatements.S_mo_218464

-- Problem: Embedding $\beta\mathbb{N}$ into a product of Cantor sets (mo-218464)
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Proof: the Ellis enveloping semigroup of the shift on 𝒞 ≅ ℕ → Bool.
-- f p = (x ↦ p-lim_n σⁿ x) is a homomorphic topological embedding of βℕ into 𝒞^𝒞.

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_218464.main := by
  classical
  letI : Add (Ultrafilter ℕ+) := Ultrafilter.add
  -- `Φ p x i` is the `p`-limit of `n ↦ x (i + n)`, i.e. the `p`-limit of the shift orbit
  -- `n ↦ σⁿ x` evaluated at coordinate `i`. Coordinates are `Bool`, so it is `decide (· ∈ p)`.
  let Φ : Ultrafilter ℕ+ → (ℕ → Bool) → (ℕ → Bool) :=
    fun p x i => decide ({n : ℕ+ | x (i + n) = true} ∈ p)
  have hdec : ∀ A : Set ℕ+, Continuous (fun u : Ultrafilter ℕ+ => decide (A ∈ u)) := by
    intro A
    rw [continuous_discrete_rng]
    intro t
    cases t
    · convert (ultrafilter_isClosed_basic A).isOpen_compl using 1
      ext u; simp
    · convert ultrafilter_isOpen_basic A using 1
      ext u; simp
  have hΦc : ∀ x, Continuous (fun p => Φ p x) := fun x =>
    continuous_pi fun i => hdec _
  have key : ∀ (p q : Ultrafilter ℕ+) (A : Set ℕ+),
      A ∈ p + q ↔ {n : ℕ+ | {m : ℕ+ | n + m ∈ A} ∈ q} ∈ p :=
    fun p q A => Ultrafilter.eventually_add p q (· ∈ A)
  have hΦadd : ∀ p q, Φ (p + q) = Φ p ∘ Φ q := by
    intro p q
    funext x i
    have hset : {n : ℕ+ | {m : ℕ+ | n + m ∈ {k : ℕ+ | x (i + k) = true}} ∈ q} =
        {n : ℕ+ | Φ q x (i + n) = true} := by
      ext n
      simp [Φ, add_assoc]
    show decide ({k : ℕ+ | x (i + k) = true} ∈ p + q) =
      decide ({n : ℕ+ | Φ q x (i + n) = true} ∈ p)
    rw [decide_eq_decide, key, hset]
  have hΦinj : Function.Injective Φ := by
    intro p q hpq
    apply Ultrafilter.ext
    intro A
    let x : ℕ → Bool := fun j => decide (j ∈ ((↑) : ℕ+ → ℕ) '' A)
    have hA : {n : ℕ+ | x (0 + n) = true} = A := by
      ext n
      simp [x]
    have h : decide ({n : ℕ+ | x (0 + n) = true} ∈ p) =
        decide ({n : ℕ+ | x (0 + n) = true} ∈ q) := congrFun (congrFun hpq x) 0
    rw [hA] at h
    simpa using h
  -- Transport to the Cantor set.
  let E := cantorSetHomeomorphNatToBool
  refine ⟨fun p => E.symm ∘ Φ p ∘ E, ?_, ?_⟩
  · have hc : Continuous (fun p : Ultrafilter ℕ+ => E.symm ∘ Φ p ∘ E) :=
      continuous_pi fun c => E.symm.continuous.comp (hΦc (E c))
    have hinj : Function.Injective (fun p : Ultrafilter ℕ+ => E.symm ∘ Φ p ∘ E) := by
      intro p q hpq
      apply hΦinj
      funext x
      have := congrArg E (congrFun hpq (E.symm x))
      simpa using this
    exact (hc.isClosedEmbedding hinj).isEmbedding
  · intro p q
    show E.symm ∘ Φ (p + q) ∘ E = (E.symm ∘ Φ p ∘ E) ∘ (E.symm ∘ Φ q ∘ E)
    rw [hΦadd]
    funext c
    simp

