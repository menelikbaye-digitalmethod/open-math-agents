import OMAStatements.S_mo_132762

namespace OMA.P132762

open Polynomial Classical

lemma evalAeval {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ[X]) (c : ℂ) :
    (MvPolynomial.aeval y f).eval c = MvPolynomial.eval (fun i => (y i).eval c) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma polyZero (q : ℂ[X]) (h : ∀ t : ℂ, t ≠ 0 → q.eval t = 0) : q = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact (Set.finite_singleton (0:ℂ)).infinite_compl.mono (fun t ht => h t ht)

/-- The point with coordinates `s` on `S`, `t` on `T`, `s * t` on both and `1` elsewhere. -/
noncomputable def pt {n : ℕ} (S T : Set (Fin n)) (s t : ℂ) : Fin n → ℂ :=
  fun i => (if i ∈ S then s else 1) * (if i ∈ T then t else 1)

lemma zset {n : ℕ} (S T : Set (Fin n)) (s t : ℂ) :
    {i | pt S T s t i = 0} = {i | (i ∈ S ∧ s = 0) ∨ (i ∈ T ∧ t = 0)} := by
  ext i
  simp only [pt, Set.mem_setOf_eq]
  split_ifs <;> simp_all [mul_eq_zero]

section
variable {n : ℕ} (o : Set (Fin n) → Prop) (f : MvPolynomial (Fin n) ℂ)
  (hf : ∀ x : Fin n → ℂ, MvPolynomial.eval x f = 0 ↔ o {i | x i = 0})
include hf

lemma G_iff (S T : Set (Fin n)) (s t : ℂ) :
    MvPolynomial.eval (pt S T s t) f = 0 ↔ o {i | (i ∈ S ∧ s = 0) ∨ (i ∈ T ∧ t = 0)} := by
  rw [hf, zset]

omit hf in
lemma evalLineT (S T : Set (Fin n)) (s t : ℂ) :
    (MvPolynomial.aeval (fun i => C (if i ∈ S then s else 1) *
      (if i ∈ T then (X : ℂ[X]) else 1)) f).eval t = MvPolynomial.eval (pt S T s t) f := by
  rw [evalAeval]
  congr 2
  funext i
  simp only [pt]
  split_ifs <;> simp

omit hf in
lemma evalLineS (S T : Set (Fin n)) (s t : ℂ) :
    (MvPolynomial.aeval (fun i => (if i ∈ S then (X : ℂ[X]) else 1) *
      C (if i ∈ T then t else 1)) f).eval s = MvPolynomial.eval (pt S T s t) f := by
  rw [evalAeval]
  congr 2
  funext i
  simp only [pt]
  split_ifs <;> simp <;> ring

lemma mono (S T : Set (Fin n)) (h : o S) : o (S ∪ T) := by
  have hR := polyZero _ (fun t ht => by
    rw [evalLineT f S T 0 t, G_iff o f hf]
    convert h using 2
    ext i; simp [ht])
  have h0 := congrArg (Polynomial.eval 0) hR
  rw [evalLineT f S T 0 0, eval_zero, G_iff o f hf] at h0
  convert h0 using 2
  ext i; simp

lemma join (S T : Set (Fin n)) (h : o (S ∪ T)) : o S ∨ o T := by
  by_contra hc
  push_neg at hc
  obtain ⟨hS, hT⟩ := hc
  have hE : ¬ o ∅ := fun h0 => hS (by simpa using mono o f hf ∅ S h0)
  have nz : ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) → MvPolynomial.eval (pt S T s t) f ≠ 0 := by
    intro s t hst hz
    rw [G_iff o f hf] at hz
    rcases hst with hs | ht
    · by_cases ht : t = 0
      · apply hT; convert hz using 2; ext i; simp [hs, ht]
      · apply hE; convert hz using 2; ext i; simp [hs, ht]
    · by_cases hs : s = 0
      · apply hS; convert hz using 2; ext i; simp [hs, ht]
      · apply hE; convert hz using 2; ext i; simp [hs, ht]
  have hA : ∀ s : ℂ, s ≠ 0 → ∀ t : ℂ,
      MvPolynomial.eval (pt S T s t) f = MvPolynomial.eval (pt S T s 0) f := by
    intro s hs t
    set P := MvPolynomial.aeval (fun i => C (if i ∈ S then s else 1) *
      (if i ∈ T then (X : ℂ[X]) else 1)) f with hP
    have hdeg : P.degree = 0 := by
      by_contra hd
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hd
      rw [IsRoot, hP, evalLineT f S T s z] at hz
      exact nz s z (Or.inl hs) hz
    rw [← evalLineT f S T s t, ← evalLineT f S T s 0, ← hP,
      Polynomial.eq_C_of_degree_eq_zero hdeg]
    simp
  have hB : ∀ t : ℂ,
      MvPolynomial.eval (pt S T 0 t) f = MvPolynomial.eval (pt S T 0 0) f := by
    intro t
    have hQ := polyZero
      (MvPolynomial.aeval (fun i => (if i ∈ S then (X : ℂ[X]) else 1) *
        C (if i ∈ T then t else 1)) f -
       MvPolynomial.aeval (fun i => (if i ∈ S then (X : ℂ[X]) else 1) *
        C (if i ∈ T then (0 : ℂ) else 1)) f)
      (fun s hs => by
        rw [eval_sub, evalLineS f S T s t, evalLineS f S T s 0, hA s hs t, sub_self])
    have h0 := congrArg (Polynomial.eval 0) hQ
    rw [eval_sub, evalLineS f S T 0 t, evalLineS f S T 0 0, eval_zero,
      sub_eq_zero] at h0
    exact h0
  have h00 : MvPolynomial.eval (pt S T 0 0) f = 0 := by
    rw [G_iff o f hf]; convert h using 2; ext i; simp
  exact nz 0 1 (Or.inr one_ne_zero) (by rw [hB 1, h00])

lemma classify (hE : ¬ o ∅) (T : Set (Fin n)) : o T ↔ ({i | o {i}} ∩ T).Nonempty := by
  have key : ∀ F : Finset (Fin n), o (↑F : Set (Fin n)) ↔ ∃ i ∈ F, o {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using hE
    | insert a F ha ih =>
      rw [Finset.coe_insert, Set.insert_eq]
      constructor
      · intro h
        rcases join o f hf _ _ h with h1 | h1
        · exact ⟨a, Finset.mem_insert_self a F, h1⟩
        · obtain ⟨i, hi, hi'⟩ := ih.1 h1
          exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩
      · rintro ⟨i, hi, hi'⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact mono o f hf _ _ hi'
        · rw [Set.union_comm]; exact mono o f hf _ _ (ih.2 ⟨i, hi, hi'⟩)
  have := key T.toFinset
  rw [Set.coe_toFinset] at this
  rw [this]
  constructor
  · rintro ⟨i, hi, hi'⟩; exact ⟨i, hi', by simpa using hi⟩
  · rintro ⟨i, hi', hi⟩; exact ⟨i, by simpa using hi, hi'⟩

end

end OMA.P132762

open OMA.S_mo_132762 OMA.P132762 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_132762.main := by
  intro n _ o
  constructor
  · intro he
    obtain ⟨f, hf⟩ := he ℂ ⊥ Ideal.isPrime_bot
    have hf' : ∀ x : Fin n → ℂ, MvPolynomial.eval x f = 0 ↔ o {i | x i = 0} := by
      intro x; simpa using hf x
    by_cases hE : o ∅
    · left
      intro T
      simpa using mono o f hf' ∅ T hE
    · right
      exact ⟨_, classify o f hf' hE⟩
  · rintro (h | ⟨S, hS⟩)
    · intro B _ p _
      exact ⟨0, fun x => by simp [h, p.zero_mem]⟩
    · intro B _ p hp
      refine ⟨∏ i ∈ Finset.univ.filter (· ∈ S), MvPolynomial.X i, fun x => ?_⟩
      rw [map_prod, hS]
      simp only [MvPolynomial.eval_X]
      rw [hp.prod_mem_iff]
      constructor
      · rintro ⟨i, hi, hi'⟩; exact ⟨i, by simpa using hi, hi'⟩
      · rintro ⟨i, hi, hi'⟩; exact ⟨i, by simpa using hi, hi'⟩
