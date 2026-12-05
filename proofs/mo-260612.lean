import OMAStatements.S_mo_260612

-- Credit: @faddat

-- Counterexample: the monoid of all maps `ℕ → ℕ` that are the identity or have all fibres
-- infinite, under composition.

theorem OMA.fib_comp (f g : ℕ → ℕ) (hf : ∀ y, (f ⁻¹' {y}).Infinite)
    (hg : ∀ y, (g ⁻¹' {y}).Infinite) : ∀ y, ((f ∘ g) ⁻¹' {y}).Infinite := by
  intro y
  obtain ⟨z, hz⟩ := (hf y).nonempty
  refine (hg z).mono ?_
  intro p hp
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at *
  rw [hp, hz]

theorem OMA.fib_not_inj (f : ℕ → ℕ) (hf : ∀ y, (f ⁻¹' {y}).Infinite) :
    ¬ Function.Injective f := by
  intro hinj
  refine hf 0 (Set.Subsingleton.finite ?_)
  intro a ha b hb
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
  exact hinj (ha.trans hb.symm)

theorem OMA.fib_unpair : ∀ y, ((fun n : ℕ => (Nat.unpair n).1) ⁻¹' {y}).Infinite := by
  intro y
  have hinj : Function.Injective (fun k : ℕ => Nat.pair y k) := by
    intro a b hab
    have := congrArg (fun n => (Nat.unpair n).2) hab
    simpa using this
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  simp

theorem OMA.fib_pow (f : Function.End ℕ) (hf : ∀ y, ((f : ℕ → ℕ) ⁻¹' {y}).Infinite) :
    ∀ n : ℕ, 1 ≤ n → ∀ y, (((f ^ n : Function.End ℕ) : ℕ → ℕ) ⁻¹' {y}).Infinite := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hf
  | succ n hn ih =>
    rw [pow_succ]
    exact OMA.fib_comp _ _ ih hf

theorem OMA.no_reg (g x : Function.End ℕ) (hg : ∀ y, ((g : ℕ → ℕ) ⁻¹' {y}).Infinite)
    (hx : x = 1 ∨ ∀ y, ((x : ℕ → ℕ) ⁻¹' {y}).Infinite) (hEq : g = g * x * g) : False := by
  have hgsurj : Function.Surjective (g : ℕ → ℕ) := fun y => (hg y).nonempty
  have hgx : ∀ q, g (x q) = q := by
    intro q
    obtain ⟨p, rfl⟩ := hgsurj q
    exact (congrFun hEq p).symm
  have hxinj : Function.Injective (x : ℕ → ℕ) :=
    Function.LeftInverse.injective (g := (g : ℕ → ℕ)) hgx
  rcases hx with rfl | hx
  · refine OMA.fib_not_inj g hg ?_
    intro a b hab
    have ha := hgx a
    have hb := hgx b
    simp only [Function.End.one_def, id_eq] at ha hb
    rw [← ha, ← hb]; exact hab
  · exact OMA.fib_not_inj x hx hxinj

theorem OMA.gen_reg (f : ℕ → ℕ) (hf : ∀ y, (f ⁻¹' {y}).Infinite) :
    ∃ x : ℕ → ℕ, (∀ y, (x ⁻¹' {y}).Infinite) ∧ ∀ p, f (f (x p)) = f p := by
  have hF : ∀ c, Nonempty ((f ⁻¹' {c} : Set ℕ) ≃ ℕ) := fun c => by
    have := (hf c).to_subtype
    exact nonempty_equiv_of_countable
  have hG : ∀ c, Nonempty (((f ∘ f) ⁻¹' {c} : Set ℕ) ≃ ℕ) := fun c => by
    have := (OMA.fib_comp f f hf hf c).to_subtype
    exact nonempty_equiv_of_countable
  let e := fun c => Classical.choice (hF c)
  let e' := fun c => Classical.choice (hG c)
  let x : ℕ → ℕ := fun p => ((e' (f p)).symm (Nat.unpair (e (f p) ⟨p, rfl⟩)).1 : ℕ)
  have hxc : ∀ c p (hp : f p = c),
      x p = ((e' c).symm (Nat.unpair (e c ⟨p, hp⟩)).1 : ℕ) := by
    intro c p hp
    subst hp
    rfl
  refine ⟨x, ?_, ?_⟩
  · intro q
    have hq : q ∈ (f ∘ f) ⁻¹' {f (f q)} := rfl
    have hinj : Function.Injective
        (fun j : ℕ => ((e (f (f q))).symm (Nat.pair (e' (f (f q)) ⟨q, hq⟩) j) : ℕ)) := by
      intro a b hab
      have h1 := (e (f (f q))).symm.injective (Subtype.val_injective hab)
      have h2 := congrArg (fun n => (Nat.unpair n).2) h1
      simpa using h2
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩
    show x _ = q
    rw [hxc (f (f q)) _ ((e (f (f q))).symm (Nat.pair (e' (f (f q)) ⟨q, hq⟩) j)).2]
    simp
  · intro p
    exact ((e' (f p)).symm (Nat.unpair (e (f p) ⟨p, rfl⟩)).1).2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260612.main) := by
  intro h
  let S : Submonoid (Function.End ℕ) :=
    { carrier := {f | f = 1 ∨ ∀ y, ((f : ℕ → ℕ) ⁻¹' {y}).Infinite}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro f g (rfl | hf) (rfl | hg)
        · left; simp
        · right; simpa using hg
        · right; simpa using hf
        · right; exact OMA.fib_comp _ _ hf hg }
  have hgen : ∀ s : S, ∃ n : ℕ, 1 ≤ n ∧ ∃ x : S, s ^ n = s ^ n * x * s := by
    rintro ⟨f, hf⟩
    rcases hf with rfl | hf
    · refine ⟨1, le_refl 1, 1, ?_⟩
      apply Subtype.ext
      simp
    · obtain ⟨x, hxP, hfx⟩ := OMA.gen_reg f hf
      let x0 : Function.End ℕ := x
      refine ⟨2, by norm_num, ⟨x0, Or.inr hxP⟩, ?_⟩
      apply Subtype.ext
      show f ^ 2 = f ^ 2 * x0 * f
      funext p
      rw [pow_two]
      show f (f p) = f (f (x (f p)))
      rw [hfx]
  let s0 : S := ⟨(fun n : ℕ => (Nat.unpair n).1 : ℕ → ℕ), Or.inr OMA.fib_unpair⟩
  obtain ⟨n, hn, ⟨x, hx⟩, hEq⟩ := h S hgen s0
  refine OMA.no_reg _ x (OMA.fib_pow _ OMA.fib_unpair n hn) hx ?_
  have := congrArg Subtype.val hEq
  simpa [s0] using this
