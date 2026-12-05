import OMAStatements.S_opg_bene_conjecture
import Mathlib


open OMA.S_opg_bene_conjecture

private abbrev V := Bool × Fin 5
private abbrev E := V × Fin 5

private def src (e : E) : V := e.1

private def p1 (b : Bool) (i : Fin 5) : Bool :=
  if i = 0 then !b else b

private theorem p2 (b : Bool) (i : Fin 5) : p1 (p1 b i) i = b := by
  by_cases h : i = 0 <;> simp [p1, h]

private def tgt (e : E) : V := (p1 e.1.1 e.1.2, e.2)

private def φ : Equiv.Perm E where
  toFun e := ((p1 e.1.1 e.2, e.2), e.1.2)
  invFun e := ((p1 e.1.1 e.1.2, e.2), e.1.2)
  left_inv := by
    rintro ⟨⟨b, i⟩, j⟩
    change ((p1 (p1 b j) j, i), j) = ((b, i), j)
    rw [p2]
  right_inv := by
    rintro ⟨⟨b, i⟩, j⟩
    change ((p1 (p1 b i) i, i), j) = ((b, i), j)
    rw [p2]

private theorem p3 (e : E) : tgt (φ e) = src e := by
  rcases e with ⟨⟨b, i⟩, j⟩
  change (p1 (p1 b j) j, i) = (b, i)
  rw [p2]

private theorem p4 (e : E) : src (φ.symm e) = tgt e := rfl

private def p5 (v : V) : Finset E :=
  Finset.univ.filter (fun e => v = src e)

private theorem p6 {e : E} {v : V} : e ∈ p5 v ↔ src e = v := by
  simp only [p5, Finset.mem_filter, Finset.mem_univ, true_and]
  exact eq_comm

private def u : Finpartition (Finset.univ : Finset E) :=
  letI : DecidableRel (Setoid.ker src).r :=
    fun a b => inferInstanceAs (Decidable (src a = src b))
  Finpartition.ofSetoid (Setoid.ker src)

private theorem p7 {P : Finset E} (hP : P ∈ u.parts) :
    ∃ v : V, P = p5 v := by
  change P ∈ Finset.univ.image (fun e : E => p5 (src e)) at hP
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
  exact ⟨src e, rfl⟩

private theorem p8 : IsUniform u := by
  refine ⟨5, ?_⟩
  intro P hP
  obtain ⟨v, rfl⟩ := p7 hP
  let emb : Fin 5 ↪ E := ⟨fun j => (v, j), fun _ _ h => congrArg Prod.snd h⟩
  have hb : p5 v = Finset.univ.map emb := by
    ext e
    constructor
    · intro he
      exact Finset.mem_map.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext (p6.mp he).symm rfl⟩
    · intro he
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
      exact p6.mpr rfl
  simp [hb]

private theorem p9 {e : E} {v : V} (he : e ∈ (p5 v).image φ) :
    tgt e = v := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  exact (p3 a).trans (p6.mp ha)

private theorem p10 : InfImageTrivial u φ := by
  intro P hP Q hQ
  obtain ⟨v, rfl⟩ := p7 hP
  obtain ⟨w, rfl⟩ := p7 hQ
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
  obtain ⟨hf₁, hf₂⟩ := Finset.mem_inter.mp hf
  exact Prod.ext ((p6.mp he₁).trans (p6.mp hf₁).symm)
    (congrArg (fun v : V => v.2) ((p9 he₂).trans (p9 hf₂).symm))

private theorem p11 {x y : E} (h : src x = src y) :
    Equiv.swap x y ∈ blockStabilizer u := by
  intro P hP e he
  obtain ⟨v, rfl⟩ := p7 hP
  apply p6.mpr
  have he' := p6.mp he
  rw [Equiv.swap_apply_def]
  split
  · rename_i h₁
    exact h.symm.trans (h₁ ▸ he')
  · split
    · rename_i h₂
      exact h.trans (h₂ ▸ he')
    · exact he'

private theorem p12 (x y : E) (h : src x = tgt y) :
    ∃ g ∈ coset u φ, g x = y := by
  refine ⟨φ * Equiv.swap x (φ.symm y), ⟨_, p11 (h.trans (p4 y).symm), rfl⟩, ?_⟩
  simp [Equiv.Perm.mul_apply]

private theorem p13 (v w : V) :
    ∃ e f : E, src e = v ∧ tgt e = src f ∧ tgt f = w := by
  rcases v with ⟨b, i⟩
  rcases w with ⟨c, j⟩
  let k : Fin 5 := if p1 b i = c then 1 else 0
  refine ⟨((b, i), k), ((p1 b i, k), j), rfl, rfl, Prod.ext ?_ rfl⟩
  change p1 (p1 b i) (if p1 b i = c then 1 else 0) = c
  generalize p1 b i = d
  cases d <;> cases c <;> decide

private theorem p14 : IsTransitive (setPow (coset u φ) 3) := by
  intro x y
  obtain ⟨e, f, he, hef, hf⟩ := p13 (tgt y) (src x)
  obtain ⟨a, ha, ha'⟩ := p12 x f hf.symm
  obtain ⟨b, hb, hb'⟩ := p12 f e hef.symm
  obtain ⟨c, hc, hc'⟩ := p12 e y he
  refine ⟨c * (b * a), ⟨c, hc, b * a, ⟨b, hb, a, ha, rfl⟩, rfl⟩, ?_⟩
  simp only [Equiv.Perm.mul_apply, ha', hb', hc']

private theorem p15 {g : Equiv.Perm E} (hg : g ∈ coset u φ) (e : E) :
    tgt (g e) = src e := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  have hm : e ∈ p5 (src e) := p6.mpr rfl
  have hp : p5 (src e) ∈ u.parts :=
    Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  exact (p3 (σ e)).trans (p6.mp (hσ _ hp e hm))

private theorem p16 {g : Equiv.Perm E} (hg : g ∈ coset u φ) {e : E}
    (h₀ : (src e).1 = false) (h₁ : (src (g e)).1 ≠ false) :
    src (g e) = (true, 0) := by
  have hb : (src (g e)).1 = true := by simpa using h₁
  have ht : (tgt (g e)).1 = false := (congrArg Prod.fst (p15 hg e)).trans h₀
  change p1 (src (g e)).1 (src (g e)).2 = false at ht
  apply Prod.ext hb
  by_contra hn
  simp [p1, hn, hb] at ht

private def p17 : Equiv.Perm E where
  toFun e := ((!e.1.1, e.1.2), e.2)
  invFun e := ((!e.1.1, e.1.2), e.2)
  left_inv := by rintro ⟨⟨b, i⟩, j⟩; cases b <;> rfl
  right_inv := by rintro ⟨⟨b, i⟩, j⟩; cases b <;> rfl

private def p18 (p : Fin 5 × Fin 5) : E := ((false, p.1), p.2)

-- The target of the fifth edge fixes the source reached after four steps.
private theorem p19 : φ * p17 ∉ setPow (coset u φ) 5 := by
  intro h
  obtain ⟨a₅, h₅, _, ⟨a₄, h₄, _, ⟨a₃, h₃, _, ⟨a₂, h₂, a₁, h₁, rfl⟩, rfl⟩,
    rfl⟩, hprod⟩ := h
  let route : Fin 4 → Equiv.Perm E :=
    ![a₁, a₂ * a₁, a₃ * (a₂ * a₁), a₄ * (a₃ * (a₂ * a₁))]
  have hend (p : Fin 5 × Fin 5) : (src (route 3 (p18 p))).1 = true := by
    have ht := p15 h₅ (route 3 (p18 p))
    change tgt ((a₅ * (a₄ * (a₃ * (a₂ * a₁)))) (p18 p)) = _ at ht
    rw [← hprod] at ht
    exact congrArg Prod.fst (ht.symm.trans (p3 (p17 (p18 p))))
  have hit (p : Fin 5 × Fin 5) : ∃ t : Fin 4, src (route t (p18 p)) = (true, 0) := by
    by_cases h0 : (src (route 0 (p18 p))).1 = false
    · by_cases h1 : (src (route 1 (p18 p))).1 = false
      · by_cases h2 : (src (route 2 (p18 p))).1 = false
        · exact ⟨3, p16 h₄ h2 (fun hfalse => Bool.noConfusion ((hend p).symm.trans hfalse))⟩
        · exact ⟨2, p16 h₃ h1 h2⟩
      · exact ⟨1, p16 h₂ h0 h1⟩
    · exact ⟨0, p16 h₁ rfl h0⟩
  choose time htime using hit
  let code (p : Fin 5 × Fin 5) : Fin 4 × Fin 5 :=
    (time p, (route (time p) (p18 p)).2)
  have hinj : Function.Injective code := by
    intro p q hpq
    have ht : time p = time q := congrArg Prod.fst hpq
    have he : route (time p) (p18 p) = route (time p) (p18 q) := by
      apply Prod.ext
      · change src (route (time p) (p18 p)) = src (route (time p) (p18 q))
        rw [htime p, ht, htime q]
      · have hs : (route (time p) (p18 p)).2 = (route (time q) (p18 q)).2 :=
          congrArg (fun c : Fin 4 × Fin 5 => c.2) hpq
        simpa only [ht] using hs
    have hs := (route (time p)).injective he
    exact Prod.ext (congrArg (fun e : E => e.1.2) hs) (congrArg (fun e : E => e.2) hs)
  have hc := Fintype.card_le_of_injective code hinj
  norm_num [Fintype.card_prod] at hc

theorem counterexample : ∃ (u' : Finpartition (Finset.univ : Finset E)) (p : Equiv.Perm E),
    IsUniform u' ∧ InfImageTrivial u' p ∧ IsTransitive (setPow (coset u' p) 3) ∧
      setPow (coset u' p) 5 ≠ Set.univ := by
  refine ⟨u, φ, p8, p10, p14, ?_⟩
  intro h
  exact p19 (h ▸ Set.mem_univ (φ * p17))


theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_bene_conjecture.main) := by
  intro h
  obtain ⟨u, p, hu, hp, ht, hn⟩ := counterexample
  exact hn (h _ u p 3 hu hp (by decide) ht)