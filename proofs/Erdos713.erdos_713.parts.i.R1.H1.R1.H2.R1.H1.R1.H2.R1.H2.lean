import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Williamnowak

/-!
Füredi's graph without a complete bipartite graph `K_{2,t}`.

Let `H` be a subgroup of the units of a finite field `F`. The vertices are the orbits of `H`
acting by scaling on the nonzero vectors of `F × F`; two different orbits are joined when
`a * x + b * y ∈ H` for representatives `(a, b)` and `(x, y)`.

* Every orbit has `|H|` elements, so there are `(|F| ^ 2 - 1) / |H|` vertices.
* The `|F|` points of the line `a * x + b * y = 1` lie in different orbits, and each of them is
  the orbit of `(a, b)` or a neighbour of it; so every degree is at least `|F| - 1`.
* If two different orbits had more than `|H|` common neighbours, then, in the independent case,
  the linear map `v ↦ (a * x + b * y, a' * x + b' * y)` would inject more than `|H| ^ 2` vectors
  into `H × H`; in the dependent case a single common neighbour already forces equal orbits.
-/

namespace OMA.Furedi

open Finset

variable {F : Type*} [Field F]

/-- Nonzero vectors of the plane. -/
abbrev V (F : Type*) [Field F] := {v : F × F // v ≠ 0}

/-- Scaling a nonzero vector by a unit. -/
def sc (h : Fˣ) (v : V F) : V F :=
  ⟨((h : F) * v.1.1, (h : F) * v.1.2), by
    intro e
    apply v.2
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Units.ne_zero, false_or] at h1 h2
    exact Prod.ext h1 h2⟩

lemma sc_one (v : V F) : sc 1 v = v := by
  apply Subtype.ext
  simp [sc]

lemma sc_sc (h k : Fˣ) (v : V F) : sc h (sc k v) = sc (h * k) v := by
  apply Subtype.ext
  simp [sc, mul_assoc]

lemma sc_inj {h k : Fˣ} {v : V F} (e : sc h v = sc k v) : h = k := by
  have e1 := congrArg (fun x : V F => x.1.1) e
  have e2 := congrArg (fun x : V F => x.1.2) e
  simp only [sc] at e1 e2
  apply Units.ext
  by_cases h1 : v.1.1 = 0
  · have h2 : v.1.2 ≠ 0 := fun h2 => v.2 (Prod.ext h1 h2)
    exact mul_right_cancel₀ h2 e2
  · exact mul_right_cancel₀ h1 e1

/-- The bilinear form. -/
def B (u v : V F) : F := u.1.1 * v.1.1 + u.1.2 * v.1.2

lemma B_comm (u v : V F) : B u v = B v u := by
  simp only [B]
  ring

lemma B_sc_left (h : Fˣ) (u v : V F) : B (sc h u) v = h * B u v := by
  simp only [B, sc]
  ring

lemma B_sc_right (h : Fˣ) (u v : V F) : B u (sc h v) = h * B u v := by
  simp only [B, sc]
  ring

lemma lin_inj {u₀ u₁ x y : V F} (hD : u₀.1.1 * u₁.1.2 - u₀.1.2 * u₁.1.1 ≠ 0)
    (e0 : B u₀ x = B u₀ y) (e1 : B u₁ x = B u₁ y) : x = y := by
  simp only [B] at e0 e1
  refine Subtype.ext (Prod.ext (mul_left_cancel₀ hD ?_) (mul_left_cancel₀ hD ?_))
  · linear_combination u₁.1.2 * e0 - u₀.1.2 * e1
  · linear_combination u₀.1.1 * e1 - u₁.1.1 * e0

variable (H : Subgroup Fˣ)

/-- Two nonzero vectors are equivalent when they differ by a factor in `H`. -/
def rel : Setoid (V F) where
  r u v := ∃ h ∈ H, sc h u = v
  iseqv :=
    ⟨fun u => ⟨1, H.one_mem, sc_one u⟩,
      fun ⟨h, hh, e⟩ => ⟨h⁻¹, H.inv_mem hh, by rw [← e, sc_sc, inv_mul_cancel, sc_one]⟩,
      fun ⟨h, hh, e⟩ ⟨k, hk, e'⟩ => ⟨k * h, H.mul_mem hk hh, by rw [← e', ← e, sc_sc]⟩⟩

/-- The orbit of a nonzero vector. -/
def cls (u : V F) : Quotient (rel H) := Quotient.mk (rel H) u

lemma cls_eq {u v : V F} : cls H u = cls H v ↔ ∃ h ∈ H, sc h u = v :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

lemma cls_surj (w : Quotient (rel H)) : ∃ u, cls H u = w := Quotient.exists_rep w

/-- Füredi's graph on the orbits. -/
def X : SimpleGraph (Quotient (rel H)) :=
  SimpleGraph.fromRel fun w w' => ∃ u v, cls H u = w ∧ cls H v = w' ∧ ∃ h ∈ H, B u v = (h : F)

lemma adj_rep {u v : V F} (hadj : (X H).Adj (cls H u) (cls H v)) : ∃ h ∈ H, B u v = (h : F) := by
  have key : ∀ u' v' : V F, cls H u' = cls H u → cls H v' = cls H v →
      (∃ h ∈ H, B u' v' = (h : F)) → ∃ h ∈ H, B u v = (h : F) := by
    rintro u' v' hu hv ⟨h, hh, e⟩
    obtain ⟨k, hk, rfl⟩ := (cls_eq H).1 hu
    obtain ⟨k', hk', rfl⟩ := (cls_eq H).1 hv
    refine ⟨k * (k' * h), H.mul_mem hk (H.mul_mem hk' hh), ?_⟩
    rw [B_sc_left, B_sc_right, e]
    push_cast
    ring
  rw [X, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨u', v', hu, hv, he⟩ | ⟨v', u', hv, hu, h, hh, e⟩
  · exact key u' v' hu hv he
  · exact key u' v' hu hv ⟨h, hh, by rw [B_comm, e]⟩

lemma adj_of {u v : V F} (hne : cls H u ≠ cls H v) {h : Fˣ} (hh : h ∈ H) (e : B u v = (h : F)) :
    (X H).Adj (cls H u) (cls H v) := by
  rw [X, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨u, v, rfl, rfl, h, hh, e⟩⟩

/-- Every orbit has as many elements as `H`. -/
lemma card_orbits [Finite F] : Nat.card H * Nat.card (Quotient (rel H)) = Nat.card (V F) := by
  classical
  have : Fintype (Quotient (rel H)) := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (cls H)).symm, Nat.card_sigma]
  have hf : ∀ w : Quotient (rel H), Nat.card {u : V F // cls H u = w} = Nat.card H := by
    intro w
    obtain ⟨v, rfl⟩ := cls_surj H w
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun h : H => (⟨sc h v, (cls_eq H).2 ⟨h⁻¹, H.inv_mem h.2, by
        rw [sc_sc, inv_mul_cancel, sc_one]⟩⟩ : {u : V F // cls H u = cls H v})) ⟨?_, ?_⟩)
    · intro h k e
      exact Subtype.ext (sc_inj (congrArg Subtype.val e))
    · rintro ⟨u, hu⟩
      obtain ⟨h, hh, e⟩ := (cls_eq H).1 hu.symm
      exact ⟨⟨h, hh⟩, Subtype.ext e⟩
  simp only [hf, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- No two vertices have more than `|H|` common neighbours. -/
lemma no_copy [Finite F] (t : ℕ) (hm : Nat.card H < t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (X H) := by
  rintro ⟨f⟩
  have hinj := f.injective
  have hpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨u₀, hu₀⟩ := cls_surj H (f.toHom (Sum.inl 0))
  obtain ⟨u₁, hu₁⟩ := cls_surj H (f.toHom (Sum.inl 1))
  have hne : cls H u₀ ≠ cls H u₁ := by
    rw [hu₀, hu₁]
    intro e
    have := hinj e
    simp at this
  choose v hv using fun j : Fin t => cls_surj H (f.toHom (Sum.inr j))
  have a₀ : ∀ j, ∃ h ∈ H, B u₀ (v j) = (h : F) := fun j => adj_rep H (by
    rw [hu₀, hv]
    exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
  have a₁ : ∀ j, ∃ h ∈ H, B u₁ (v j) = (h : F) := fun j => adj_rep H (by
    rw [hu₁, hv]
    exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
  choose h₀ hh₀ e₀ using a₀
  choose h₁ hh₁ e₁ using a₁
  by_cases hD : u₀.1.1 * u₁.1.2 - u₀.1.2 * u₁.1.1 = 0
  · -- dependent representatives: one common neighbour forces equal orbits
    let j : Fin t := ⟨0, by omega⟩
    apply hne
    refine (cls_eq H).2 ⟨h₁ j * (h₀ j)⁻¹, H.mul_mem (hh₁ j) (H.inv_mem (hh₀ j)), ?_⟩
    have f0 := e₀ j
    have f1 := e₁ j
    simp only [B] at f0 f1
    have g1 : (h₁ j : F) * u₀.1.1 = h₀ j * u₁.1.1 := by
      linear_combination u₁.1.1 * f0 - u₀.1.1 * f1 + (v j).1.2 * hD
    have g2 : (h₁ j : F) * u₀.1.2 = h₀ j * u₁.1.2 := by
      linear_combination u₁.1.2 * f0 - u₀.1.2 * f1 - (v j).1.1 * hD
    have hne0 : (h₀ j : F) ≠ 0 := Units.ne_zero _
    apply Subtype.ext
    simp only [sc, Units.val_mul, Units.val_inv_eq_inv_val]
    refine Prod.ext ?_ ?_
    · change (h₁ j : F) * (h₀ j : F)⁻¹ * u₀.1.1 = u₁.1.1
      rw [mul_right_comm, g1, mul_right_comm, mul_inv_cancel₀ hne0, one_mul]
    · change (h₁ j : F) * (h₀ j : F)⁻¹ * u₀.1.2 = u₁.1.2
      rw [mul_right_comm, g2, mul_right_comm, mul_inv_cancel₀ hne0, one_mul]
  · -- independent representatives: count
    let φ : Fin t × H → H × H := fun p =>
      (p.2 * ⟨h₀ p.1, hh₀ p.1⟩, p.2 * ⟨h₁ p.1, hh₁ p.1⟩)
    have hφ : Function.Injective φ := by
      rintro ⟨j, k⟩ ⟨j', k'⟩ e
      have q0 : (k : Fˣ) * h₀ j = k' * h₀ j' := congrArg (fun p : H × H => (p.1 : Fˣ)) e
      have q1 : (k : Fˣ) * h₁ j = k' * h₁ j' := congrArg (fun p : H × H => (p.2 : Fˣ)) e
      have r0 : B u₀ (sc k (v j)) = B u₀ (sc k' (v j')) := by
        rw [B_sc_right, B_sc_right, e₀, e₀, ← Units.val_mul, ← Units.val_mul, q0]
      have r1 : B u₁ (sc k (v j)) = B u₁ (sc k' (v j')) := by
        rw [B_sc_right, B_sc_right, e₁, e₁, ← Units.val_mul, ← Units.val_mul, q1]
      have hs := lin_inj hD r0 r1
      have hc : cls H (v j) = cls H (v j') :=
        (cls_eq H).2 ⟨(k' : Fˣ)⁻¹ * k, H.mul_mem (H.inv_mem k'.2) k.2, by
          rw [← sc_sc, hs, sc_sc, inv_mul_cancel, sc_one]⟩
      rw [hv, hv] at hc
      have hj : j = j' := Sum.inr.inj (hinj hc)
      subst hj
      have hk : k = k' := Subtype.ext (sc_inj hs)
      rw [hk]
    have hcard := Nat.card_le_card_of_injective φ hφ
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at hcard
    exact absurd (Nat.le_of_mul_le_mul_right hcard hpos) (not_le.2 hm)

/-- Every degree is at least `|F| - 1`. -/
lemma deg [Fintype F] (w : Quotient (rel H)) [Fintype ((X H).neighborSet w)] :
    Fintype.card F ≤ (X H).degree w + 1 := by
  classical
  obtain ⟨u, rfl⟩ := cls_surj H w
  have hz : ∀ x : F × F, u.1.1 * x.1 + u.1.2 * x.2 = 1 → x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  -- the line `B u = 1`
  obtain ⟨p, hp, hB⟩ : ∃ p : F → V F, Function.Injective p ∧ ∀ s, B u (p s) = 1 := by
    by_cases ha : u.1.1 = 0
    · have hb : u.1.2 ≠ 0 := fun hb => u.2 (Prod.ext ha hb)
      have hl : ∀ s : F, u.1.1 * s + u.1.2 * ((1 - u.1.1 * s) / u.1.2) = 1 := by
        intro s
        field_simp
        ring
      exact ⟨fun s => ⟨(s, (1 - u.1.1 * s) / u.1.2), hz _ (hl s)⟩,
        fun s s' e => congrArg (fun x : V F => x.1.1) e, hl⟩
    · have hl : ∀ s : F, u.1.1 * ((1 - u.1.2 * s) / u.1.1) + u.1.2 * s = 1 := by
        intro s
        field_simp
        ring
      exact ⟨fun s => ⟨((1 - u.1.2 * s) / u.1.1, s), hz _ (hl s)⟩,
        fun s s' e => congrArg (fun x : V F => x.1.2) e, hl⟩
  have hφ : Function.Injective fun s => cls H (p s) := by
    intro s s' e
    obtain ⟨h, hh, e'⟩ := (cls_eq H).1 e
    have h1 : (h : F) = 1 := by
      have := hB s'
      rw [← e', B_sc_right, hB s, mul_one] at this
      exact this
    have h2 : h = 1 := Units.ext h1
    rw [h2, sc_one] at e'
    exact hp e'
  have hsub : (univ.image fun s => cls H (p s)) ⊆
      insert (cls H u) ((X H).neighborFinset (cls H u)) := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := mem_image.1 hw
    by_cases hc : cls H u = cls H (p s)
    · rw [← hc]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rw [SimpleGraph.mem_neighborFinset]
      exact adj_of H hc H.one_mem (by rw [hB s, Units.val_one])
  have h3 := card_le_card hsub
  rw [card_image_of_injective _ hφ, card_univ] at h3
  refine h3.trans ((card_insert_le _ _).trans ?_)
  rw [SimpleGraph.card_neighborFinset_eq_degree]

end OMA.Furedi

open OMA.Furedi in
theorem OMA.solution :
    OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro t q ht hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs⟩ := hdvd
  have hq2 := hq.two_le
  have hs0 : s ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = (t - 1) * s := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units, hs]
  let H : Subgroup (ZMod q)ˣ := Subgroup.zpowers (g ^ s)
  have hH : Nat.card H = t - 1 := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hs0 (hord ▸ Dvd.intro_left _ rfl), hord,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0)]
  have hV : Nat.card (V (ZMod q)) = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card,
      Fintype.card_unique, sq]
  refine ⟨Quotient (rel H), inferInstance, X H, ?_, no_copy H t (by omega), ?_⟩
  · rw [← hH, ← hV, ← card_orbits H]
    simp only [Nat.card_eq_fintype_card]
  · rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc Fintype.card (Quotient (rel H)) * (q - 1)
        = ∑ _w : Quotient (rel H), (q - 1) := by simp
      _ ≤ ∑ w, (X H).degree w := by
          refine Finset.sum_le_sum fun w _ => ?_
          have := deg H w
          rw [ZMod.card] at this
          omega
