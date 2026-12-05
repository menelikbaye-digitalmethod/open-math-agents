import OMAReductions.R_arxiv_2107_05744_R3

-- Credit: @pmaster (Peter)

open Finset
open OMA.S_arxiv_2107_05744
open scoped BigOperators

namespace OMA.R_arxiv_2107_05744_R3

variable {p : ℕ} [Fact p.Prime]

/-- The nonzero differences actually realized by ordered pairs. -/
noncomputable def realized (S : Finset (GroupPoints p)) : Finset (GroupPoints p) :=
  S.offDiag.image fun q => q.1 - q.2

/-- The finite version of the missing set in the approved statement. -/
noncomputable def missing (S : Finset (GroupPoints p)) : Finset (GroupPoints p) :=
  (realized S)ᶜ

private theorem diff_sum (S : Finset (GroupPoints p)) (hSid : IsSidon S)
    (F : GroupPoints p → ZMod p) (h0 : F 0 = 0) :
    ∑ t ∈ realized S, F t = ∑ a ∈ S, ∑ b ∈ S, F (a-b) := by
  classical
  let g := fun q : GroupPoints p × GroupPoints p => F (q.1-q.2)
  have hd : ∑ q ∈ S.diag, g q = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    simp [g, (Finset.mem_diag.mp hq).2, h0]
  calc
    ∑ t ∈ realized S, F t = ∑ q ∈ S.offDiag, g q := by
      unfold realized
      exact Finset.sum_image (diff_inj S hSid)
    _ = ∑ q ∈ S.diag ∪ S.offDiag, g q := by
      rw [Finset.sum_union S.disjoint_diag_offDiag, hd, zero_add]
    _ = ∑ a ∈ S, ∑ b ∈ S, F (a-b) := by
      rw [Finset.diag_union_offDiag, Finset.sum_product]

private theorem pair_moment (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (f g : GroupPoints p → ZMod p) :
    ∑ a ∈ S, ∑ b ∈ S, (f a-f b)*(g a-g b) =
      -(2 * (∑ a ∈ S, f a) * (∑ a ∈ S, g a)) := by
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, ZMod.natCast_self, zero_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem missing_mixed (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (hSid : IsSidon S) (f g : GroupPoints p → ZMod p)
    (hf : ∀ a b, f (a-b) = f a-f b) (hg : ∀ a b, g (a-b) = g a-g b)
    (hplane : (∑ x : GroupPoints p, f x*g x) = 0) :
    ∑ t ∈ missing S, f t*g t = 2*(∑ a ∈ S, f a)*(∑ a ∈ S, g a) := by
  classical
  have hf0 : f 0 = 0 := by simpa using hf 0 0
  have hval := diff_sum S hSid (fun x => f x*g x) (by simp [hf0])
  simp only [hf,hg] at hval
  rw [pair_moment S hcard f g] at hval
  have htotal := Finset.sum_compl_add_sum (realized S) (fun x => f x*g x)
  rw [hval,hplane] at htotal
  change (∑ t ∈ (realized S)ᶜ, f t*g t) = _
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using htotal)

theorem missing_xx (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (hSid : IsSidon S) (_hp : 5 ≤ p) :
    ∑ t ∈ missing S, t.1*t.1 = 2*(∑ x ∈ S, x.1)*(∑ x ∈ S, x.1) := by
  apply missing_mixed S hcard hSid Prod.fst Prod.fst (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul, ZMod.card]

theorem missing_xy (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (hSid : IsSidon S) (hp : 5 ≤ p) :
    ∑ t ∈ missing S, t.1*t.2 = 2*(∑ x ∈ S, x.1)*(∑ x ∈ S, x.2) := by
  apply missing_mixed S hcard hSid Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  have hz : (∑ x : ZMod p, x) = 0 := by
    simpa using FiniteField.sum_pow_lt_card_sub_one (ZMod p) 1 (by rw [ZMod.card]; omega)
  rw [Fintype.sum_prod_type]
  change (∑ a : ZMod p, ∑ b : ZMod p, a * b) = 0
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.mul_sum, hz, mul_zero]

theorem missing_yy (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (hSid : IsSidon S) (_hp : 5 ≤ p) :
    ∑ t ∈ missing S, t.2*t.2 = 2*(∑ x ∈ S, x.2)*(∑ x ∈ S, x.2) := by
  apply missing_mixed S hcard hSid Prod.snd Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type_right]
  simp [nsmul_eq_mul, ZMod.card]

/-- Exactly one unordered pair of distinct points of the set has the same projection. -/
def HasOneCollision (S : Finset (GroupPoints p)) (π : GroupPoints p → ZMod p) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ π a = π b ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

abbrev HasOneXCollision (S : Finset (GroupPoints p)) : Prop := HasOneCollision S Prod.fst

private def verticalPoint (p : ℕ) : ZMod p ↪ GroupPoints p :=
  ⟨fun y => (0, y), fun _ _ h => congrArg Prod.snd h⟩

def verticalLine (p : ℕ) [Fact p.Prime] : Finset (GroupPoints p) :=
  Finset.univ.map (verticalPoint p)

private theorem mem_verticalLine (t : GroupPoints p) : t ∈ verticalLine p ↔ t.1 = 0 := by
  constructor
  · intro ht
    obtain ⟨z, _, h⟩ := Finset.mem_map.mp ht
    exact (congrArg Prod.fst h).symm
  · intro ht
    exact Finset.mem_map.mpr ⟨t.2, Finset.mem_univ _, Prod.ext ht.symm rfl⟩

private theorem card_verticalLine : (verticalLine p).card = p := by
  simp [verticalLine, ZMod.card]

private theorem two_ne_zero_of_five (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem ne_neg_of_ne_zero {z : ZMod p} (hp : 5 ≤ p) (hz : z ≠ 0) : z ≠ -z := by
  intro h
  apply mul_ne_zero (two_ne_zero_of_five hp) hz
  rw [two_mul, ← neg_add_cancel z]
  exact congrArg (fun w : ZMod p => w + z) h

private theorem missing_closed_neg (S : Finset (GroupPoints p)) {t : GroupPoints p}
    (ht : t ∈ missing S) : -t ∈ missing S := by
  apply (mem_missing S (-t)).mpr
  rcases (mem_missing S t).mp ht with h | h
  · exact Or.inl (by simp [h])
  · right
    rintro ⟨x, hx, y, hy, hxy⟩
    exact h ⟨y, hy, x, hx, by simpa using congrArg Neg.neg hxy⟩

private theorem difference_not_missing (S : Finset (GroupPoints p)) {x y : GroupPoints p}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : x - y ∉ missing S := by
  intro h
  rcases (mem_missing S (x-y)).mp h with h | h
  · exact hxy (sub_eq_zero.mp h)
  · exact h ⟨x, hx, y, hy, rfl⟩

/-- One collision would exchange two antipodal pairs between the missing set and the axis. -/
theorem one_collision_shape (S : Finset (GroupPoints p)) (hp : 5 ≤ p)
    (hcard : S.card = p) (hSid : IsSidon S) (hcol : HasOneXCollision S) :
    ∃ d u : GroupPoints p, d.1 = 0 ∧ d.2 ≠ 0 ∧ u.1 ≠ 0 ∧
      verticalLine p \ missing S = {d, -d} ∧ missing S \ verticalLine p = {u, -u} := by
  classical
  obtain ⟨a, ha, b, hb, hab, hx, huniq⟩ := hcol
  let d := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  have hdx : d.1 = 0 := sub_eq_zero.mpr hx
  have hdy : d.2 ≠ 0 := fun hy => hd (Prod.ext hdx hy)
  have hdn : d ≠ -d := fun e => ne_neg_of_ne_zero hp hdy (congrArg Prod.snd e)
  have hcut : verticalLine p \ missing S = {d, -d} := by
    ext t
    constructor
    · intro ht
      obtain ⟨hline, hmiss⟩ := Finset.mem_sdiff.mp ht
      have ht0 : t ≠ 0 := fun hz => hmiss ((mem_missing S t).mpr (Or.inl hz))
      have hw : ∃ x ∈ S, ∃ y ∈ S, t = x - y := by
        by_contra hn
        exact hmiss ((mem_missing S t).mpr (Or.inr hn))
      obtain ⟨x, hxS, y, hyS, rfl⟩ := hw
      have hxy : x.1 = y.1 := sub_eq_zero.mp ((mem_verticalLine _).mp hline)
      rcases huniq x hxS y hyS (fun e => ht0 (sub_eq_zero.mpr e)) hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [d]
      · simp [d, neg_sub]
    · intro ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨(mem_verticalLine _).mpr hdx, difference_not_missing S ha hb hab⟩
      · apply Finset.mem_sdiff.mpr
        constructor
        · apply (mem_verticalLine _).mpr
          change -d.1 = 0
          simp [hdx]
        · simpa only [d, neg_sub] using difference_not_missing S hb ha hab.symm
  have houtcard : (missing S \ verticalLine p).card = 2 := by
    have he := (Finset.card_sdiff_eq_card_sdiff_iff (s := missing S) (t := verticalLine p)).mpr
      ((missing_card S hcard hSid).trans card_verticalLine.symm)
    rw [he, hcut, Finset.card_pair hdn]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (missing S \ verticalLine p).card by omega)
  have hux : u.1 ≠ 0 := fun h => (Finset.mem_sdiff.mp hu).2 ((mem_verticalLine _).mpr h)
  have hun : u ≠ -u := fun e => ne_neg_of_ne_zero hp hux (congrArg Prod.fst e)
  have hneg : -u ∈ missing S \ verticalLine p := by
    apply Finset.mem_sdiff.mpr
    refine ⟨missing_closed_neg S (Finset.mem_sdiff.mp hu).1, ?_⟩
    intro hv
    have hz : -u.1 = 0 := (mem_verticalLine _).mp hv
    exact hux (neg_eq_zero.mp hz)
  refine ⟨d, u, hdx, hdy, hux, hcut, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hneg
  · rw [houtcard, Finset.card_pair hun]

theorem no_one_x_collision (S : Finset (GroupPoints p)) (hp : 5 ≤ p)
    (hcard : S.card = p) (hSid : IsSidon S) : ¬ HasOneXCollision S := by
  classical
  intro hcol
  obtain ⟨d, u, hdx, hdy, hux, hcut, hout⟩ := one_collision_shape S hp hcard hSid hcol
  have hdn : d ≠ -d := fun e => ne_neg_of_ne_zero hp hdy (congrArg Prod.snd e)
  have hun : u ≠ -u := fun e => ne_neg_of_ne_zero hp hux (congrArg Prod.fst e)
  have switch (f : GroupPoints p → ZMod p) (heven : ∀ t, f (-t) = f t)
      (hline : (∑ t ∈ verticalLine p, f t) = 0) :
      (∑ t ∈ missing S, f t) = 2 * f u - 2 * f d := by
    have he : (∑ x ∈ missing S \ verticalLine p, f x) -
        (∑ x ∈ verticalLine p \ missing S, f x) =
        (∑ x ∈ missing S, f x) - ∑ x ∈ verticalLine p, f x :=
      Finset.sum_sdiff_sub_sum_sdiff
    rw [hout, hcut, hline, sub_zero] at he
    simpa [hun, hdn, heven, two_mul] using he.symm
  have hxx := switch (fun t => t.1 * t.1) (by intro t; change (-t.1) * (-t.1) = _; ring)
    (by
      rw [verticalLine, Finset.sum_map]
      change (∑ _ : ZMod p, (0 : ZMod p) * 0) = 0
      simp)
  have hxy := switch (fun t => t.1 * t.2) (by intro t; change (-t.1) * (-t.2) = _; ring)
    (by
      rw [verticalLine, Finset.sum_map]
      change (∑ x : ZMod p, (0 : ZMod p) * x) = 0
      simp)
  have hsq : (∑ t : ZMod p, t * t) = 0 := by
    simpa only [pow_two] using FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2
      (by rw [ZMod.card]; omega)
  have hyy := switch (fun t => t.2 * t.2) (by intro t; change (-t.2) * (-t.2) = _; ring)
    (by
      rw [verticalLine, Finset.sum_map]
      exact hsq)
  rw [missing_xx S hcard hSid hp] at hxx
  rw [missing_xy S hcard hSid hp] at hxy
  rw [missing_yy S hcard hSid hp] at hyy
  simp only [hdx, zero_mul, mul_zero, sub_zero] at hxx hxy
  have hdet : (2 * (u.1 * u.1)) * (2 * (u.2 * u.2) - 2 * (d.2 * d.2)) -
      (2 * (u.1 * u.2)) ^ 2 = 0 := by
    rw [← hxx, ← hyy, ← hxy]
    ring
  have he : (2 : ZMod p) * 2 * u.1 * u.1 * d.2 * d.2 = 0 := by
    linear_combination -hdet
  have ht := two_ne_zero_of_five hp
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht ht) hux) hux) hdy) hdy) he

private theorem isSidon_map_coords (S : Finset (GroupPoints p)) (hSid : IsSidon S)
    (e : GroupPoints p ≃+ GroupPoints p) : IsSidon (S.map e.toEquiv.toEmbedding) := by
  intro x hx y hy z hz w hw h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hw
  change e a + e b = e c + e d at h
  have he : a + b = c + d := e.injective (by simpa only [map_add] using h)
  rcases hSid a ha b hb c hc d hd he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A change of additive coordinates allows the first projection to represent any direction. -/
theorem no_one_collision_in_coordinates (S : Finset (GroupPoints p)) (hp : 5 ≤ p)
    (hcard : S.card = p) (hSid : IsSidon S) (e : GroupPoints p ≃+ GroupPoints p) :
    ¬ HasOneCollision S (fun x => (e x).1) := by
  rintro ⟨a, ha, b, hb, hab, hproj, huniq⟩
  apply no_one_x_collision (S.map e.toEquiv.toEmbedding) hp (by simpa using hcard)
    (isSidon_map_coords S hSid e)
  refine ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
    fun h => hab (e.injective h), hproj, ?_⟩
  intro x hx y hy hne hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  rcases huniq i hi j hj (fun h => hne (congrArg e h)) hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private noncomputable def coordsWithFirst (a b : ZMod p) (ha : a ≠ 0) :
    GroupPoints p ≃+ GroupPoints p where
  toFun t := (a * t.1 + b * t.2, t.2)
  invFun t := ((t.1 - b * t.2) / a, t.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change (a*x + b*y - b*y) / a = x
      apply (div_eq_iff ha).mpr
      ring
    · rfl
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change a*((x-b*y)/a) + b*y = x
      field_simp [ha] <;> ring
    · rfl
  map_add' := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    apply Prod.ext
    · change a*(x+z)+b*(y+w) = (a*x+b*y)+(a*z+b*w)
      ring
    · rfl

/-- Every nonzero scalar linear projection of a size-p Sidon set avoids one collision. -/
theorem no_one_collision (S : Finset (GroupPoints p)) (hp : 5 ≤ p)
    (hcard : S.card = p) (hSid : IsSidon S) (a b : ZMod p) (hn : a ≠ 0 ∨ b ≠ 0) :
    ¬ HasOneCollision S (fun z => a * z.1 + b * z.2) := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hn.resolve_left (by simp [ha])
    let e := (AddEquiv.prodComm : GroupPoints p ≃+ GroupPoints p).trans (coordsWithFirst b 0 hb)
    have h := no_one_collision_in_coordinates S hp hcard hSid e
    change ¬ HasOneCollision S (fun z => b * z.2 + 0 * z.1) at h
    simpa [ha] using h
  · exact no_one_collision_in_coordinates S hp hcard hSid (coordsWithFirst a b ha)

end OMA.R_arxiv_2107_05744_R3

open OMA.R_arxiv_2107_05744_R3

theorem OMA.solution : OMA.R_arxiv_2107_05744_R3.H2 := by
  intro q inst hq S hc hs a b hn
  exact no_one_collision S hq hc hs a b hn
