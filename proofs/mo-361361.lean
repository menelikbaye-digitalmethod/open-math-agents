import OMAStatements.S_mo_361361


open OMA.S_mo_361361

namespace OMA.P_mo_361361

variable {p : DyckWord}

private theorem count_add (l : List DyckStep) :
    l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp <;> omega

private theorem height_succ (x : ℕ) :
    (x < p.toList.length →
      (height p (x + 1) = height p x + 1 ∨ height p (x + 1) = height p x - 1)) ∧
    (p.toList.length ≤ x → height p (x + 1) = height p x) := by
  unfold height
  constructor
  · intro hx
    rw [List.take_add_one, List.getElem?_eq_getElem hx]
    cases p.toList[x] <;> simp [List.count_append] <;> omega
  · intro hx
    rw [List.take_of_length_le (by omega), List.take_of_length_le hx]

private theorem height_nonneg (x : ℕ) : 0 ≤ height p x := by
  have := p.count_D_le_count_U x
  unfold height; omega

private theorem height_parity (x : ℕ) (hx : x ≤ p.toList.length) :
    height p x % 2 = (x : ℤ) % 2 := by
  have h1 := count_add (p.toList.take x)
  rw [List.length_take, min_eq_left hx] at h1
  unfold height; omega

private theorem length_eq : p.toList.length = 2 * p.semilength :=
  p.two_mul_semilength_eq_length.symm

private theorem height_end : height p (2 * p.semilength) = 0 := by
  rw [← length_eq]; unfold height
  rw [List.take_length]; have := p.count_U_eq_count_D; omega

private theorem lip (x d : ℕ) :
    height p (x + d) ≤ height p x + d ∧ height p x ≤ height p (x + d) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := height_succ (p := p) (x + d)
    rw [← add_assoc]
    by_cases hl : x + d < p.toList.length
    · rcases h.1 hl with h' | h' <;> rw [h'] <;> push_cast <;> omega
    · rw [h.2 (by omega)]; push_cast; omega

/-- Nonzero paths, in natural-number coordinates. -/
abbrev PathN (p : DyckWord) (a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ p.semilength ∧ (b : ℤ) - a ≤ height p (a + b)

private theorem pathN_mono {a b a' b' : ℕ} (h : PathN p a b) (h1 : a ≤ a') (h2 : a' ≤ b')
    (h3 : b' ≤ b) : PathN p a' b' := by
  obtain ⟨-, hb, hh⟩ := h
  refine ⟨h2, by omega, ?_⟩
  rcases le_total (a' + b') (a + b) with hc | hc
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
    have := (lip (p := p) (a' + b') d).1
    rw [← hd] at this; omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
    have := (lip (p := p) (a + b) d).2
    rw [← hd] at this; omega

private theorem pathN_refl {a : ℕ} (ha : a ≤ p.semilength) : PathN p a a :=
  ⟨le_rfl, ha, by have := height_nonneg (p := p) (a + a); omega⟩

private theorem pathN_arrow {a : ℕ} (ha : a < p.semilength) : PathN p a (a + 1) := by
  refine ⟨by omega, ha, ?_⟩
  have h0 := height_nonneg (p := p) (a + (a + 1))
  have h2 := height_parity (p := p) (a + (a + 1)) (by rw [length_eq]; omega)
  push_cast at *; omega

private theorem pathN_two {a : ℕ} (ha : a + 2 ≤ p.semilength)
    (hc : height p (2 * (a + 1)) ≠ 0) : PathN p a (a + 2) := by
  refine ⟨by omega, ha, ?_⟩
  have h0 := height_nonneg (p := p) (2 * (a + 1))
  have h2 := height_parity (p := p) (2 * (a + 1)) (by rw [length_eq]; omega)
  have : a + (a + 2) = 2 * (a + 1) := by ring
  rw [this]; push_cast at *; omega

private theorem pathN_cross {a b z : ℕ} (h : PathN p a b) (h1 : a < z) (h2 : z < b) :
    height p (2 * z) ≠ 0 := by
  have := pathN_mono h (a' := z - 1) (b' := z + 1) (by omega) (by omega) (by omega)
  have e : z - 1 + (z + 1) = 2 * z := by omega
  obtain ⟨-, -, hh⟩ := this
  rw [e] at hh; push_cast at hh
  have : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
  omega

private theorem touchPoints_eq :
    touchPoints p =
      ((Finset.range p.semilength).filter fun a => height p (2 * (a + 1)) = 0).card := by
  unfold touchPoints
  symm
  apply Finset.card_bij (fun a _ => 2 * a + 1)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    rw [length_eq]; refine ⟨by omega, ?_⟩
    have : 2 * a + 1 + 1 = 2 * (a + 1) := by ring
    rw [this]; exact ha.2
  · intro a _ b _ h; omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rw [length_eq] at hx
    have h2 := height_parity (p := p) (x + 1) (by rw [length_eq]; omega)
    rw [hx.2] at h2
    refine ⟨x / 2, ⟨by omega, ?_⟩, by omega⟩
    have : 2 * (x / 2 + 1) = x + 1 := by omega
    rw [this]; exact hx.2


section Alg

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]
  {E : Module.Basis (Paths p) k A}

private theorem isPath_iff (a b : Vertex p) : IsPath p a b ↔ PathN p a b := by
  unfold IsPath PathN
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have := b.isLt; omega, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

/-- Source and target of a path. -/
abbrev src (q : Paths p) : ℕ := q.1.1.val
abbrev tgt (q : Paths p) : ℕ := q.1.2.val

private theorem pathN_of (q : Paths p) : PathN p (src q) (tgt q) := (isPath_iff _ _).1 q.2

/-- The path from `a` to `b`. -/
def mkP (a b : ℕ) (h : PathN p a b) : Paths p :=
  ⟨(⟨a, by have := h.1; have := h.2.1; omega⟩, ⟨b, by have := h.2.1; omega⟩),
    (isPath_iff _ _).2 h⟩

@[simp] private theorem src_mkP (a b : ℕ) (h : PathN p a b) : src (mkP a b h) = a := rfl
@[simp] private theorem tgt_mkP (a b : ℕ) (h : PathN p a b) : tgt (mkP a b h) = b := rfl

private theorem paths_ext {q r : Paths p} (h1 : src q = src r) (h2 : tgt q = tgt r) : q = r :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private theorem paths_eq_iff {q r : Paths p} : q = r ↔ src q = src r ∧ tgt q = tgt r :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => paths_ext h.1 h.2⟩

private theorem mul_eq (hE : IsNakayamaBasis p k A E) (q r : Paths p) :
    E q * E r = if h : tgt q = src r ∧ PathN p (src q) (tgt r) then E (mkP _ _ h.2) else 0 := by
  rw [hE q r]
  by_cases h : tgt q = src r ∧ PathN p (src q) (tgt r)
  · have h' : q.1.2 = r.1.1 ∧ IsPath p q.1.1 r.1.2 := ⟨Fin.ext h.1, (isPath_iff _ _).2 h.2⟩
    rw [dif_pos h', dif_pos h]
    congr 1
  · have h' : ¬ (q.1.2 = r.1.1 ∧ IsPath p q.1.1 r.1.2) := fun h' =>
      h ⟨congrArg Fin.val h'.1, (isPath_iff _ _).1 h'.2⟩
    rw [dif_neg h', dif_neg h]

private theorem mul_mk (hE : IsNakayamaBasis p k A E) {q r : Paths p} (h1 : tgt q = src r)
    (h2 : PathN p (src q) (tgt r)) : E q * E r = E (mkP _ _ h2) := by
  rw [mul_eq hE, dif_pos ⟨h1, h2⟩]

private theorem mul_zero_of (hE : IsNakayamaBasis p k A E) {q r : Paths p}
    (h : ¬ (tgt q = src r ∧ PathN p (src q) (tgt r))) : E q * E r = 0 := by
  rw [mul_eq hE, dif_neg h]

/-- The trivial path at `u`. -/
def dg (u : ℕ) (hu : u ≤ p.semilength) : Paths p := mkP u u (pathN_refl hu)

private theorem src_le_s (q : Paths p) : src q ≤ p.semilength := by
  have := (pathN_of q).1; have := (pathN_of q).2.1; omega

private theorem tgt_le_s (q : Paths p) : tgt q ≤ p.semilength := (pathN_of q).2.1

private theorem dg_mul (hE : IsNakayamaBasis p k A E) (u : ℕ) (hu : u ≤ p.semilength)
    (r : Paths p) : E (dg u hu) * E r = if src r = u then E r else 0 := by
  split_ifs with h
  · rw [mul_mk hE (by simp [dg, h]) (by simpa [dg, h] using pathN_of r)]
    congr 1; exact paths_ext (by simp [dg, h]) rfl
  · exact mul_zero_of hE (fun h' => h (by simpa [dg] using h'.1.symm))

private theorem mul_dg (hE : IsNakayamaBasis p k A E) (v : ℕ) (hv : v ≤ p.semilength)
    (r : Paths p) : E r * E (dg v hv) = if tgt r = v then E r else 0 := by
  split_ifs with h
  · rw [mul_mk hE (by simp [dg, h]) (by simpa [dg, h] using pathN_of r)]
    congr 1; exact paths_ext rfl (by simp [dg, h])
  · exact mul_zero_of hE (fun h' => h (by simpa [dg] using h'.1))

private theorem proj (hE : IsNakayamaBasis p k A E) (x : A) (q : Paths p) :
    E (dg (src q) (src_le_s q)) * x * E (dg (tgt q) (tgt_le_s q)) = E.repr x q • E q := by
  classical
  have hl : (LinearMap.mulRight k (E (dg (tgt q) (tgt_le_s q)))) ∘ₗ
      (LinearMap.mulLeft k (E (dg (src q) (src_le_s q)))) = (E.coord q).smulRight (E q) := by
    refine E.ext fun r => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    rw [dg_mul hE]
    by_cases h1 : src r = src q
    · rw [if_pos h1, mul_dg hE]
      by_cases h2 : tgt r = tgt q
      · rw [if_pos h2, if_pos (paths_ext h1 h2), one_smul, paths_ext h1 h2]
      · rw [if_neg h2, if_neg (fun h => h2 (by rw [h])), zero_smul]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (by rw [h])), zero_smul]
  simpa [mul_assoc] using LinearMap.congr_fun hl x

private theorem proj_mem (hE : IsNakayamaBasis p k A E) {N : Submodule k A}
    (hN : IsSubBimodule N) {x : A} (hx : x ∈ N) (q : Paths p) : E.repr x q • E q ∈ N := by
  rw [← proj hE]; exact (hN _ _ (hN _ _ hx).1).2

private theorem basis_mem (hE : IsNakayamaBasis p k A E) {N : Submodule k A}
    (hN : IsSubBimodule N) {x : A} (hx : x ∈ N) {q : Paths p} (hq : E.repr x q ≠ 0) :
    E q ∈ N := by
  have := N.smul_mem (E.repr x q)⁻¹ (proj_mem hE hN hx q)
  rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this

/-- The strictly upper (positive length) paths. -/
def St (p : DyckWord) : Set (Paths p) := {q | src q < tgt q}

private theorem mem_span_iff {S : Set (Paths p)} {x : A} :
    x ∈ Submodule.span k (E '' S) ↔ ∀ q, E.repr x q ≠ 0 → q ∈ S := by
  rw [Module.Basis.mem_span_image]
  exact ⟨fun h q hq => h (Finsupp.mem_support_iff.2 hq), fun h q hq => h q (Finsupp.mem_support_iff.1 hq)⟩

private theorem span_mul_le (hE : IsNakayamaBasis p k A E) {S T U : Set (Paths p)}
    (H : ∀ q ∈ S, ∀ r ∈ T, ∀ h : tgt q = src r ∧ PathN p (src q) (tgt r), mkP _ _ h.2 ∈ U) :
    Submodule.span k (E '' S) * Submodule.span k (E '' T) ≤ Submodule.span k (E '' U) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
  show E q * E r ∈ _
  rw [mul_eq hE]
  split_ifs with h
  · exact Submodule.subset_span ⟨_, H q hq r hr h, rfl⟩
  · exact Submodule.zero_mem _

private theorem span_univ : Submodule.span k (E '' Set.univ) = ⊤ := by
  rw [Set.image_univ, E.span_eq]

private theorem mul_mem_span (hE : IsNakayamaBasis p k A E) {S T U : Set (Paths p)}
    (H : ∀ q ∈ S, ∀ r ∈ T, ∀ h : tgt q = src r ∧ PathN p (src q) (tgt r), mkP _ _ h.2 ∈ U)
    {x y : A} (hx : x ∈ Submodule.span k (E '' S)) (hy : y ∈ Submodule.span k (E '' T)) :
    x * y ∈ Submodule.span k (E '' U) :=
  span_mul_le hE H (Submodule.mul_mem_mul hx hy)

private theorem phi_mul (hE : IsNakayamaBasis p k A E) {d : Paths p} (hd : src d = tgt d)
    (x y : A) : E.repr (x * y) d = E.repr x d * E.repr y d := by
  classical
  have key : (LinearMap.mul k A).compr₂ (E.coord d) =
      (LinearMap.mul k k).compl₁₂ (E.coord d) (E.coord d) := by
    refine LinearMap.ext_basis E E fun r q => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', Module.Basis.coord_apply,
      LinearMap.compl₁₂_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hr := pathN_of r; have hq := pathN_of q
    by_cases hrq : r = d ∧ q = d
    · obtain ⟨rfl, rfl⟩ := hrq
      rw [mul_mk hE hd.symm hr, show mkP (src q) (tgt q) hr = q from paths_ext rfl rfl,
        Module.Basis.repr_self, Finsupp.single_eq_same, if_pos rfl, mul_one]
    · have hR : (if r = d then (1 : k) else 0) * (if q = d then 1 else 0) = 0 := by
        by_cases h1 : r = d
        · rw [if_pos h1, if_neg (fun h2 => hrq ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
      rw [hR, mul_eq hE]
      split_ifs with h
      · rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
        intro hm
        rw [paths_eq_iff] at hm
        simp only [src_mkP, tgt_mkP] at hm
        apply hrq
        obtain ⟨hr1, -⟩ := hr; obtain ⟨hq1, -⟩ := hq
        exact ⟨paths_ext hm.1 (by omega), paths_ext (by omega) hm.2⟩
      · simp
  simpa using LinearMap.congr_fun₂ key x y

private theorem phi_one (hE : IsNakayamaBasis p k A E) {d : Paths p} (hd : src d = tgt d) :
    E.repr 1 d = 1 := by
  have := phi_mul hE hd (E d) 1
  rw [mul_one, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul] at this
  exact this.symm


private theorem filt_mul (hE : IsNakayamaBasis p k A E) (d : ℕ) :
    Submodule.span k (E '' {q | d ≤ tgt q - src q}) *
        Submodule.span k (E '' {q | 1 ≤ tgt q - src q}) ≤
      Submodule.span k (E '' {q | d + 1 ≤ tgt q - src q}) := by
  apply span_mul_le hE
  intro q hq r hr h
  simp only [Set.mem_ofPred_eq, tgt_mkP, src_mkP] at *
  have := (pathN_of q).1; have := (pathN_of r).1; omega

private theorem St_eq : St p = {q | 1 ≤ tgt q - src q} := by
  ext q; simp only [St, Set.mem_ofPred_eq]; omega

private theorem pow_mem (hE : IsNakayamaBasis p k A E) {z : A}
    (hz : z ∈ Submodule.span k (E '' St p)) (n : ℕ) :
    z ^ n ∈ Submodule.span k (E '' {q | n ≤ tgt q - src q}) := by
  induction n with
  | zero =>
    have : {q : Paths p | 0 ≤ tgt q - src q} = Set.univ := by ext q; simp
    rw [this, span_univ]; trivial
  | succ n ih =>
    rw [pow_succ]; rw [St_eq] at hz
    exact filt_mul hE n (Submodule.mul_mem_mul ih hz)

private theorem nilp (hE : IsNakayamaBasis p k A E) {z : A}
    (hz : z ∈ Submodule.span k (E '' St p)) : IsNilpotent z := by
  refine ⟨p.semilength + 1, ?_⟩
  have := pow_mem hE hz (p.semilength + 1)
  have hempty : {q : Paths p | p.semilength + 1 ≤ tgt q - src q} = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := tgt_le_s q; omega
  rwa [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at this

private theorem jac_eq (hE : IsNakayamaBasis p k A E) :
    (Ring.jacobson A).restrictScalars k = Submodule.span k (E '' St p) := by
  ext x
  rw [Submodule.restrictScalars_mem, ← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp only [Submodule.mem_bot, sub_eq_zero]
  constructor
  · intro hx
    rw [mem_span_iff]
    intro q hq
    by_contra hlt
    have hd : src q = tgt q := by
      have := (pathN_of q).1; simp only [St, Set.mem_ofPred_eq] at hlt; omega
    obtain ⟨z, hz⟩ := hx (-((E.repr x q)⁻¹) • E q)
    have h1 := congrArg (fun w => E.repr w q) hz
    rw [map_add, Finsupp.add_apply, phi_mul hE hd, phi_mul hE hd, phi_one hE hd,
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h1
    rw [mul_assoc, neg_mul, inv_mul_cancel₀ hq, mul_neg, mul_one, neg_add_cancel] at h1
    exact zero_ne_one h1
  · intro hx y
    have hyx : y * x ∈ Submodule.span k (E '' St p) := by
      refine mul_mem_span hE (S := Set.univ) ?_ (by rw [span_univ]; trivial) hx
      intro q _ r hr h
      simp only [St, Set.mem_ofPred_eq, src_mkP, tgt_mkP] at *
      have := (pathN_of q).1; omega
    obtain ⟨z, hz⟩ := (IsNilpotent.isUnit_add_one (nilp hE hyx)).exists_left_inv
    exact ⟨z, by rw [mul_assoc, ← hz, mul_add, mul_one]⟩

/-- The arrow from `a` to `a + 1`. -/
def arr (a : ℕ) (ha : a < p.semilength) : Paths p := mkP a (a + 1) (pathN_arrow ha)

private theorem sub_inf {P Q : Submodule k A} (hP : IsSubBimodule P) (hQ : IsSubBimodule Q) :
    IsSubBimodule (P ⊓ Q) := fun a x hx =>
  ⟨⟨(hP a x hx.1).1, (hQ a x hx.2).1⟩, ⟨(hP a x hx.1).2, (hQ a x hx.2).2⟩⟩

private theorem not_both {P Q : Submodule k A} (h : Disjoint P Q) {q : Paths p}
    (h1 : E q ∈ P) (h2 : E q ∈ Q) : False :=
  E.ne_zero q ((Submodule.disjoint_def.1 h) _ h1 h2)

private theorem src_lt_s {q : Paths p} (hq : src q < tgt q) : src q < p.semilength := by
  have := tgt_le_s q; omega

private theorem conn (hE : IsNakayamaBasis p k A E) {X : Submodule k A} (hX : IsSubBimodule X)
    {q : Paths p} (hq : src q < tgt q) (h : E (arr (src q) (src_lt_s hq)) ∈ X) : E q ∈ X := by
  have hp : PathN p (src q + 1) (tgt q) := pathN_mono (pathN_of q) (by omega) (by omega) le_rfl
  have : E (arr (src q) (src_lt_s hq)) * E (mkP _ _ hp) = E q := by
    rw [mul_mk hE (q := arr (src q) (src_lt_s hq)) (r := mkP _ _ hp) rfl (pathN_of q)]; congr 1
  rw [← this]; exact (hX _ _ h).2

private theorem l1 (hE : IsNakayamaBasis p k A E) {X Y : Submodule k A} (hX : IsSubBimodule X)
    (hY : IsSubBimodule Y) (hXY : Disjoint X Y) {b : ℕ} (hb : b + 2 ≤ p.semilength)
    (hc : height p (2 * (b + 1)) ≠ 0) (h1 : E (arr b (by omega)) ∈ X)
    (h2 : E (arr (b + 1) (by omega)) ∈ Y) : False := by
  have hp := pathN_two hb hc
  have : E (arr b (by omega)) * E (arr (b + 1) (by omega)) = E (mkP b (b + 2) hp) :=
    mul_mk hE rfl hp
  exact not_both hXY (this ▸ (hX _ _ h1).2) (this ▸ (hY _ _ h2).1)

private theorem mem_sup_cases (hE : IsNakayamaBasis p k A E) {X Y : Submodule k A}
    (hX : IsSubBimodule X) (hY : IsSubBimodule Y) {q : Paths p} (h : E q ∈ X ⊔ Y) :
    E q ∈ X ∨ E q ∈ Y := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h
  have h1 := congrArg (fun w => E.repr w q) hyz
  simp only [map_add, Finsupp.add_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  by_cases hy0 : E.repr y q = 0
  · right; exact basis_mem hE hY hz (by rw [hy0, zero_add] at h1; rw [h1]; exact one_ne_zero)
  · left; exact basis_mem hE hX hy hy0

private theorem mem_iSup_cases (hE : IsNakayamaBasis p k A E) {ι : Type*}
    {N : ι → Submodule k A} (hN : ∀ i, IsSubBimodule (N i)) {q : Paths p}
    (h : E q ∈ ⨆ i, N i) : ∃ i, E q ∈ N i := by
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp N (E q)).1 h
  have h1 := congrArg (fun w => E.coord q w) hsum
  simp only [Finsupp.sum, map_sum, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  exact ⟨i, basis_mem hE (hN i) (hf i) hi⟩


private theorem bimod_of (hE : IsNakayamaBasis p k A E) {S : Set (Paths p)}
    (hl : ∀ r q : Paths p, q ∈ S → ∀ h : tgt r = src q ∧ PathN p (src r) (tgt q), mkP _ _ h.2 ∈ S)
    (hr : ∀ q r : Paths p, q ∈ S → ∀ h : tgt q = src r ∧ PathN p (src q) (tgt r), mkP _ _ h.2 ∈ S) :
    IsSubBimodule (Submodule.span k (E '' S)) := by
  intro a x hx
  have ha : a ∈ Submodule.span k (E '' Set.univ) := by rw [span_univ]; trivial
  exact ⟨mul_mem_span hE (fun r _ q hq h => hl r q hq h) ha hx,
    mul_mem_span hE (fun q hq r _ h => hr q r hq h) hx ha⟩

private theorem split_contra (hE : IsNakayamaBasis p k A E) {X : Submodule k A}
    (hX : IsSubBimodule X) (hXJ : X ≤ Submodule.span k (E '' St p)) (hXi : IsIndecomposable X)
    {a a' c : ℕ} (hac : a < c) (hca : c ≤ a') (has : a' < p.semilength)
    (hc : height p (2 * c) = 0) (h1 : E (arr a (by omega)) ∈ X) (h2 : E (arr a' has) ∈ X) :
    False := by
  classical
  set Ls : Set (Paths p) := {q | src q < tgt q ∧ tgt q ≤ c} with hLs
  set Rs : Set (Paths p) := {q | src q < tgt q ∧ c ≤ src q} with hRs
  have hL : IsSubBimodule (Submodule.span k (E '' Ls)) := by
    apply bimod_of hE
    · intro r q hq h
      simp only [hLs, Set.mem_ofPred_eq, src_mkP, tgt_mkP] at *
      have := (pathN_of r).1; omega
    · intro q r hq h
      simp only [hLs, Set.mem_ofPred_eq, src_mkP, tgt_mkP] at *
      refine ⟨by have := (pathN_of r).1; omega, ?_⟩
      by_contra hcon
      exact pathN_cross h.2 (z := c) (by omega) (by omega) hc
  have hR : IsSubBimodule (Submodule.span k (E '' Rs)) := by
    apply bimod_of hE
    · intro r q hq h
      simp only [hRs, Set.mem_ofPred_eq, src_mkP, tgt_mkP] at *
      refine ⟨by have := (pathN_of r).1; omega, ?_⟩
      by_contra hcon
      exact pathN_cross h.2 (z := c) (by omega) (by omega) hc
    · intro q r hq h
      simp only [hRs, Set.mem_ofPred_eq, src_mkP, tgt_mkP] at *
      have := (pathN_of r).1; omega
  have hdisj : Disjoint (Submodule.span k (E '' Ls)) (Submodule.span k (E '' Rs)) := by
    apply E.linearIndependent.disjoint_span_image
    rw [Set.disjoint_left]
    rintro q ⟨h1, h2⟩ ⟨h3, h4⟩; omega
  have hcover : X ≤ (X ⊓ Submodule.span k (E '' Ls)) ⊔ (X ⊓ Submodule.span k (E '' Rs)) := by
    intro x hx
    set cL : Paths p → k := fun q => if q ∈ Ls then E.repr x q else 0 with hcL
    set xL : A := ∑ q, cL q • E q with hxL
    have hrepr : ∀ q, E.repr xL q = cL q := fun q => by
      rw [hxL, E.repr_sum_self]
    have hxJ := mem_span_iff.1 (hXJ hx)
    refine Submodule.mem_sup.2 ⟨xL, ⟨?_, ?_⟩, x - xL, ⟨X.sub_mem hx ?_, ?_⟩, add_sub_cancel _ _⟩
    · exact Submodule.sum_mem _ fun q _ => by
        rw [hcL]; dsimp only; split_ifs
        · exact proj_mem hE hX hx q
        · rw [zero_smul]; exact X.zero_mem
    · rw [SetLike.mem_coe, mem_span_iff]; intro q hq
      rw [hrepr, hcL] at hq; dsimp only at hq; split_ifs at hq with h
      · exact h
      · exact absurd rfl hq
    · exact Submodule.sum_mem _ fun q _ => by
        rw [hcL]; dsimp only; split_ifs
        · exact proj_mem hE hX hx q
        · rw [zero_smul]; exact X.zero_mem
    · rw [SetLike.mem_coe, mem_span_iff]; intro q hq
      rw [map_sub, Finsupp.sub_apply, hrepr, hcL] at hq; dsimp only at hq
      split_ifs at hq with h
      · exact absurd (sub_self _) hq
      · rw [sub_zero] at hq
        have hst : src q < tgt q := hxJ q hq
        simp only [hLs, hRs, Set.mem_ofPred_eq, not_and, not_le] at h ⊢
        refine ⟨hst, ?_⟩
        by_contra hcon
        exact pathN_cross (pathN_of q) (z := c) (by omega) (h hst) hc
  have heq : (X ⊓ Submodule.span k (E '' Ls)) ⊔ (X ⊓ Submodule.span k (E '' Rs)) = X :=
    le_antisymm (sup_le inf_le_left inf_le_left) hcover
  rcases hXi.2 _ _ (sub_inf hX hL) (sub_inf hX hR) (hdisj.mono inf_le_right inf_le_right) heq
    with h | h
  · refine E.ne_zero (arr a (by omega)) ((Submodule.eq_bot_iff _).1 h _ ⟨h1, ?_⟩)
    exact Submodule.subset_span ⟨_, ⟨by simp [arr], by simp [arr]; omega⟩, rfl⟩
  · refine E.ne_zero (arr a' has) ((Submodule.eq_bot_iff _).1 h _ ⟨h2, ?_⟩)
    exact Submodule.subset_span ⟨_, ⟨by simp [arr], by simp [arr]; omega⟩, rfl⟩


end Alg

/-- Number of touch points strictly between the origin and `a`, i.e. the block of arrow `a`. -/
def beta (p : DyckWord) (a : ℕ) : ℕ :=
  ((Finset.range a).filter fun c => height p (2 * (c + 1)) = 0).card

private theorem beta_zero : beta p 0 = 0 := by simp [beta]

private theorem beta_succ (a : ℕ) :
    beta p (a + 1) = beta p a + if height p (2 * (a + 1)) = 0 then 1 else 0 := by
  unfold beta
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

private theorem beta_mono {a b : ℕ} (h : a ≤ b) : beta p a ≤ beta p b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

private theorem beta_lt_of_touch {a z b : ℕ} (h1 : a < z) (h2 : z ≤ b)
    (hz : height p (2 * z) = 0) : beta p a < beta p b := by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  have := beta_succ (p := p) y
  rw [if_pos hz] at this
  have := beta_mono (p := p) (show a ≤ y by omega)
  have := beta_mono (p := p) h2
  omega

private theorem exists_touch {a b : ℕ} (hab : a ≤ b) (hlt : beta p a < beta p b) :
    ∃ z, a < z ∧ z ≤ b ∧ height p (2 * z) = 0 := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            omega
  | succ b ih =>
    by_cases hz : height p (2 * (b + 1)) = 0
    · rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact ⟨b + 1, h, le_rfl, hz⟩
      · obtain rfl : a = b + 1 := by omega
        omega
    · have hs := beta_succ (p := p) b
      rw [if_neg hz, add_zero] at hs
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · obtain ⟨z, h1, h2, h3⟩ := ih (by omega) (by omega)
        exact ⟨z, h1, by omega, h3⟩
      · obtain rfl : a = b + 1 := by omega
        omega

private theorem height_s : height p (2 * p.semilength) = 0 := height_end

private theorem beta_lt_T {a : ℕ} (ha : a < p.semilength) : beta p a < touchPoints p := by
  rw [touchPoints_eq]
  exact beta_lt_of_touch ha le_rfl height_s

private theorem ivt : ∀ n j, j ≤ beta p n → ∃ a ≤ n, beta p a = j := by
  intro n
  induction n with
  | zero => intro j hj; exact ⟨0, le_rfl, by rw [beta_zero] at hj ⊢; omega⟩
  | succ n ih =>
    intro j hj
    by_cases h : j ≤ beta p n
    · obtain ⟨a, ha, hb⟩ := ih j h; exact ⟨a, by omega, hb⟩
    · have := beta_succ (p := p) n
      refine ⟨n + 1, le_rfl, ?_⟩
      split_ifs at this <;> omega

private theorem rep (j : ℕ) (hj : j < touchPoints p) : ∃ a, a < p.semilength ∧ beta p a = j := by
  rw [touchPoints_eq] at hj
  replace hj : j < beta p p.semilength := hj
  have hs : p.semilength ≠ 0 := by
    intro h; rw [h, beta_zero] at hj; omega
  have := beta_succ (p := p) (p.semilength - 1)
  rw [show p.semilength - 1 + 1 = p.semilength by omega, if_pos height_s] at this
  obtain ⟨a, ha, hb⟩ := ivt (p := p) (p.semilength - 1) j (by omega)
  exact ⟨a, by omega, hb⟩

private theorem beta_eq_of_path {u v w : ℕ} (h : PathN p u v) (h1 : u ≤ w) (h2 : w < v) :
    beta p u = beta p w := by
  by_contra hne
  have := beta_mono (p := p) h1
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_touch (p := p) h1 (by omega)
  exact pathN_cross h hz1 (by omega) hz3

private theorem block_const {α : Sort*} {f : ℕ → α} {a b : ℕ} (hab : a ≤ b)
    (hβ : beta p a = beta p b)
    (hf : ∀ c, a ≤ c → c < b → height p (2 * (c + 1)) ≠ 0 → f c = f (c + 1)) : f a = f b := by
  have key : ∀ d, a + d ≤ b → f a = f (a + d) := by
    intro d
    induction d with
    | zero => intro; rfl
    | succ d ih =>
      intro hd
      rw [ih (by omega), ← add_assoc]
      refine hf _ (by omega) (by omega) fun hz => ?_
      have := beta_lt_of_touch (p := p) (a := a) (z := a + d + 1) (b := b) (by omega) hd hz
      omega
  have := key (b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at this

section Alg2

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]
  {E : Module.Basis (Paths p) k A}

/-- Labels of the summands containing arrow `c`. -/
def lab {ι : Type*} (E : Module.Basis (Paths p) k A) (N : ι → Submodule k A) (c : ℕ) : Set ι :=
  {i | ∃ h : c < p.semilength, E (arr c h) ∈ N i}

private theorem same_part (hE : IsNakayamaBasis p k A E) {ι : Type*} {N : ι → Submodule k A}
    (hN : ∀ i, IsSubBimodule (N i)) (hd : Pairwise (Function.onFun Disjoint N)) {c : ℕ}
    (hc2 : c + 2 ≤ p.semilength) (hh : height p (2 * (c + 1)) ≠ 0)
    (h0 : ∃ i, E (arr c (by omega)) ∈ N i) (h1 : ∃ i, E (arr (c + 1) (by omega)) ∈ N i) :
    lab E N c = lab E N (c + 1) := by
  obtain ⟨i0, hi0⟩ := h0
  obtain ⟨j0, hj0⟩ := h1
  have hij : i0 = j0 := by
    by_contra hne
    exact l1 hE (hN i0) (hN j0) (hd hne) hc2 hh hi0 hj0
  subst hij
  ext i
  simp only [lab, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hi⟩
    by_cases he : i = i0
    · exact ⟨by omega, he ▸ hj0⟩
    · exact (not_both (hd he) hi hi0).elim
  · rintro ⟨h, hi⟩
    by_cases he : i = i0
    · exact ⟨by omega, he ▸ hi0⟩
    · exact (not_both (hd he) hi hj0).elim

private theorem lab_const (hE : IsNakayamaBasis p k A E) {ι : Type*} {N : ι → Submodule k A}
    (hN : ∀ i, IsSubBimodule (N i)) (hd : Pairwise (Function.onFun Disjoint N)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < p.semilength) (hβ : beta p a = beta p b)
    (hcov : ∀ c (h : c < p.semilength), a ≤ c → c ≤ b → ∃ i, E (arr c h) ∈ N i) :
    lab E N a = lab E N b :=
  block_const hab hβ fun c h1 h2 hh =>
    same_part hE hN hd (by omega) hh (hcov c (by omega) h1 (by omega))
      (hcov (c + 1) (by omega) (by omega) (by omega))

/-- Paths of positive length in block `j`. -/
def Blk (p : DyckWord) (j : ℕ) : Set (Paths p) := {q | src q < tgt q ∧ beta p (src q) = j}

private theorem arr_mem_blk {c : ℕ} (h : c < p.semilength) : arr c h ∈ Blk p (beta p c) :=
  ⟨by simp [arr], rfl⟩

private theorem blk_bimod (hE : IsNakayamaBasis p k A E) (j : ℕ) :
    IsSubBimodule (Submodule.span k (E '' Blk p j)) := by
  apply bimod_of hE
  · intro r q hq h
    obtain ⟨hq1, hq2⟩ := hq
    have hr := (pathN_of r).1
    simp only [Blk, Set.mem_ofPred_eq, src_mkP, tgt_mkP]
    refine ⟨by omega, ?_⟩
    rw [beta_eq_of_path h.2 (w := src q) (by omega) hq1, hq2]
  · intro q r hq h
    obtain ⟨hq1, hq2⟩ := hq
    have hr := (pathN_of r).1
    simp only [Blk, Set.mem_ofPred_eq, src_mkP, tgt_mkP]
    exact ⟨by omega, hq2⟩

private theorem exists_dec (hE : IsNakayamaBasis p k A E) :
    ∃ N : Fin (touchPoints p) → Submodule k A, IsIndecompDecomposition N := by
  classical
  refine ⟨fun j => Submodule.span k (E '' Blk p j), ⟨fun j => ⟨blk_bimod hE j, ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨a, ha, hb⟩ := rep (p := p) j j.isLt
    rw [Submodule.ne_bot_iff]
    exact ⟨E (arr a ha), Submodule.subset_span ⟨_, hb ▸ arr_mem_blk ha, rfl⟩, E.ne_zero _⟩
  · intro P Q hP hQ hPQ hsup
    obtain ⟨a, ha, hb⟩ := rep (p := p) j j.isLt
    let NB : Bool → Submodule k A := fun b => if b then P else Q
    have hNB : ∀ b, IsSubBimodule (NB b) := fun b => by cases b <;> simpa [NB]
    have hdB : Pairwise (Function.onFun Disjoint NB) := by
      intro b b' hne
      cases b <;> cases b' <;> simp_all [NB, Function.onFun, disjoint_comm]
    have hcov : ∀ c (h : c < p.semilength), beta p c = j → ∃ b, E (arr c h) ∈ NB b := by
      intro c h hc
      have hm : E (arr c h) ∈ P ⊔ Q := hsup ▸ Submodule.subset_span ⟨_, hc ▸ arr_mem_blk h, rfl⟩
      rcases mem_sup_cases hE hP hQ hm with h' | h'
      · exact ⟨true, by simpa [NB] using h'⟩
      · exact ⟨false, by simpa [NB] using h'⟩
    have hlab : ∀ c (h : c < p.semilength), beta p c = j → lab E NB c = lab E NB a := by
      intro c h hc
      have hcv : ∀ {x y : ℕ}, beta p x = j → beta p y = j → ∀ z (h : z < p.semilength),
          x ≤ z → z ≤ y → ∃ b, E (arr z h) ∈ NB b := by
        intro x y hx hy z hz h1 h2
        refine hcov z hz (le_antisymm ?_ ?_)
        · exact (beta_mono h2).trans hy.le
        · exact hx.symm.le.trans (beta_mono h1)
      rcases le_total c a with hca | hca
      · exact lab_const hE hNB hdB hca ha (hc.trans hb.symm) (hcv hc hb)
      · exact (lab_const hE hNB hdB hca h (hb.trans hc.symm) (hcv hb hc)).symm
    have hall : ∀ b, E (arr a ha) ∈ NB b → Submodule.span k (E '' Blk p j) ≤ NB b := by
      intro b hab
      rw [Submodule.span_le]
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hl := hlab (src q) (src_lt_s hq1) hq2
      have : b ∈ lab E NB (src q) := hl ▸ ⟨ha, hab⟩
      obtain ⟨_, hm⟩ := this
      exact conn hE (hNB b) hq1 hm
    obtain ⟨b, hb'⟩ := hcov a ha hb
    cases b
    · left
      have h1 := hall false hb'
      simp only [NB] at h1
      rw [eq_bot_iff]
      intro x hx
      have hx' : x ∈ P ⊔ Q := Submodule.mem_sup_left hx
      rw [hsup] at hx'
      exact (Submodule.disjoint_def.1 hPQ) x hx (h1 hx')
    · right
      have h1 := hall true hb'
      simp only [NB] at h1
      rw [eq_bot_iff]
      intro x hx
      have hx' : x ∈ P ⊔ Q := Submodule.mem_sup_right hx
      rw [hsup] at hx'
      exact (Submodule.disjoint_def.1 hPQ) x (h1 hx') hx
  · rw [iSupIndep_def]
    intro i
    refine Disjoint.mono_right (c := Submodule.span k (E '' {q | beta p (src q) ≠ i})) ?_ ?_
    · refine iSup₂_le fun j hj => Submodule.span_mono (Set.image_mono ?_)
      rintro q ⟨-, hq⟩
      exact fun h => hj (Fin.ext (hq.symm.trans h))
    · apply E.linearIndependent.disjoint_span_image
      rw [Set.disjoint_left]
      rintro q ⟨-, h1⟩ h2
      exact h2 h1
  · rw [jac_eq hE]
    apply le_antisymm
    · exact iSup_le fun j => Submodule.span_mono (Set.image_mono fun q hq => hq.1)
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨beta p (src q), beta_lt_T (src_lt_s hq)⟩
        (Submodule.subset_span ⟨q, ⟨hq, rfl⟩, rfl⟩)

private theorem uniq (hE : IsNakayamaBasis p k A E) {m : ℕ} (N : Fin m → Submodule k A)
    (hN : IsIndecompDecomposition N) : m = touchPoints p := by
  classical
  obtain ⟨hNi, hind, hsup⟩ := hN
  have hB : ∀ i, IsSubBimodule (N i) := fun i => (hNi i).1
  have hd : Pairwise (Function.onFun Disjoint N) := hind.pairwiseDisjoint
  have hJ : ∀ i, N i ≤ Submodule.span k (E '' St p) := fun i =>
    (le_iSup N i).trans (hsup.trans (jac_eq hE)).le
  have hcov : ∀ c (h : c < p.semilength), ∃ i, E (arr c h) ∈ N i := by
    intro c h
    refine mem_iSup_cases hE hB ?_
    rw [hsup, jac_eq hE]
    exact Submodule.subset_span ⟨arr c h, show src (arr c h) < tgt (arr c h) by simp [arr], rfl⟩
  have hsame : ∀ {i a b} (ha : a < p.semilength) (hb : b < p.semilength),
      E (arr a ha) ∈ N i → E (arr b hb) ∈ N i → beta p a = beta p b := by
    intro i a b ha hb h1 h2
    rcases le_total a b with hab | hab
    · by_contra hne
      obtain ⟨z, hz1, hz2, hz3⟩ := exists_touch (p := p) hab
        (lt_of_le_of_ne (beta_mono hab) hne)
      exact split_contra hE (hB i) (hJ i) (hNi i).2 hz1 hz2 hb hz3 h1 h2
    · by_contra hne
      obtain ⟨z, hz1, hz2, hz3⟩ := exists_touch (p := p) hab
        (lt_of_le_of_ne (beta_mono hab) (Ne.symm hne))
      exact split_contra hE (hB i) (hJ i) (hNi i).2 hz1 hz2 ha hz3 h2 h1
  have hlab : ∀ {a b} (ha : a < p.semilength) (hb : b < p.semilength), beta p a = beta p b →
      lab E N a = lab E N b := by
    intro a b ha hb hab
    rcases le_total a b with h | h
    · exact lab_const hE hB hd h hb hab fun c hc _ _ => hcov c hc
    · exact (lab_const hE hB hd h ha hab.symm fun c hc _ _ => hcov c hc).symm
  have harr : ∀ i, ∃ c, ∃ h : c < p.semilength, E (arr c h) ∈ N i := by
    intro i
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (hNi i).2.1
    obtain ⟨q, hq⟩ : ∃ q, E.repr x q ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (E.repr.injective (by ext q; simp [h q]))
    have hqm := basis_mem hE (hB i) hx hq
    have hst : src q < tgt q := mem_span_iff.1 (hJ i hx) q hq
    obtain ⟨j, hj⟩ := hcov (src q) (src_lt_s hst)
    have hqj := conn hE (hB j) hst hj
    by_cases hij : j = i
    · exact ⟨_, _, hij ▸ hj⟩
    · exact (not_both (hd hij) hqj hqm).elim
  choose c hc hcm using harr
  choose r hr hrb using fun j : Fin (touchPoints p) => rep (p := p) j j.isLt
  choose ι hι using fun j : Fin (touchPoints p) => hcov (r j) (hr j)
  have h1 : m ≤ touchPoints p := by
    have : Function.Injective fun i : Fin m => (⟨beta p (c i), beta_lt_T (hc i)⟩ : Fin _) := by
      intro i i' h
      simp only [Fin.mk.injEq] at h
      have := hlab (hc i) (hc i') h
      have hm : i ∈ lab E N (c i') := this ▸ ⟨hc i, hcm i⟩
      obtain ⟨_, hm⟩ := hm
      by_contra hne
      exact not_both (hd hne) hm (hcm i')
    simpa using Fintype.card_le_of_injective _ this
  have h2 : touchPoints p ≤ m := by
    have : Function.Injective ι := by
      intro j j' h
      have := hsame (hr j) (hr j') (hι j) (h ▸ hι j')
      exact Fin.ext ((hrb j).symm.trans (this.trans (hrb j')))
    simpa using Fintype.card_le_of_injective _ this
  omega

end Alg2

end OMA.P_mo_361361

theorem OMA.solution : type_of% @OMA.S_mo_361361.main := by
  intro k A _ _ _ p E hE
  exact ⟨OMA.P_mo_361361.exists_dec hE, fun m N hN => OMA.P_mo_361361.uniq hE N hN⟩
