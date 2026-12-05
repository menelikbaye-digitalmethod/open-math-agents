import OMAStatements.S_mo_255779
import Mathlib

open MulOpposite OMA.S_mo_255779

namespace OMA.P255779

universe u

section Full

variable {A : Type u} [Ring A]

private lemma one_mem_span (e : A)
    (hF : ∀ (M : Type u) [AddCommGroup M] [Module A M], (∀ m : M, e • m = 0) → ∀ m : M, m = 0) :
    ∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * e * b i = 1 := by
  let L : Submodule A A := Submodule.span A (Set.range (fun p : A × A => p.1 * e * p.2))
  have key : (1 : A) ∈ L := by
    have h := hF (A ⧸ L) ?_ (Submodule.Quotient.mk 1)
    · exact (Submodule.Quotient.mk_eq_zero L).mp h
    · intro m
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L m
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨(1, x), by simp [smul_eq_mul]⟩
  have hall : ∀ x ∈ L, ∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * e * b i = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      exact ⟨1, fun _ => p, fun _ => q, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, b, rfl⟩ := hx
      obtain ⟨m, c, d, rfl⟩ := hy
      exact ⟨n + m, Fin.append a c, Fin.append b d, by simp [Fin.sum_univ_add]⟩
    | smul r x _ hx =>
      obtain ⟨n, a, b, rfl⟩ := hx
      exact ⟨n, fun i => r * a i, b, by simp [Finset.mul_sum, mul_assoc, smul_eq_mul]⟩
  exact hall 1 key

end Full

section FF

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
variable {W W' : Type u} [AddCommGroup W] [Module A W] [Module Aᵐᵒᵖ W] [SMulCommClass A Aᵐᵒᵖ W]
  [AddCommGroup W'] [Module A W'] [Module Aᵐᵒᵖ W'] [SMulCommClass A Aᵐᵒᵖ W']

private lemma mem_cs {X : Type u} [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] {w : X} :
    w ∈ cornerSub e X ↔ e • w = w ∧ op e • w = w := Iff.rfl

include he in
private lemma hee (x : A) : e * (e * x) = e * x := by rw [← mul_assoc, he.eq]

include he in
private lemma hee' (x : A) : x * e * e = x * e := by rw [mul_assoc, he.eq]

private lemma corner_eq (c : he.Corner) : e * c.1 = c.1 ∧ c.1 * e = c.1 :=
  (Subsemigroup.mem_corner_iff he).mp c.2

private def cor (x : A) : he.Corner := ⟨e * x * e, x, rfl⟩

private lemma cor_val (x : A) : (cor he x).1 = e * x * e := rfl

private lemma opsmul_mem (c : he.Corner) {x : W} (hx : x ∈ cornerSub e W) :
    op c.1 • x ∈ cornerSub e W := by
  obtain ⟨h1, h2⟩ := corner_eq he c
  refine mem_cs.2 ⟨?_, ?_⟩
  · rw [smul_comm e (op c.1) x, (mem_cs.1 hx).1]
  · rw [smul_smul, ← op_mul, h2]

private lemma smul_mem' (c : he.Corner) {x : W} (hx : x ∈ cornerSub e W) :
    c.1 • x ∈ cornerSub e W := by
  obtain ⟨h1, h2⟩ := corner_eq he c
  refine mem_cs.2 ⟨?_, ?_⟩
  · rw [smul_smul, h1]
  · rw [← smul_comm c.1 (op e) x, (mem_cs.1 hx).2]

private lemma dsum {X : Type u} [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X]
    [SMulCommClass A Aᵐᵒᵖ X] {n : ℕ} (P Q R T : Fin n → A) (z : X) :
    ∑ i, ∑ j, P i • op (Q j) • R i • op (T j) • z =
      (∑ i, P i * R i) • op (∑ j, T j * Q j) • z := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← smul_comm (R i) (op (Q j)), smul_smul (P i), smul_smul (op (Q j)), ← op_mul]

variable {n : ℕ} (a b : Fin n → A)

include he in
private lemma X_mem (i j : Fin n) (w : W) : (e * b i) • op (a j * e) • w ∈ cornerSub e W := by
  refine mem_cs.2 ⟨?_, ?_⟩
  · rw [smul_smul, hee he]
  · rw [← smul_comm (e * b i) (op e), smul_smul (op e), ← op_mul, hee' he]

private def Xh (i j : Fin n) : W →+ cornerSub e W :=
  AddMonoidHom.codRestrict ((DistribSMul.toAddMonoidHom W (e * b i)).comp
    (DistribSMul.toAddMonoidHom W (op (a j * e)))) (cornerSub e W)
    (fun w => X_mem he a b i j w)

private def fh (φ : cornerSub e W →+ cornerSub e W') : W →+ W' where
  toFun w := ∑ i, ∑ j, a i • op (b j) • (φ (Xh he a b i j w) : W')
  map_zero' := by simp
  map_add' w w' := by simp [map_add, smul_add, Finset.sum_add_distrib]

omit [SMulCommClass A Aᵐᵒᵖ W'] in
private lemma fh_apply (φ : cornerSub e W →+ cornerSub e W') (w : W) :
    fh he a b φ w = ∑ i, ∑ j, a i • op (b j) • (φ (Xh he a b i j w) : W') := rfl

private lemma decomp (hab : ∑ i, a i * e * b i = 1) (w : W) :
    ∑ i, ∑ j, a i • op (b j) • (e * b i) • op (a j * e) • w = w := by
  rw [dsum]
  have h1 : ∑ i, a i * (e * b i) = 1 := by simpa only [mul_assoc] using hab
  rw [h1, hab, op_one, one_smul, one_smul]

private lemma s1 (hab : ∑ i, a i * e * b i = 1) : ∑ i, a i * (e * b i * e) = e := by
  have : ∀ i, a i * (e * b i * e) = (a i * e * b i) * e := fun i => by simp only [mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, hab, one_mul]

private lemma s2 (hab : ∑ i, a i * e * b i = 1) : ∑ j, e * a j * e * b j = e := by
  have : ∀ j, e * a j * e * b j = e * (a j * e * b j) := fun j => by simp only [mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hab, mul_one]

private lemma X_restr (x : W) (hx1 : e • x = x) (hx2 : op e • x = x) (i j : Fin n) :
    (e * b i) • op (a j * e) • x = (e * b i * e) • op (e * a j * e) • x := by
  rw [mul_assoc e (a j) e, op_mul e (a j * e), mul_smul (op (a j * e)) (op e), hx2,
    mul_smul (e * b i) e, smul_comm e (op (a j * e)), hx1]

include he in
private lemma XL (hab : ∑ i, a i * e * b i = 1) (a' : A) (i j : Fin n) (w : W) :
    (e * b i) • op (a j * e) • a' • w =
      ∑ k, (e * (b i * a' * a k) * e) • (e * b k) • op (a j * e) • w := by
  have hs : ∑ k, e * (b i * a' * a k) * e * (e * b k) = e * b i * a' := by
    have : ∀ k, e * (b i * a' * a k) * e * (e * b k) = (e * b i * a') * (a k * e * b k) := by
      intro k; simp only [mul_assoc, hee he]
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hab, mul_one]
  simp only [smul_smul]
  rw [← Finset.sum_smul, hs, ← smul_comm a' (op (a j * e)) w, smul_smul]

include he in
private lemma XR (hab : ∑ i, a i * e * b i = 1) (a' : A) (i j : Fin n) (w : W) :
    (e * b i) • op (a j * e) • op a' • w =
      ∑ k, op (e * (b k * a' * a j) * e) • (e * b i) • op (a k * e) • w := by
  have hs : ∑ k, a k * e * (e * (b k * a' * a j) * e) = a' * (a j * e) := by
    have : ∀ k, a k * e * (e * (b k * a' * a j) * e) = (a k * e * b k) * (a' * (a j * e)) := by
      intro k; simp only [mul_assoc, hee he]
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul, hab, one_mul]
  have hterm : ∀ k, op (e * (b k * a' * a j) * e) • (e * b i) • op (a k * e) • w =
      (e * b i) • op (a k * e * (e * (b k * a' * a j) * e)) • w := by
    intro k
    rw [← smul_comm (e * b i) (op (e * (b k * a' * a j) * e)), smul_smul (op _), ← op_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, hs,
    smul_smul (op (a j * e)), ← op_mul]

private lemma LL (hab : ∑ i, a i * e * b i = 1) (a' : A) (v : Fin n → Fin n → W')
    (hv : ∀ k j, e • v k j = v k j) :
    ∑ i, ∑ j, a i • op (b j) • ∑ k, (e * (b i * a' * a k) * e) • v k j =
      a' • ∑ i, ∑ j, a i • op (b j) • v i j := by
  have hs : ∀ k, ∑ i, a i * (e * (b i * a' * a k) * e) = a' * a k * e := by
    intro k
    have : ∀ i, a i * (e * (b i * a' * a k) * e) = (a i * e * b i) * (a' * a k * e) := by
      intro i; simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, hab, one_mul]
  calc ∑ i, ∑ j, a i • op (b j) • ∑ k, (e * (b i * a' * a k) * e) • v k j
      = ∑ i, ∑ j, ∑ k, (a i * (e * (b i * a' * a k) * e)) • op (b j) • v k j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← smul_comm (e * (b i * a' * a k) * e) (op (b j)), smul_smul (a i)]
    _ = ∑ j, ∑ k, ∑ i, (a i * (e * (b i * a' * a k) * e)) • op (b j) • v k j :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)
    _ = ∑ j, ∑ k, a' • a k • op (b j) • v k j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul, hs k, mul_smul, mul_smul, smul_comm e (op (b j)), hv]
    _ = a' • ∑ i, ∑ j, a i • op (b j) • v i j := by
        simp only [Finset.smul_sum]
        exact Finset.sum_comm

private lemma RR (hab : ∑ i, a i * e * b i = 1) (a' : A) (v : Fin n → Fin n → W')
    (hv : ∀ i k, op e • v i k = v i k) :
    ∑ i, ∑ j, a i • op (b j) • ∑ k, op (e * (b k * a' * a j) * e) • v i k =
      op a' • ∑ i, ∑ j, a i • op (b j) • v i j := by
  have hs : ∀ k, ∑ j, e * (b k * a' * a j) * e * b j = e * b k * a' := by
    intro k
    have : ∀ j, e * (b k * a' * a j) * e * b j = (e * b k * a') * (a j * e * b j) := by
      intro j; simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hab, mul_one]
  calc ∑ i, ∑ j, a i • op (b j) • ∑ k, op (e * (b k * a' * a j) * e) • v i k
      = ∑ i, ∑ j, ∑ k, a i • op (e * (b k * a' * a j) * e * b j) • v i k := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul (op (b j)), ← op_mul]
    _ = ∑ i, ∑ k, ∑ j, a i • op (e * (b k * a' * a j) * e * b j) • v i k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, op a' • a i • op (b k) • v i k := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, hs k, op_mul (e * b k) a',
          mul_smul (op a'), op_mul e (b k), mul_smul (op (b k)), hv, smul_comm (a i) (op a')]
    _ = op a' • ∑ i, ∑ j, a i • op (b j) • v i j := by
        simp only [Finset.smul_sum]

omit [SMulCommClass A Aᵐᵒᵖ W'] in
private lemma phi_sumL (φ : cornerSub e W →+ cornerSub e W')
    (hL : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W'))
    (c : Fin n → he.Corner) (x : Fin n → cornerSub e W) (z : cornerSub e W)
    (hz : (z : W) = ∑ k, (c k).1 • (x k : W)) : (φ z : W') = ∑ k, (c k).1 • (φ (x k) : W') := by
  have hz' : z = ∑ k, (⟨(c k).1 • (x k : W), smul_mem' he (c k) (x k).2⟩ : cornerSub e W) := by
    apply Subtype.ext
    rw [hz, AddSubmonoidClass.coe_finsetSum]
  rw [hz', map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ => hL (c k) (x k) _ rfl

omit [SMulCommClass A Aᵐᵒᵖ W'] in
private lemma phi_sumR (φ : cornerSub e W →+ cornerSub e W')
    (hR : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W'))
    (c : Fin n → he.Corner) (x : Fin n → cornerSub e W) (z : cornerSub e W)
    (hz : (z : W) = ∑ k, op (c k).1 • (x k : W)) :
    (φ z : W') = ∑ k, op (c k).1 • (φ (x k) : W') := by
  have hz' : z = ∑ k, (⟨op (c k).1 • (x k : W), opsmul_mem he (c k) (x k).2⟩ : cornerSub e W) := by
    apply Subtype.ext
    rw [hz, AddSubmonoidClass.coe_finsetSum]
  rw [hz', map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ => hR (c k) (x k) _ rfl

private lemma ff (hab : ∑ i, a i * e * b i = 1) (φ : cornerSub e W →+ cornerSub e W')
    (hL : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W'))
    (hR : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W')) :
    ∃! f : W →+ W', (∀ (a : A) (w : W), f (a • w) = a • f w) ∧
      (∀ (a : A) (w : W), f (op a • w) = op a • f w) ∧
      ∀ x : cornerSub e W, f x = φ x := by
  refine ⟨fh he a b φ, ⟨fun a' w => ?_, fun a' w => ?_, fun x => ?_⟩, fun g hg => ?_⟩
  · rw [fh_apply, fh_apply]
    have key : ∀ i j, (φ (Xh he a b i j (a' • w)) : W') =
        ∑ k, (cor he (b i * a' * a k)).1 • (φ (Xh he a b k j w) : W') := fun i j =>
      phi_sumL he φ hL (fun k => cor he (b i * a' * a k)) (fun k => Xh he a b k j w)
        (Xh he a b i j (a' • w)) (XL he a b hab a' i j w)
    simp_rw [key]
    exact LL a b hab a' (fun k j => (φ (Xh he a b k j w) : W')) (fun k j => (mem_cs.1 (φ _).2).1)
  · rw [fh_apply, fh_apply]
    have key : ∀ i j, (φ (Xh he a b i j (op a' • w)) : W') =
        ∑ k, op (cor he (b k * a' * a j)).1 • (φ (Xh he a b i k w) : W') := fun i j =>
      phi_sumR he φ hR (fun k => cor he (b k * a' * a j)) (fun k => Xh he a b i k w)
        (Xh he a b i j (op a' • w)) (XR he a b hab a' i j w)
    simp_rw [key]
    exact RR a b hab a' (fun i k => (φ (Xh he a b i k w) : W')) (fun i k => (mem_cs.1 (φ _).2).2)
  · rw [fh_apply]
    have hv1 : e • (φ x : W') = φ x := (mem_cs.1 (φ x).2).1
    have hv2 : op e • (φ x : W') = φ x := (mem_cs.1 (φ x).2).2
    have hx1 : e • (x : W) = x := (mem_cs.1 x.2).1
    have hx2 : op e • (x : W) = x := (mem_cs.1 x.2).2
    have key : ∀ i j, (φ (Xh he a b i j x) : W') =
        (cor he (b i)).1 • op (cor he (a j)).1 • (φ x : W') := by
      intro i j
      have hu := opsmul_mem he (cor he (a j)) x.2
      rw [hL (cor he (b i)) ⟨_, hu⟩ (Xh he a b i j x) (X_restr a b (x : W) hx1 hx2 i j),
        hR (cor he (a j)) x ⟨_, hu⟩ rfl]
    simp_rw [key]
    rw [dsum]
    simp only [cor_val]
    rw [s1 a b hab, s2 a b hab, hv2, hv1]
  · obtain ⟨hg1, hg2, hg3⟩ := hg
    ext w
    rw [fh_apply]
    conv_lhs => rw [← decomp a b hab w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg1, hg2, ← hg3]
    rfl

end FF

section ES

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
  (N : Type u) [AddCommGroup N] [Module he.Corner N] [Module he.Cornerᵐᵒᵖ N]
  [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N]

private def Sg : AddSubgroup (A → A → N) where
  carrier := {β | (∀ x x' y, β (x + x') y = β x y + β x' y) ∧
    (∀ x y y', β x (y + y') = β x y + β x y') ∧
    (∀ (c : he.Corner) x y, β (c.1 * x) y = c • β x y) ∧
    (∀ (c : he.Corner) x y, β x (y * c.1) = op c • β x y)}
  add_mem' := by
    rintro β γ ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩
    · simp only [Pi.add_apply, h1, g1]; abel
    · simp only [Pi.add_apply, h2, g2]; abel
    · simp only [Pi.add_apply, h3, g3, smul_add]
    · simp only [Pi.add_apply, h4, g4, smul_add]
  zero_mem' := by
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩ <;> simp
  neg_mem' := by
    rintro β ⟨h1, h2, h3, h4⟩
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩
    · simp only [Pi.neg_apply, h1]; abel
    · simp only [Pi.neg_apply, h2]; abel
    · simp only [Pi.neg_apply, h3, smul_neg]
    · simp only [Pi.neg_apply, h4, smul_neg]

private def smulL (a : A) (β : Sg he N) : Sg he N :=
  ⟨fun x y => β.1 (x * a) y, by
    obtain ⟨h1, h2, h3, h4⟩ := β.2
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩
    · simp only [add_mul, h1]
    · exact h2 _ _ _
    · exact (congrArg (fun t => β.1 t y) (mul_assoc _ _ _)).trans (h3 c (x * a) y)
    · exact h4 _ _ _⟩

private def smulR (a : A) (β : Sg he N) : Sg he N :=
  ⟨fun x y => β.1 x (a * y), by
    obtain ⟨h1, h2, h3, h4⟩ := β.2
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩
    · exact h1 _ _ _
    · simp only [mul_add, h2]
    · exact h3 _ _ _
    · exact (congrArg (β.1 x) (mul_assoc _ _ _).symm).trans (h4 c x (a * y))⟩

omit [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N] in
private lemma zero_l (β : Sg he N) (y : A) : β.1 0 y = 0 := by
  have := β.2.1 0 0 y
  rw [add_zero] at this
  simpa using this

omit [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N] in
private lemma zero_r (β : Sg he N) (x : A) : β.1 x 0 = 0 := by
  have := β.2.2.1 x 0 0
  rw [add_zero] at this
  simpa using this

private instance instModL : Module A (Sg he N) where
  smul := smulL he N
  one_smul β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 (x * 1) y = β.1 x y
    rw [mul_one])
  mul_smul a a' β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 (x * (a * a')) y = β.1 (x * a * a') y
    rw [mul_assoc])
  smul_zero a := Subtype.ext (funext fun x => funext fun y => rfl)
  smul_add a β γ := Subtype.ext (funext fun x => funext fun y => rfl)
  add_smul a a' β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 (x * (a + a')) y = β.1 (x * a) y + β.1 (x * a') y
    rw [mul_add]; exact β.2.1 _ _ _)
  zero_smul β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 (x * 0) y = 0
    rw [mul_zero]; exact zero_l he N β y)

private instance instModR : Module Aᵐᵒᵖ (Sg he N) where
  smul a β := smulR he N a.unop β
  one_smul β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 x (1 * y) = β.1 x y
    rw [one_mul])
  mul_smul a a' β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 x ((a * a').unop * y) = β.1 x (a'.unop * (a.unop * y))
    rw [unop_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun x => funext fun y => rfl)
  smul_add a β γ := Subtype.ext (funext fun x => funext fun y => rfl)
  add_smul a a' β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 x ((a + a').unop * y) = β.1 x (a.unop * y) + β.1 x (a'.unop * y)
    rw [unop_add, add_mul]; exact β.2.2.1 _ _ _)
  zero_smul β := Subtype.ext (funext fun x => funext fun y => by
    show β.1 x ((0 : Aᵐᵒᵖ).unop * y) = 0
    rw [unop_zero, zero_mul]; exact zero_r he N β x)

private instance instComm : SMulCommClass A Aᵐᵒᵖ (Sg he N) where
  smul_comm _ _ _ := rfl

private lemma cor_add (x x' : A) : cor he (x + x') = cor he x + cor he x' := by
  apply Subtype.ext
  show e * (x + x') * e = e * x * e + e * x' * e
  rw [mul_add, add_mul]

private lemma cor_mul_left (c : he.Corner) (x : A) : cor he (c.1 * x) = c * cor he x := by
  obtain ⟨h1, h2⟩ := corner_eq he c
  apply Subtype.ext
  show e * (c.1 * x) * e = c.1 * (e * x * e)
  simp only [← mul_assoc, h1, h2]

private lemma cor_mul_right (c : he.Corner) (y : A) : cor he (y * c.1) = cor he y * c := by
  obtain ⟨h1, h2⟩ := corner_eq he c
  apply Subtype.ext
  show e * (y * c.1) * e = e * y * e * c.1
  simp only [mul_assoc, h1, h2]

private lemma cor_mul_e (x : A) : cor he (x * e) = cor he x := by
  apply Subtype.ext
  show e * (x * e) * e = e * x * e
  rw [mul_assoc, mul_assoc, he.eq, ← mul_assoc]

private lemma cor_e_mul (x : A) : cor he (e * x) = cor he x := by
  apply Subtype.ext
  show e * (e * x) * e = e * x * e
  rw [hee he]

private lemma cor_e : cor he e = 1 := by
  apply Subtype.ext
  show e * e * e = e
  rw [he.eq, he.eq]

private def emb (m : N) : Sg he N :=
  ⟨fun x y => cor he x • op (cor he y) • m, by
    refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun c x y => ?_, fun c x y => ?_⟩
    · beta_reduce; rw [cor_add, add_smul]
    · beta_reduce; rw [cor_add, op_add, add_smul, smul_add]
    · beta_reduce; rw [cor_mul_left, mul_smul]
    · beta_reduce; rw [cor_mul_right, op_mul, mul_smul]
      exact smul_comm _ _ _⟩

private lemma emb_mem (m : N) : emb he N m ∈ cornerSub e (Sg he N) := by
  refine mem_cs.2 ⟨?_, ?_⟩
  · apply Subtype.ext
    funext x y
    show cor he (x * e) • op (cor he y) • m = cor he x • op (cor he y) • m
    rw [cor_mul_e]
  · apply Subtype.ext
    funext x y
    show cor he x • op (cor he (e * y)) • m = cor he x • op (cor he y) • m
    rw [cor_e_mul]

omit [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N] in
private lemma recon (β : cornerSub e (Sg he N)) (x y : A) :
    cor he x • op (cor he y) • β.1.1 e e = β.1.1 x y := by
  obtain ⟨_, _, h3, h4⟩ := β.1.2
  have hL : ∀ X Y, β.1.1 (X * e) Y = β.1.1 X Y := fun X Y =>
    congrFun (congrFun (congrArg Subtype.val (mem_cs.1 β.2).1) X) Y
  have hR : ∀ X Y, β.1.1 X (e * Y) = β.1.1 X Y := fun X Y =>
    congrFun (congrFun (congrArg Subtype.val (mem_cs.1 β.2).2) X) Y
  have hL' : ∀ X Y, β.1.1 (e * X) Y = β.1.1 X Y := fun X Y =>
    (h3 1 X Y).trans (one_smul _ _)
  have hR' : ∀ X Y, β.1.1 X (Y * e) = β.1.1 X Y := fun X Y =>
    (h4 1 X Y).trans (by rw [op_one, one_smul])
  rw [← h4, ← h3]
  show β.1.1 (e * x * e * e) (e * (e * y * e)) = β.1.1 x y
  simp only [hL, hR, hL', hR']

private def psi : cornerSub e (Sg he N) ≃+ N where
  toFun β := β.1.1 e e
  invFun m := ⟨emb he N m, emb_mem he N m⟩
  left_inv β := by
    apply Subtype.ext
    apply Subtype.ext
    funext x y
    exact recon he N β x y
  right_inv m := by
    show cor he e • op (cor he e) • m = m
    rw [cor_e, op_one, one_smul, one_smul]
  map_add' _ _ := rfl

private lemma es :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module A W) (_ : Module Aᵐᵒᵖ W)
      (_ : SMulCommClass A Aᵐᵒᵖ W) (ψ : cornerSub e W ≃+ N),
      (∀ (c : he.Corner) (x y : cornerSub e W), (y : W) = c.1 • (x : W) → ψ y = c • ψ x) ∧
      (∀ (c : he.Corner) (x y : cornerSub e W),
        (y : W) = op c.1 • (x : W) → ψ y = op c • ψ x) := by
  refine ⟨Sg he N, inferInstance, instModL he N, instModR he N, instComm he N, psi he N,
    fun c x y hy => ?_, fun c x y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := corner_eq he c
    show y.1.1 e e = c • x.1.1 e e
    rw [hy]
    show x.1.1 (e * c.1) e = c • x.1.1 e e
    rw [← x.1.2.2.2.1 c e e, h1, h2]
  · obtain ⟨h1, h2⟩ := corner_eq he c
    show y.1.1 e e = op c • x.1.1 e e
    rw [hy]
    show x.1.1 e (c.1 * e) = op c • x.1.1 e e
    rw [← x.1.2.2.2.2 c e e, h1, h2]

end ES

end OMA.P255779

theorem OMA.solution : type_of% @OMA.S_mo_255779.main := by
  intro A _ e he hF
  obtain ⟨n, a, b, hab⟩ := OMA.P255779.one_mem_span e hF
  exact ⟨fun W W' _ _ _ _ _ _ _ _ φ hL hR => OMA.P255779.ff he a b hab φ hL hR,
    fun N _ _ _ _ => OMA.P255779.es he N⟩
