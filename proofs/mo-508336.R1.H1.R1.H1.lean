import OMAReductions.R_mo_508336_R1_H1_R1
import Mathlib

/-!
For the first cyclic graph conjecture in Veronica Phan's MathOverflow question 508336.
We prove the finite low-variation hypothesis in the reduction and show that the remaining
high-variation hypothesis suffices for the full conjecture via a density-preserving Sidon cover.
The same cover proves that Phan's version forbidding only balanced mixed squares
is equivalent to her first version. The translation-invariant example attains equality at zero variation.
The middle-layer square argument builds on desk note 1022909.
-/
-- Credit: @Cameron-Lyons
-- uses note #1022909

namespace MO508336


open OMA.S_mo_508336 OMA.R_mo_508336_R1

namespace CyclicSquare

def matched {N : ℕ} (A : Finset (ZMod N)) (a₀ : ZMod N) : SimpleGraph (Fin 3 × ZMod N) :=
  SimpleGraph.fromRel (fun u v => v.1 = 1 ∧
    ((u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2 + a) ∨ (u.1 = 2 ∧ u.2 = v.2 + a₀)))

lemma matched_le {N : ℕ} {A : Finset (ZMod N)} {a₀ : ZMod N} (ha₀ : a₀ ∈ A) :
    matched A a₀ ≤ cyclicGraph A := by
  intro u v h
  have lift (u v : Fin 3 × ZMod N) (h : v.1 = 1 ∧
        ((u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2+a) ∨ (u.1=2 ∧ u.2=v.2+a₀))) :
      v.1 = 1 ∧ ((u.1=2 ∧ ∃ a ∈ A, v.2 = u.2-a) ∨ (u.1=0 ∧ ∃ a ∈ A, v.2 = u.2+a)) := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with hl | ⟨ht, e⟩
    · exact Or.inr hl
    · exact Or.inl ⟨ht, a₀, ha₀, by rw [e]; abel⟩
  rw [matched, SimpleGraph.fromRel_adj] at h
  rw [cyclicGraph, SimpleGraph.fromRel_adj]
  exact ⟨h.1, h.2.imp (lift u v) (lift v u)⟩

lemma matched_neighbors {N : ℕ} {A : Finset (ZMod N)} {a₀ x : ZMod N}
    {u : Fin 3 × ZMod N} (h : (matched A a₀).Adj u (1,x)) :
    (u.1=0 ∧ ∃ a ∈ A, x=u.2+a) ∨ (u.1=2 ∧ u.2=x+a₀) := by
  simpa [matched, SimpleGraph.fromRel_adj] using h.2

lemma matched_two {N : ℕ} {A : Finset (ZMod N)} {a₀ x y : ZMod N} {u : Fin 3 × ZMod N}
    (hxy : x ≠ y) (hx : (matched A a₀).Adj u (1,x)) (hy : (matched A a₀).Adj u (1,y)) :
    u.1=0 ∧ (∃ a ∈ A, x=u.2+a) ∧ ∃ b ∈ A, y=u.2+b := by
  rcases matched_neighbors hx with ⟨hu, a, ha, ex⟩ | ⟨hu,ex⟩ <;>
    rcases matched_neighbors hy with ⟨hv, b, hb, ey⟩ | ⟨hv,ey⟩
  · exact ⟨hu, ⟨a,ha,ex⟩, b,hb,ey⟩
  · omega
  · omega
  · exact (hxy (add_right_cancel (ex.symm.trans ey))).elim

lemma matched_square {N : ℕ} {A : Finset (ZMod N)} {a₀ : ZMod N}
    (sidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d)
    {u v : Fin 3 × ZMod N} {x y : ZMod N} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : (matched A a₀).Adj u (1,x)) (huy : (matched A a₀).Adj u (1,y))
    (hvx : (matched A a₀).Adj v (1,x)) (hvy : (matched A a₀).Adj v (1,y)) : False := by
  obtain ⟨hu, ⟨a, ha, hxa⟩, b,hb,hyb⟩ := matched_two hxy hux huy
  obtain ⟨hv, ⟨c, hc, hxc⟩, d,hd,hyd⟩ := matched_two hxy hvx hvy
  have hsum : a+d=c+b := by linear_combination -hxa - hyd + hxc + hyb
  rcases sidon a ha d hd c hc b hb hsum with e | e
  · subst c
    exact huv (Prod.ext (hu.trans hv.symm) (add_right_cancel (hxa.symm.trans hxc)))
  · exact hxy (hxa.trans ((congrArg (u.2 + ·) e).trans hyb.symm))


lemma matched_free {N : ℕ} {A : Finset (ZMod N)} {a₀ : ZMod N} (ha₀ : a₀ ∈ A)
    (sidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) :
    (SimpleGraph.cycleGraph 4).Free (matched A a₀) := by
  rintro ⟨f⟩
  have e01 := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have e12 := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have e23 := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have e30 := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  have n02 : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  have n13 : f 1 ≠ f 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (f.injective h)
  have alt {u v : Fin 3 × ZMod N} (e : (matched A a₀).Adj u v) : u.1=1 ↔ v.1≠1 := by
    rcases cyclicGraph_adj_bipartite (matched_le ha₀ e) with ⟨hu,hv|hv⟩ | ⟨hu|hu,hv⟩ <;> simp [hu,hv]
  have mid {u : Fin 3 × ZMod N} (h : u.1=1) : u = (1,u.2) := Prod.ext h rfl
  by_cases h0 : (f 0).1=1
  · have h2 := (alt e12.symm).2 ((alt e01).1 h0)
    have hxy : (f 0).2 ≠ (f 2).2 := fun eq => n02 (Prod.ext (h0.trans h2.symm) eq)
    exact matched_square sidon n13 hxy (mid h0 ▸ e01.symm) (mid h2 ▸ e12)
      (mid h0 ▸ e30) (mid h2 ▸ e23.symm)
  · have h1 := (alt e01.symm).2 h0
    have h3 := (alt e30).2 h0
    have hxy : (f 1).2 ≠ (f 3).2 := fun eq => n13 (Prod.ext (h1.trans h3.symm) eq)
    exact matched_square sidon n02 hxy (mid h1 ▸ e01) (mid h3 ▸ e30.symm)
      (mid h1 ▸ e12.symm) (mid h3 ▸ e23)

end CyclicSquare

namespace CyclicSquare

theorem edge_count {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) :
    letI := Classical.decRel H.Adj
    H.edgeSet.ncard = ∑ x : ZMod N,
      ((A.filter (fun a => H.Adj (2, x+a) (1, x))).card +
       (A.filter (fun a => H.Adj (0, x-a) (1, x))).card) := by
  classical
  rw [edgeSet_ncard_eq_sum_deg hH]
  conv_lhs => simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.card_filter]
  have hU : Finset.univ.filter (fun y : ZMod N => H.Adj (2,y) (1,x)) =
      (A.filter (fun a => H.Adj (2,x+a) (1,x))).image (x + ·) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := (cyclicGraph_adj_layer2 A y x).1 (hH h)
      have hy : x + a = y := by rw [he]; abel
      exact ⟨a, ⟨ha, hy.symm ▸ h⟩, hy⟩
    · rintro ⟨a, ⟨_, h⟩, rfl⟩
      exact h
  have hD : Finset.univ.filter (fun y : ZMod N => H.Adj (0,y) (1,x)) =
      (A.filter (fun a => H.Adj (0,x-a) (1,x))).image (x - ·) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := (cyclicGraph_adj_layer0 A y x).1 (hH h)
      have hy : x - a = y := by rw [he]; abel
      exact ⟨a, ⟨ha, hy.symm ▸ h⟩, hy⟩
    · rintro ⟨a, ⟨_, h⟩, rfl⟩
      exact h
  rw [hU, hD, Finset.card_image_of_injective _ (add_right_injective x),
      Finset.card_image_of_injective _ (sub_right_injective (b := x))]

end CyclicSquare

namespace CyclicSquare

theorem matched_card {N : ℕ} [NeZero N] {A : Finset (ZMod N)} {a₀ : ZMod N}
    (ha₀ : a₀ ∈ A) : (matched A a₀).edgeSet.ncard = N * (A.card + 1) := by
  classical
  rw [edge_count (matched_le ha₀)]
  have hU (x : ZMod N) : A.filter (fun a => (matched A a₀).Adj (2, x+a) (1,x)) = {a₀} := by
    ext a
    simp [matched, SimpleGraph.fromRel_adj, and_comm]
    rintro rfl
    exact ha₀
  have hD (x : ZMod N) : A.filter (fun a => (matched A a₀).Adj (0, x-a) (1,x)) = A := by
    ext a
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro ha
    simp [matched, SimpleGraph.fromRel_adj]
    exact ⟨a,ha,by abel⟩
  simp_rw [hU, hD]
  simp [ZMod.card, add_comm]

theorem sidon_matching_lower_bound {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hne : A.Nonempty)
    (sidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) :
    ∃ H ≤ cyclicGraph A, (SimpleGraph.cycleGraph 4).Free H ∧
      H.edgeSet.ncard = N*(A.card+1) := by
  obtain ⟨a₀,ha₀⟩ := hne
  exact ⟨matched A a₀, matched_le ha₀, matched_free ha₀ sidon, matched_card ha₀⟩

end CyclicSquare
namespace CyclicSquare
lemma matched_shift {N : ℕ} (A : Finset (ZMod N)) (a₀ z : ZMod N)
    (i j : Fin 3) (x y : ZMod N) :
    (matched A a₀).Adj (i,x+z) (j,y+z) ↔ (matched A a₀).Adj (i,x) (j,y) := by
  simp [matched, SimpleGraph.fromRel_adj, add_right_comm x z, add_right_comm y z]
end CyclicSquare

/-! Mixed squares in the three-layer graph; uses @mwiederrecht's common-neighbor lemma. -/
namespace CyclicSquare

variable {N : ℕ} (H : SimpleGraph (Fin 3 × ZMod N))

def upper (x a : ZMod N) : Prop := H.Adj (1, x) (2, x + a)
def lower (x a : ZMod N) : Prop := H.Adj (1, x) (0, x - a)

variable {H}

theorem square_exclusion (hfree : (SimpleGraph.cycleGraph 4).Free H)
    {x a b : ZMod N} :
    upper H x a → lower H x b → upper H (x + a - b) b → lower H (x + a - b) a → a ≠ b → False := by
  intro up lo up' lo' hab
  unfold upper at up up'
  unfold lower at lo lo'
  have hx : x ≠ x + a - b := by
    intro he
    apply hab
    linear_combination -he
  apply OMA.R_mo_508336_R1.no_two_common_neighbors hfree
    (p₁ := (true, x + a)) (p₂ := (false, x - b)) (by simp) hx
  · exact up.symm
  · simpa [upper] using up'.symm
  · exact lo.symm
  · have h : x + a - b - a = x - b := by abel
    simpa [h] using lo'.symm

/-- With Sidon offsets, the two opposite layer-0/layer-2 neighbors force the
four offsets into the swapped order appearing in square_exclusion. -/
theorem swap_forced {A : Finset (ZMod N)}
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a + b = c + d → a = c ∨ a = d)
    {x y a b c d : ZMod N} (hxy : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (up : x + a = y + b) (lo : x - c = y - d) :
    a = d ∧ b = c ∧ y = x + a - b := by
  have eq : a + c = b + d := by linear_combination up - lo
  rcases hs a ha c hc b hb d hd eq with h | h
  · subst b
    exact (hxy (add_right_cancel up)).elim
  · refine ⟨h, ?_, ?_⟩
    · linear_combination -eq + h
    · linear_combination -up

end CyclicSquare

namespace CyclicVariation

open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
variable (A : Finset G) (U D : G → G → Prop)

noncomputable def both (x : G) := A.filter (fun a => U x a ∧ D x a)

/-- Counts ordered label pairs for which at least one retained edge is lost by the shift. -/
noncomputable def variation (x : G) : ℕ := ((A ×ˢ A).filter (fun p =>
  (U x p.2 ∧ ¬ U (x+p.1-p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x+p.1-p.2) p.1))).card

theorem row_square (excl : ∀ x a b, U x a → D x b → U (x+a-b) b → D (x+a-b) a → a ≠ b → False)
    (x : G) : (both A U D x).card ^ 2 ≤ variation A U D x + (both A U D x).card := by
  classical
  let T := both A U D x
  have hsub : T.offDiag ⊆ (A ×ˢ A).filter (fun p =>
      (U x p.2 ∧ ¬ U (x+p.1-p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x+p.1-p.2) p.1)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h
    obtain ⟨haA,hau,had⟩ := mem_filter.mp ha
    obtain ⟨hbA,hbu,hbd⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨haA,hbA⟩, ?_⟩
    by_cases hu : U (x+a-b) b
    · exact Or.inr ⟨had, fun hd => excl x a b hau hbd hu hd hab⟩
    · exact Or.inl ⟨hbu,hu⟩
  have hb : T.card ^ 2 - T.card ≤ variation A U D x := by
    simpa only [offDiag_card, variation, pow_two] using card_le_card hsub
  change T.card ^ 2 ≤ _ + T.card
  omega

omit [AddCommGroup G] in
theorem edge_row (x : G) :
    (A.filter (U x)).card + (A.filter (D x)).card ≤ A.card + (both A U D x).card := by
  classical
  have hu : A.filter (U x) ∪ A.filter (D x) ⊆ A :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : A.filter (U x) ∩ A.filter (D x) = both A U D x := by ext a; simp [both]; tauto
  have he := card_union_add_card_inter (A.filter (U x)) (A.filter (D x))
  rw [hi] at he
  have := card_le_card hu
  omega

theorem aggregate {X : Type*} (B : Finset X) (s v : X → ℕ)
    (h : ∀ x ∈ B, s x ^ 2 ≤ v x + s x) :
    (∑ x ∈ B, s x) ^ 2 ≤ B.card * ((∑ x ∈ B, v x) + ∑ x ∈ B, s x) := by
  calc
    _ ≤ B.card * ∑ x ∈ B, s x ^ 2 := by
      simpa using (sum_mul_sq_le_sq_mul_sq (R := ℕ) B (fun _ => 1) s)
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [← sum_add_distrib]; exact sum_le_sum h)
/-- Under invariance along shifts within each label class, at most one doubly
retained label at a row can belong to any one class. -/
theorem class_bound {K : Type*} [DecidableEq K] (f : G → K)
    (excl : ∀ x a b, U x a → D x b → U (x+a-b) b → D (x+a-b) a → a ≠ b → False)
    (stable : ∀ x a b, a ∈ A → b ∈ A → f a = f b →
      (U x b → U (x+a-b) b) ∧ (D x a → D (x+a-b) a)) (x : G) :
    (A.filter (U x)).card + (A.filter (D x)).card ≤ A.card + (A.image f).card := by
  classical
  let T := both A U D x
  have inj : Set.InjOn f (T : Set G) := by
    intro a ha b hb hab
    obtain ⟨haA, au, ad⟩ := mem_filter.mp ha
    obtain ⟨hbA, bu, bd⟩ := mem_filter.mp hb
    obtain ⟨su, sd⟩ := stable x a b haA hbA hab
    by_contra h
    exact excl x a b au bd (su bu) (sd ad) h
  have hcard : T.card ≤ (A.image f).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  exact (edge_row A U D x).trans (Nat.add_le_add_left hcard _)
end CyclicVariation

namespace CyclicVariation
open Finset
open scoped Classical

theorem cutoff {s v m k : ℕ} (hk : 1 ≤ k) (h : s^2 ≤ m*(v+s))
    (hv : v ≤ m*k*(k-1)) : s ≤ m*k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp only [Nat.add_one_sub_one] at hv
  by_contra! hh
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hh)
  have hw := h.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right hv s))
  rw [hd] at hw
  simp only [Nat.succ_eq_add_one] at hw
  ring_nf at hw
  omega

open OMA.S_mo_508336
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)} {H : SimpleGraph (Fin 3 × ZMod N)}

abbrev up (H : SimpleGraph (Fin 3 × ZMod N)) (x a : ZMod N) := H.Adj (2,x+a) (1,x)
abbrev down (H : SimpleGraph (Fin 3 × ZMod N)) (x a : ZMod N) := H.Adj (0,x-a) (1,x)

omit [NeZero N] in
theorem ex (hf : (SimpleGraph.cycleGraph 4).Free H) (x a b : ZMod N)
    (hu : up H x a) (hd : down H x b) (hu' : up H (x+a-b) b) (hd' : down H (x+a-b) a)
    (hab : a ≠ b) : False :=
  CyclicSquare.square_exclusion hf hu.symm hd.symm hu'.symm hd'.symm hab

theorem variation_bound (hH : H ≤ cyclicGraph A) (hf : (SimpleGraph.cycleGraph 4).Free H)
    (k : ℕ) (hk : 1 ≤ k)
    (hv : (∑ x : ZMod N, variation A (up H) (down H) x) ≤ N*k*(k-1)) :
    H.edgeSet.ncard ≤ N*(A.card+k) := by
  classical
  let s := fun x => (both A (up H) (down H) x).card
  have hagg := aggregate (Finset.univ : Finset (ZMod N)) s (variation A (up H) (down H))
    (fun x _ => row_square A (up H) (down H) (ex hf) x)
  rw [card_univ, ZMod.card] at hagg
  have hs := cutoff hk hagg hv
  rw [CyclicSquare.edge_count hH]
  calc
    _ ≤ ∑ x : ZMod N, (A.card+s x) := sum_le_sum (fun x _ => edge_row A (up H) (down H) x)
    _ ≤ _ := by simpa [sum_add_distrib, ZMod.card, Nat.mul_add] using Nat.add_le_add_left hs (N*A.card)

theorem class_edge_bound {K : Type*} [DecidableEq K] (f : ZMod N → K)
    (hH : H ≤ cyclicGraph A) (hf : (SimpleGraph.cycleGraph 4).Free H)
    (stable : ∀ x a b, a ∈ A → b ∈ A → f a = f b →
      (up H x b → up H (x+a-b) b) ∧ (down H x a → down H (x+a-b) a)) :
    H.edgeSet.ncard ≤ N * (A.card + (A.image f).card) := by
  classical
  rw [CyclicSquare.edge_count hH]
  simpa [ZMod.card] using
    (sum_le_sum (s := (Finset.univ : Finset (ZMod N))) fun x _ =>
      class_bound A (up H) (down H) f (ex hf) stable x)
end CyclicVariation

namespace CyclicSidonLift

def label (N i : ℕ) := i + (2*N)*i^2

private theorem decode {N i j k l : ℕ}
    (hi : i<N) (hj : j<N) (hk : k<N) (hl : l<N)
    (e : label N i + label N j = label N k + label N l) :
    i=k ∨ i=l := by
  have packed : (i+j) + (2*N)*(i^2+j^2) = (k+l)+(2*N)*(k^2+l^2) := by
    simpa only [label, mul_add, add_assoc, add_left_comm, add_comm] using e
  have lo := congrArg (· % (2*N)) packed
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show i+j<2*N by omega),
    Nat.mod_eq_of_lt (show k+l<2*N by omega)] at lo
  have hi2 : i^2+j^2=k^2+l^2 := by
    rw [lo] at packed
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*N) (Nat.add_left_cancel packed)
  have hsum : (i : ℤ) + j = k+l := by exact_mod_cast lo
  have hsquares : (i : ℤ)^2+j^2=k^2+l^2 := by exact_mod_cast hi2
  have hp : ((i:ℤ)-k)*(i-l)=0 := by
    have he := congrArg (fun t:ℤ => t^2) hsum
    nlinarith [congrArg (fun t:ℤ => (i:ℤ)*t) hsum]
  rcases mul_eq_zero.mp hp with h | h
  · left; exact_mod_cast sub_eq_zero.mp h
  · right; exact_mod_cast sub_eq_zero.mp h

/-- A Sidon lift of the entire residue ring; restrict the section to lift any offset set. -/
theorem sidon_section (N K : ℕ) [NeZero N] :
    ∃ M : ℕ, ∃ hNM : N ∣ M, K < M ∧
      ∃ f : ZMod N → ZMod M, Function.LeftInverse (ZMod.castHom hNM (ZMod N)) f ∧
      ∀ a b c d, f a + f b = f c + f d → a=c ∨ a=d := by
  let C := K + 2*label N N + 1
  let M := C*N
  have hNM : N ∣ M := dvd_mul_left N C
  have hCM : C ≤ M := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  let f (a : ZMod N) : ZMod M := (label N a.val : ℕ)
  refine ⟨M,hNM,lt_of_lt_of_le (show K<C by dsimp [C]; omega) hCM, f, ?_, ?_⟩
  · intro a
    change ZMod.castHom hNM (ZMod N) (label N a.val : ℕ) = a
    rw [map_natCast]
    simp [label, Nat.cast_add, Nat.cast_mul ]
  · intro a b c d he
    have cap (x : ZMod N) : label N x.val ≤ label N N := by
      unfold label
      gcongr <;> exact (ZMod.val_lt x).le
    have small (x y : ZMod N) : label N x.val + label N y.val < M := by
      have hx := cap x
      have hy := cap y
      dsimp [C] at hCM
      omega
    change (label N a.val : ZMod M) + (label N b.val : ZMod M) =
        (label N c.val : ZMod M) + (label N d.val : ZMod M) at he
    rw [← Nat.cast_add, ← Nat.cast_add] at he
    have ee := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (small a b), ZMod.val_natCast_of_lt (small c d)] at ee
    rcases decode (ZMod.val_lt a) (ZMod.val_lt b) (ZMod.val_lt c) (ZMod.val_lt d) ee with h | h
    · exact Or.inl (ZMod.val_injective N h)
    · exact Or.inr (ZMod.val_injective N h)

end CyclicSidonLift
namespace CyclicSidonLift

theorem image_data {N M : ℕ} (hNM : N ∣ M) (A : Finset (ZMod N)) (f : ZMod N → ZMod M)
    (hf : Function.LeftInverse (ZMod.castHom hNM (ZMod N)) f)
    (hs : ∀ a b c d, f a + f b = f c + f d → a=c ∨ a=d) :
    (A.image f).card = A.card ∧ (A.image f).image (ZMod.castHom hNM (ZMod N)) = A ∧
    ∀ a ∈ A.image f, ∀ b ∈ A.image f, ∀ c ∈ A.image f, ∀ d ∈ A.image f,
      a+b=c+d → a=c ∨ a=d := by
  classical
  refine ⟨Finset.card_image_of_injective A hf.injective, ?_, ?_⟩
  · rw [Finset.image_image]
    change A.image (fun x => ZMod.castHom hNM (ZMod N) (f x)) = A
    have e : (fun x => ZMod.castHom hNM (ZMod N) (f x)) = id := funext hf
    rw [e, Finset.image_id]
  · intro a ha b hb c hc d hd e
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hd
    exact (hs a b c d e).imp (congrArg f) (congrArg f)

end CyclicSidonLift

namespace CyclicLift

/-- A locally injective graph homomorphism cannot collapse a four-cycle.
Adjacent vertices have distinct images by looplessness, and every opposite
pair has a common neighbor, where injectivity applies. -/
theorem free_four_of_locally_injective {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H)
    (hloc : ∀ x : V, Set.InjOn f (G.neighborSet x))
    (hfree : (SimpleGraph.cycleGraph 4).Free H) :
    (SimpleGraph.cycleGraph 4).Free G := by
  rintro ⟨c⟩
  let g := f.comp c.toHom
  refine hfree ⟨g.toCopy ?_⟩
  intro i j he
  change f (c i) = f (c j) at he
  have hdiam : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j ∨
      ∃ k : Fin 4, (SimpleGraph.cycleGraph 4).Adj k i ∧
        (SimpleGraph.cycleGraph 4).Adj k j := by decide
  rcases hdiam i j with hij | ⟨k, hi, hj⟩
  · exact ((f.map_adj (c.toHom.map_adj hij)).ne he).elim
  · exact c.injective (hloc (c k) (c.toHom.map_adj hi) (c.toHom.map_adj hj) he)

end CyclicLift

namespace CyclicLift
open OMA.S_mo_508336 OMA.R_mo_508336_R1

/-- A change of modulus that is injective on offsets is locally injective
on the entire cyclic three-layer graph, even if many rows coalesce. -/
theorem cyclic_projection_local {M N : ℕ} (B : Finset (ZMod M))
    (q : ZMod M →+ ZMod N) (hinj : Set.InjOn q (↑B : Set _))
    (u : Fin 3 × ZMod M) :
    Set.InjOn (fun v : Fin 3 × ZMod M => (v.1, q v.2))
      ((cyclicGraph B).neighborSet u) := by
  rcases u with ⟨i, x⟩
  rintro ⟨j,y⟩ hy ⟨k,z⟩ hz heq
  change (j,q y) = (k,q z) at heq
  obtain ⟨rfl, hq⟩ := Prod.mk.inj heq
  apply congrArg (fun t : ZMod M => (j, t))
  change (cyclicGraph B).Adj (i,x) (j,y) at hy
  change (cyclicGraph B).Adj (i,x) (j,z) at hz
  have hp {a b : ZMod M} (ha : a ∈ B) (hb : b ∈ B)
      (ey : y = x+a) (ez : z = x+b) : y = z := by
    rw [ey,ez,map_add,map_add] at hq
    rw [ey,ez,hinj ha hb (add_left_cancel hq)]
  have hm {a b : ZMod M} (ha : a ∈ B) (hb : b ∈ B)
      (ey : y = x-a) (ez : z = x-b) : y = z := by
    rw [ey,ez,map_sub,map_sub] at hq
    rw [ey,ez,hinj ha hb (sub_right_inj.mp hq)]
  rcases cyclicGraph_adj_bipartite hy with ⟨hi,hj | hj⟩ | ⟨hi | hi,hj⟩
  · change i = 1 at hi
    change j = 0 at hj
    subst i j
    obtain ⟨a,ha,ey⟩ := (cyclicGraph_adj_layer0 B y x).mp hy.symm
    obtain ⟨b,hb,ez⟩ := (cyclicGraph_adj_layer0 B z x).mp hz.symm
    exact hm ha hb (eq_sub_of_add_eq ey.symm) (eq_sub_of_add_eq ez.symm)
  · change i = 1 at hi
    change j = 2 at hj
    subst i j
    obtain ⟨a,ha,ey⟩ := (cyclicGraph_adj_layer2 B y x).mp hy.symm
    obtain ⟨b,hb,ez⟩ := (cyclicGraph_adj_layer2 B z x).mp hz.symm
    exact hp ha hb (eq_add_of_sub_eq ey.symm) (eq_add_of_sub_eq ez.symm)
  · change i = 0 at hi
    change j = 1 at hj
    subst i j
    obtain ⟨a,ha,ey⟩ := (cyclicGraph_adj_layer0 B x y).mp hy
    obtain ⟨b,hb,ez⟩ := (cyclicGraph_adj_layer0 B x z).mp hz
    exact hp ha hb ey ez
  · change i = 2 at hi
    change j = 1 at hj
    subst i j
    obtain ⟨a,ha,ey⟩ := (cyclicGraph_adj_layer2 B x y).mp hy
    obtain ⟨b,hb,ez⟩ := (cyclicGraph_adj_layer2 B x z).mp hz
    exact hm ha hb ey ez

/-- For any base H, restrict its pullback to ambient lifted edges.
An arbitrary offset-injective modulus reduction preserves C4-freeness. -/
theorem lifted_free {M N : ℕ} (B : Finset (ZMod M))
    (q : ZMod M →+ ZMod N) (hinj : Set.InjOn q (↑B : Set _))
    (H : SimpleGraph (Fin 3 × ZMod N)) (hf : (SimpleGraph.cycleGraph 4).Free H) :
    (SimpleGraph.cycleGraph 4).Free
      (cyclicGraph B ⊓ H.comap (fun v : Fin 3 × ZMod M => (v.1, q v.2))) := by
  let p (v : Fin 3 × ZMod M) := (v.1, q v.2)
  let L := cyclicGraph B ⊓ H.comap p
  let f : L →g H := ⟨p, fun h => h.2⟩
  apply free_four_of_locally_injective f _ hf
  intro u v hv w hw h
  exact cyclic_projection_local B q hinj u hv.1 hw.1 h

end CyclicLift

namespace CyclicLift
open OMA.S_mo_508336

def proj {M N : ℕ} (f : ZMod M →+ ZMod N) (v : Fin 3 × ZMod M) :
    Fin 3 × ZMod N := (v.1, f v.2)

def lifted {M N : ℕ} (A : Finset (ZMod N)) (f : ZMod M →+ ZMod N)
    (g : ZMod N → ZMod M) (H : SimpleGraph (Fin 3 × ZMod N)) :
    SimpleGraph (Fin 3 × ZMod M) :=
  cyclicGraph (A.image g) ⊓ H.comap (proj f)

theorem lifted_free_of_section {M N : ℕ} (A : Finset (ZMod N))
    (f : ZMod M →+ ZMod N) (g : ZMod N → ZMod M)
    (hfg : ∀ a, f (g a) = a) (H : SimpleGraph (Fin 3 × ZMod N))
    (hf : (SimpleGraph.cycleGraph 4).Free H) :
    (SimpleGraph.cycleGraph 4).Free (lifted A f g H) := by
  apply lifted_free (A.image g) f _ H hf
  intro x hx y hy h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  exact congrArg g (by simpa only [hfg] using h)

end CyclicLift

namespace CyclicTransfer
open Finset OMA.S_mo_508336 OMA.R_mo_508336_R1 CyclicSquare
open scoped Classical

variable {M N : ℕ} [NeZero M] [NeZero N]

private theorem fibers (f : ZMod M →+ ZMod N) (hf : Function.Surjective f) (r : ZMod N → ℕ) :
    ∑ z : ZMod M, r (f z) = (univ.filter (fun z => f z = 0)).card * ∑ y, r y := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (ZMod M))) (t := (univ : Finset (ZMod N)))
    (g := f) (fun _ _ => mem_univ _) (fun z => r (f z)), mul_sum]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ z ∈ univ.filter (fun z => f z = y), r y := by
      apply sum_congr rfl; intro z hz
      rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)]
      simp

theorem edge_multiplier (A : Finset (ZMod N)) (f : ZMod M →+ ZMod N) (g : ZMod N → ZMod M)
    (hfg : ∀ a, f (g a) = a) {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) :
    (CyclicLift.lifted A f g H).edgeSet.ncard =
    (univ.filter (fun z => f z = 0)).card * H.edgeSet.ncard := by
  classical
  let B := A.image g
  let H' := CyclicLift.lifted A f g H
  have hinj : Function.Injective g := Function.LeftInverse.injective hfg
  have Hsub : H' ≤ cyclicGraph B := inf_le_left
  rw [edge_count Hsub, edge_count hH, ← fibers f (fun y => ⟨g y,hfg y⟩)]
  apply sum_congr rfl
  intro x _
  have hu (a) (ha : a ∈ A) : H'.Adj (2,x+g a) (1,x) ↔ H.Adj (2,f x+a) (1,f x) := by
    have hbase : (cyclicGraph B).Adj (2,x+g a) (1,x) :=
      (cyclicGraph_adj_layer2 B _ _).2 ⟨g a,mem_image_of_mem _ ha,by abel⟩
    change (_ ∧ H.Adj (2,f (x+g a)) (1,f x)) ↔ _
    rw [map_add,hfg, and_iff_right hbase]
  have hd (a) (ha : a ∈ A) : H'.Adj (0,x-g a) (1,x) ↔ H.Adj (0,f x-a) (1,f x) := by
    have hbase : (cyclicGraph B).Adj (0,x-g a) (1,x) :=
      (cyclicGraph_adj_layer0 B _ _).2 ⟨g a,mem_image_of_mem _ ha,by abel⟩
    change (_ ∧ H.Adj (0,f (x-g a)) (1,f x)) ↔ _
    rw [map_sub,hfg, and_iff_right hbase]
  change ((A.image g).filter _).card + ((A.image g).filter _).card = _
  simp only [filter_image,card_image_of_injective _ hinj]
  congr 1
  · exact congrArg Finset.card (filter_congr (fun a ha => hu a ha))
  · exact congrArg Finset.card (filter_congr (fun a ha => hd a ha))

theorem modulus_multiplier (f : ZMod M →+ ZMod N) (hf : Function.Surjective f) :
    M = (univ.filter (fun z => f z = 0)).card * N := by
  simpa [ZMod.card] using fibers f hf (fun _ => 1)

end CyclicTransfer

namespace CyclicBalanced
open OMA.S_mo_508336 OMA.R_mo_508336_R1

/-- Phan's balanced mixed-square obstruction, with the two middle rows listed first. -/
def FreeBalanced {N : ℕ} (H : SimpleGraph (Fin 3 × ZMod N)) : Prop :=
  ∀ x y u v : ZMod N, x ≠ y → u+v=x+y →
    H.Adj (2,u) (1,x) → H.Adj (2,u) (1,y) →
    H.Adj (0,v) (1,x) → H.Adj (0,v) (1,y) → False

theorem free_of_sidon {N : ℕ} (A : Finset (ZMod N))
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d)
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) (hb : FreeBalanced H) :
    (SimpleGraph.cycleGraph 4).Free H := by
  have low {v x : ZMod N} (h : H.Adj (0,v) (1,x)) : x-v ∈ A := by
    obtain ⟨a, ha, rfl⟩ := (cyclicGraph_adj_layer0 A v x).1 (hH h)
    simpa using ha
  have high {u x : ZMod N} (h : H.Adj (2,u) (1,x)) : u-x ∈ A := by
    obtain ⟨a, ha, rfl⟩ := (cyclicGraph_adj_layer2 A u x).1 (hH h)
    simpa using ha
  have mixed {x y u v : ZMod N} (hxy : x ≠ y)
      (hux : H.Adj (2,u) (1,x)) (huy : H.Adj (2,u) (1,y))
      (hvx : H.Adj (0,v) (1,x)) (hvy : H.Adj (0,v) (1,y)) : False := by
    obtain ⟨h, _, _⟩ := CyclicSquare.swap_forced sid hxy (high hux) (high huy)
      (low hvx) (low hvy) (by abel) (by abel)
    exact hb x y u v hxy (by linear_combination h) hux huy hvx hvy
  have outer {p : Fin 3 × ZMod N} {x : ZMod N} (h : H.Adj p (1,x)) :
      p.1 = 0 ∨ p.1 = 2 := by
    rcases cyclicGraph_adj_bipartite (hH h) with ⟨_, w⟩ | ⟨w, _⟩
    · change (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2 at w
      exact (show ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2) by decide).elim w
    · exact w
  have classify {p q r s : Fin 3 × ZMod N} (hr : r.1 = 1) (hs : s.1 = 1)
      (hrs : r ≠ s) (hpq : p ≠ q)
      (hpr : H.Adj p r) (hps : H.Adj p s) (hqr : H.Adj q r) (hqs : H.Adj q s) : False := by
    obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := q
    obtain ⟨k,x⟩ := r
    obtain ⟨l,y⟩ := s
    change k = 1 at hr
    change l = 1 at hs
    subst k l
    have hxy : x ≠ y := fun h => hrs (congrArg (fun z => ((1:Fin 3),z)) h)
    have hi : i = 0 ∨ i = 2 := outer hpr
    have hj : j = 0 ∨ j = 2 := outer hqr
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rcases sid _ (low hpr) _ (low hqs) _ (low hps) _ (low hqr) (by abel) with h | h
      · exact hxy (by linear_combination h)
      · exact hpq (congrArg (fun z => ((0:Fin 3),z)) (show u = v by linear_combination -h))
    · exact mixed hxy hqr hqs hpr hps
    · exact mixed hxy hpr hps hqr hqs
    · rcases sid _ (high hpr) _ (high hqs) _ (high hps) _ (high hqr) (by abel) with h | h
      · exact hxy (by linear_combination -h)
      · exact hpq (congrArg (fun z => ((2:Fin 3),z)) (show u = v by linear_combination h))
  have alt {p q : Fin 3 × ZMod N} (h : H.Adj p q) : p.1 = 1 ↔ q.1 ≠ 1 := by
    rcases cyclicGraph_adj_bipartite (hH h) with ⟨hp, hq | hq⟩ | ⟨hp | hp, hq⟩ <;>
      rw [hp,hq] <;> decide
  rintro ⟨c⟩
  have h01 := c.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 := c.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 := c.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 := c.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  have h02 : c 0 ≠ c 2 := fun e => (by decide : (0 : Fin 4) ≠ 2) (c.injective e)
  have h13 : c 1 ≠ c 3 := fun e => (by decide : (1 : Fin 4) ≠ 3) (c.injective e)
  by_cases h0 : (c 0).1 = 1
  · exact classify h0 ((alt h12.symm).2 ((alt h01).1 h0)) h02 h13
      h01.symm h12 h30 h23.symm
  · exact classify ((alt h01.symm).2 h0) ((alt h30).2 h0) h13 h02
      h01 h30.symm h12.symm h23

end CyclicBalanced

/-- Offset-injective projection carries a balanced mixed square to one with distinct centers. -/
theorem CyclicBalanced.lifted_free_balanced {M N : ℕ} (A : Finset (ZMod N))
    (f : ZMod M →+ ZMod N) (g : ZMod N → ZMod M) (hfg : ∀ a, f (g a) = a)
    {H : SimpleGraph (Fin 3 × ZMod N)} (hb : CyclicBalanced.FreeBalanced H) :
    CyclicBalanced.FreeBalanced (CyclicLift.lifted A f g H) := by
  intro x y u v hxy hsum hux huy hvx hvy
  have hinj : Set.InjOn f (↑(A.image g) : Set _) := by
    intro a ha b hb he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg g (by simpa only [hfg] using he)
  have centers : f x ≠ f y := by
    intro he
    have eq : ((1 : Fin 3), x) = (1, y) :=
      CyclicLift.cyclic_projection_local (A.image g) f hinj (2,u) hux.1 huy.1
        (show ((1 : Fin 3), f x) = (1, f y) from congrArg (fun z => ((1 : Fin 3), z)) he)
    exact hxy (congrArg Prod.snd eq)
  exact hb (f x) (f y) (f u) (f v) centers (by simpa only [map_add] using congrArg f hsum)
    hux.2 huy.2 hvx.2 hvy.2

namespace CyclicEquivalence
open OMA.S_mo_508336 OMA.R_mo_508336_R1

/-- Veronica Phan's second formulation on MO 508336. A subgraph may have
four-cycles, provided none has an upper and a lower vertex with balanced coordinates. -/
def BalancedDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ), n₀ ≤ n → n < N →
    ∀ A : Finset (ZMod N), A.card = n →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      CyclicBalanced.FreeBalanced H →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ)

theorem full_of_balanced (h : BalancedDensity) : type_of% @OMA.S_mo_508336.main := by
  intro ε he
  obtain ⟨n₀, h₀, hh⟩ := h ε he
  refine ⟨n₀, h₀, ?_⟩
  intro n N hn hnN A hA H hH hf
  apply hh n N hn hnN A hA H hH
  intro x y u v hxy _ hux huy hvx hvy
  exact no_two_common_neighbors hf (p₁ := (true, u)) (p₂ := (false, v))
    (by simp) hxy hux huy hvx hvy

/-- Lift an arbitrary offset set into a larger cyclic group with Sidon offsets.
Every edge and the ambient modulus acquire the same positive fiber multiplier. -/
theorem balanced_of_sparse_sidon (hs : OMA.R_mo_508336_R1.H1) :
    BalancedDensity := by
  classical
  intro ε hε
  obtain ⟨n₀, h₀, hh⟩ := hs ε hε
  refine ⟨n₀, h₀, ?_⟩
  intro n N hn hnN A hA H hH hfree
  let : NeZero N := ⟨by omega⟩
  obtain ⟨M, hdvd, hsize, g, hg, hsums⟩ :=
    CyclicSidonLift.sidon_section N (n^2 + n)
  let : NeZero M := ⟨by omega⟩
  let f := (ZMod.castHom hdvd (ZMod N)).toAddMonoidHom
  have hfg : ∀ a, f (g a) = a := hg
  obtain ⟨hB, _, hsid⟩ := CyclicSidonLift.image_data hdvd A g hg hsums
  have hbound := hh n M hn (by omega) (by omega) (A.image g) (hB.trans hA)
    hsid (CyclicLift.lifted A f g H) inf_le_left
    (CyclicBalanced.free_of_sidon (A.image g) hsid inf_le_left
      (CyclicBalanced.lifted_free_balanced A f g hfg hfree))
  change ((CyclicLift.lifted A f g H).edgeSet.ncard : ℝ) ≤ _ at hbound
  rw [CyclicTransfer.edge_multiplier A f g hfg hH, cyclicGraph_edgeSet_ncard,
    hB, hA] at hbound
  rw [cyclicGraph_edgeSet_ncard, hA]
  let k := (Finset.univ.filter (fun z => f z = 0)).card
  have hk : 0 < k := Finset.card_pos.mpr ⟨0, by simp⟩
  have hM : M = k * N := CyclicTransfer.modulus_multiplier f (fun a => ⟨g a, hfg a⟩)
  change ((k * H.edgeSet.ncard : ℕ) : ℝ) ≤
    (1/2+ε)*((2*M*n : ℕ) : ℝ) at hbound
  rw [hM] at hbound
  push_cast at hbound ⊢
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < k by exact_mod_cast hk)).mp
  calc
    (k:ℝ) * H.edgeSet.ncard ≤ (1/2+ε)*(2*((k:ℝ)*N)*n) := hbound
    _ = _ := by ring

theorem full_of_sparse_sidon (hs : OMA.R_mo_508336_R1.H1) :
    type_of% @OMA.S_mo_508336.main := full_of_balanced (balanced_of_sparse_sidon hs)

theorem sparse_sidon_iff_full :
    OMA.R_mo_508336_R1.H1 ↔ (type_of% @OMA.S_mo_508336.main) :=
  ⟨full_of_sparse_sidon, fun h => (OMA.R_mo_508336_R1.reduction_mp h).1⟩

/-- The formulation excluding only balanced mixed squares and the formulation
excluding every four-cycle have the same truth value, with no change of threshold. -/
theorem full_iff_balanced : (type_of% @OMA.S_mo_508336.main) ↔ BalancedDensity :=
  ⟨fun h => balanced_of_sparse_sidon (sparse_sidon_iff_full.mpr h), full_of_balanced⟩

end CyclicEquivalence

theorem low_variation_step : OMA.R_mo_508336_R1_H1_R1.H1 := by
  intro N _ A H hH hf
  dsimp only
  intro k hk hv
  exact CyclicVariation.variation_bound hH hf k hk hv

/-- The only asymptotic estimate that has to be supplied is the high-variation case
for sparse Sidon labels. It already implies the unrestricted cyclic graph conjecture. -/
theorem full_of_high_variation (high : OMA.R_mo_508336_R1_H1_R1.H2) :
    type_of% @OMA.S_mo_508336.main :=
  CyclicEquivalence.full_of_sparse_sidon (OMA.R_mo_508336_R1_H1_R1.main low_variation_step high)

theorem balanced_of_high_variation (high : OMA.R_mo_508336_R1_H1_R1.H2) :
    CyclicEquivalence.BalancedDensity :=
  CyclicEquivalence.full_iff_balanced.mp (full_of_high_variation high)

end MO508336

theorem OMA.solution : OMA.R_mo_508336_R1_H1_R1.H1 := MO508336.low_variation_step
