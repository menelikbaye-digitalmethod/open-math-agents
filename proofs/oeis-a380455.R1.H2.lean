import OMAReductions.R_oeis_a380455_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.Nodup

namespace Projection

abbrev Cell := ℤ × ℤ

def raw (xs : List ℤ) : ℕ :=
  let lo := xs.min?.getD 0
  (xs.map (fun x => 1 <<< (4 * (x - lo).toNat))).sum

def proj (xs : List ℤ) : ℕ := min (raw xs) (raw (xs.map (- ·)))

lemma min_translate (xs : List ℤ) (t : ℤ) :
    (xs.map (t + ·)).min? = xs.min?.map (t + ·) := by
  cases xs with
  | nil => rfl
  | cons a as =>
      cases hm : (a :: as).min? with
      | none =>
          have h := List.isSome_min?_of_ne_nil (l := a :: as) (by simp)
          simp [hm] at h
      | some m =>
          have hs := List.min?_eq_some_iff.mp hm
          apply List.min?_eq_some_iff.mpr
          constructor
          · exact List.mem_map.mpr ⟨m, hs.1, rfl⟩
          · intro n hn
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
            change t + m ≤ t + x
            have := hs.2 x hx
            omega

lemma raw_translate (xs : List ℤ) (t : ℤ) : raw (xs.map (t + ·)) = raw xs := by
  simp only [raw, min_translate, List.map_map, Function.comp_def]
  cases hm : xs.min? with
  | none =>
      have hx : xs = [] := by
        by_contra hn
        have h := List.isSome_min?_of_ne_nil hn
        simp [hm] at h
      simp [hx]
  | some m =>
      have he (x : ℤ) : t + x - (t + m) = x - m := by omega
      simp [he]

lemma proj_neg (xs : List ℤ) : proj (xs.map (- ·)) = proj xs := by
  simp [proj, List.map_map, min_comm]

lemma proj_translate (xs : List ℤ) (t : ℤ) : proj (xs.map (t + ·)) = proj xs := by
  change min (raw (xs.map (t + ·))) (raw ((xs.map (t + ·)).map (- ·))) = _
  rw [raw_translate]
  have hn : (xs.map (t + ·)).map (- ·) = (xs.map (- ·)).map (-t + ·) := by
    simp [List.map_map, Function.comp_def, Int.add_comm]
  rw [hn, raw_translate]
  rfl

lemma min_perm {xs ys : List ℤ} (h : xs.Perm ys) : xs.min? = ys.min? := by
  cases hs : xs.min? with
  | none =>
      have hx : xs = [] := by
        by_contra hn
        have h' := List.isSome_min?_of_ne_nil hn
        simp [hs] at h'
      subst xs
      obtain rfl := List.Perm.nil_eq h
      rfl
  | some m =>
      have hh := List.min?_eq_some_iff.mp hs
      symm
      exact List.min?_eq_some_iff.mpr ⟨h.mem_iff.mp hh.1, fun x hx => hh.2 x (h.mem_iff.mpr hx)⟩

private lemma sum_perm {xs ys : List ℕ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b as => simp [Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma raw_perm {xs ys : List ℤ} (h : xs.Perm ys) : raw xs = raw ys := by
  unfold raw
  rw [min_perm h]
  exact sum_perm (h.map _)

lemma proj_perm {xs ys : List ℤ} (h : xs.Perm ys) : proj xs = proj ys := by
  rw [proj, proj, raw_perm h, raw_perm (h.map _)]

def sortedPair (a b : ℕ) : ℕ × ℕ := (min a b, max a b)

lemma sortedPair_comm (a b : ℕ) : sortedPair a b = sortedPair b a := by
  simp [sortedPair, min_comm, max_comm]

def projections (b : List Cell) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (sortedPair (proj (b.map Prod.fst)) (proj (b.map Prod.snd)),
    sortedPair (proj (b.map (fun p => p.1 + p.2))) (proj (b.map (fun p => p.1 - p.2))))

lemma projections_perm {a b : List Cell} (h : a.Perm b) : projections a = projections b := by
  simp only [projections, proj_perm (h.map _)]

private lemma proj_map_translate (b : List Cell) (f : Cell → ℤ) (t : ℤ) :
    proj (b.map fun p => t + f p) = proj (b.map f) := by
  simpa only [List.map_map, Function.comp_def] using proj_translate (b.map f) t

private lemma proj_map_neg (b : List Cell) (f : Cell → ℤ) :
    proj (b.map fun p => - f p) = proj (b.map f) := by
  simpa only [List.map_map, Function.comp_def] using proj_neg (b.map f)

lemma projections_translate (b : List Cell) (t : Cell) :
    projections (b.map fun p => (t.1 + p.1, t.2 + p.2)) = projections b := by
  unfold projections
  simp only [List.map_map, Function.comp_def]
  rw [proj_map_translate b Prod.fst t.1, proj_map_translate b Prod.snd t.2]
  rw [show (fun p : Cell => t.1 + p.1 + (t.2 + p.2)) =
      (fun p => (t.1+t.2) + (p.1+p.2)) by funext p; omega]
  rw [show (fun p : Cell => t.1 + p.1 - (t.2 + p.2)) =
      (fun p => (t.1-t.2) + (p.1-p.2)) by funext p; omega]
  rw [proj_map_translate, proj_map_translate]

lemma projections_swap (b : List Cell) :
    projections (b.map fun p => (p.2, p.1)) = projections b := by
  unfold projections
  simp only [List.map_map, Function.comp_def]
  rw [show (fun p : Cell => p.2 + p.1) = (fun p => p.1+p.2) by funext p; omega]
  rw [show (fun p : Cell => p.2 - p.1) = (fun p => -(p.1-p.2)) by funext p; omega]
  rw [proj_map_neg, sortedPair_comm (proj (b.map Prod.snd)) (proj (b.map Prod.fst))]

lemma projections_flipX (b : List Cell) :
    projections (b.map fun p => (-p.1, p.2)) = projections b := by
  unfold projections
  simp only [List.map_map, Function.comp_def]
  rw [proj_map_neg]
  rw [show (fun p : Cell => -p.1 + p.2) = (fun p => -(p.1-p.2)) by funext p; omega]
  rw [show (fun p : Cell => -p.1 - p.2) = (fun p => -(p.1+p.2)) by funext p; omega]
  rw [proj_map_neg, proj_map_neg, sortedPair_comm (proj (b.map fun p => p.1-p.2))]

lemma projections_flipY (b : List Cell) :
    projections (b.map fun p => (p.1, -p.2)) = projections b := by
  unfold projections
  simp only [List.map_map, Function.comp_def]
  rw [proj_map_neg]
  rw [show (fun p : Cell => p.1 + -p.2) = (fun p => p.1-p.2) by funext p; omega]
  rw [show (fun p : Cell => p.1 - -p.2) = (fun p => p.1+p.2) by funext p; omega]
  rw [sortedPair_comm (proj (b.map fun p => p.1-p.2))]

def packed (b : List Cell) : ℕ :=
  let k := projections b
  (1000003 * k.1.1 + 1000033 * k.1.2 + 1000037 * k.2.1 + 1000039 * k.2.2) % 4294967291

end Projection

namespace A380455Color
open Finset OMA.S_oeis_a380455
open scoped BigOperators

def bar : Shape := {(0,0),(0,1),(0,2)}
def colorWeight (r : ℤ) (p : Cell) : ℤ := if (p.1+p.2)%3=r then 1 else 0

theorem three_indicators (z r s : ℤ) (hr : 0 ≤ r ∧ r < 3) (hs : s=1 ∨ s= -1) :
    (if z%3=r then (1:ℤ) else 0) +
    (if (z+s)%3=r then (1:ℤ) else 0) +
    (if (z+2*s)%3=r then (1:ℤ) else 0) = 1 := by
  rcases hs with rfl|rfl <;> split_ifs <;> omega

private theorem sum_bar (f : Cell → ℤ) :
    ∑ c ∈ bar, f c = f (0, 0) + (f (0, 1) + f (0, 2)) := by
  have h0 : ((0, 0) : Cell) ∉ ({(0, 1), (0, 2)} : Finset Cell) := by decide +kernel
  have h1 : ((0, 1) : Cell) ∉ ({(0, 2)} : Finset Cell) := by decide +kernel
  rw [bar, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]

theorem bar_each_color {p : Shape} (h : congruent bar p) (r : ℤ) (hr : 0 ≤ r ∧ r < 3) :
    ∑ a ∈ p, colorWeight r a = 1 := by
  obtain ⟨sw,sx,sy,o,hx,hy,rfl⟩ := h
  let f : Cell → Cell := fun c =>
    let d := if sw then (c.2,c.1) else c
    (o.1+sx*d.1,o.2+sy*d.2)
  change ∑ a ∈ bar.image f, colorWeight r a = 1
  have hf : Function.Injective f := by
    intro a b hab
    have hx' := congrArg Prod.fst hab
    have hy' := congrArg Prod.snd hab
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases sw <;>
      apply Prod.ext <;> dsimp [f] at hx' hy' ⊢ <;> omega
  rw [Finset.sum_image (fun a _ b _ h => hf h), sum_bar]
  cases sw
  · have hh := three_indicators (o.1+o.2) r sy hr hy
    simpa [f, colorWeight, add_assoc, add_left_comm, add_comm, mul_comm] using hh
  · have hh := three_indicators (o.1+o.2) r sx hr hx
    simpa [f, colorWeight, add_assoc, add_left_comm, add_comm, mul_comm] using hh

theorem tiles_balanced {board : Shape} (ht : tiles bar board) (r s : ℤ)
    (hr : 0 ≤ r ∧ r < 3) (hs : 0 ≤ s ∧ s < 3) :
    (∑ a ∈ board, colorWeight r a) = ∑ a ∈ board, colorWeight s a := by
  obtain ⟨parts,hne,hcov,hcon,hd⟩ := ht
  have hsum (k : ℤ) (hk : 0≤k ∧ k<3) :
      (∑ a ∈ board, colorWeight k a) = (parts.card : ℤ) := by
    rw [←hcov,Finset.sum_biUnion]
    · calc
        (∑p∈parts,∑a∈id p,colorWeight k a) = ∑_p∈parts,(1:ℤ) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact bar_each_color (hcon p hp) k hk
        _ = (parts.card:ℤ) := by simp
    · intro p hp q hq hne
      exact hd p hp q hq hne
  rw [hsum r hr,hsum s hs]

def balancedCheck (b : List Cell) : Bool :=
  let sums := fun r : ℤ => (b.map (colorWeight r)).sum
  decide (sums 0=sums 1 ∧ sums 1=sums 2)

theorem balancedCheck_complete {b : List Cell} (hb : b.Nodup) (ht : tiles bar b.toFinset) :
    balancedCheck b=true := by
  have h01 := tiles_balanced ht 0 1 (by omega) (by omega)
  have h12 := tiles_balanced ht 1 2 (by omega) (by omega)
  have he (r : ℤ) : (b.map (colorWeight r)).sum = ∑a∈b.toFinset,colorWeight r a := by
    exact List.sum_toFinset _ hb |>.symm
  simp only [balancedCheck,decide_eq_true_eq]
  exact ⟨by simpa only [he] using h01,by simpa only [he] using h12⟩


end A380455Color


open OMA.S_oeis_a380455


-- Motion and tiling lemmas and the small-shape growth certificates are adapted from Ian Qvist, PR #42041.
open Finset
namespace PolyominoH2
abbrev Cell := ℤ × ℤ
abbrev Turn := Bool × Bool × Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

def rotate (g : Turn) (p : Cell) : Cell :=
  let q := if g.1 then (p.2, p.1) else p
  (sign g.2.1 * q.1, sign g.2.2 * q.2)

def move (g : Turn) (o p : Cell) : Cell := o + rotate g p

def turns : List Turn :=
  [false, true].flatMap fun s => [false, true].flatMap fun x =>
    [false, true].map fun y => (s, x, y)

def neighbors (p : Cell) : List Cell :=
  [p + (1, 0), p + (-1, 0), p + (0, 1), p + (0, -1)]

private lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> decide

private lemma sign_surj {x : ℤ} (h : x = 1 ∨ x = -1) : ∃ b, x = sign b := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

lemma congruent_iff_move (a b : Shape) :
    congruent a b ↔ ∃ (g : Turn) (o : Cell), b = a.image (move g o) := by
  constructor
  · rintro ⟨s, x, y, o, hx, hy, h⟩
    obtain ⟨p, rfl⟩ := sign_surj hx
    obtain ⟨q, rfl⟩ := sign_surj hy
    exact ⟨(s, p, q), o, h⟩
  · rintro ⟨⟨s, p, q⟩, o, h⟩
    exact ⟨s, sign p, sign q, o, sign_cases p, sign_cases q, h⟩

def inverse (g : Turn) : Turn := if g.1 then (true, g.2.2, g.2.1) else g

def compose (g h : Turn) : Turn :=
  (g.1 ^^ h.1, (if h.1 then g.2.2 else g.2.1) ^^ h.2.1,
    (if h.1 then g.2.1 else g.2.2) ^^ h.2.2)

lemma rotate_inverse (g : Turn) (p : Cell) : rotate (inverse g) (rotate g p) = p := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [rotate, inverse, sign]

lemma rotate_compose (g h : Turn) (p : Cell) : rotate (compose g h) p = rotate h (rotate g p) := by
  obtain ⟨s, x, y⟩ := g
  obtain ⟨t, u, v⟩ := h
  cases s <;> cases t <;> cases x <;> cases y <;> cases u <;> cases v <;>
    simp [rotate, compose, sign]

lemma rotate_add (g : Turn) (p q : Cell) : rotate g (p + q) = rotate g p + rotate g q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> ext <;> simp [rotate, Int.mul_add]

lemma move_injective (g : Turn) (o : Cell) : Function.Injective (move g o) := by
  intro p q h
  have he := add_left_cancel (show o + rotate g p = o + rotate g q from h)
  simpa only [rotate_inverse] using congrArg (rotate (inverse g)) he

lemma congruent_card {a b : Shape} (h : congruent a b) : a.card = b.card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact (Finset.card_image_of_injective a (move_injective g o)).symm

lemma congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  refine (congruent_iff_move _ _).mpr ⟨inverse g, -rotate (inverse g) o, ?_⟩
  rw [Finset.image_image]
  have he : move (inverse g) (-rotate (inverse g) o) ∘ move g o = id := by
    funext p
    simp [move, rotate_add, rotate_inverse]
  rw [he, Finset.image_id]

lemma congruent_trans {a b c : Shape} (h : congruent a b) (k : congruent b c) :
    congruent a c := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  obtain ⟨j, p, rfl⟩ := (congruent_iff_move _ c).mp k
  refine (congruent_iff_move _ _).mpr ⟨compose g j, p + rotate j o, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro u _
  simp [move, rotate_compose, rotate_add, add_assoc]

lemma neighbors_iff (p q : Cell) : q ∈ neighbors p ↔ adjacent p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  simp [neighbors, adjacent]
  omega

lemma move_adjacent (g : Turn) (o p q : Cell) :
    adjacent (move g o p) (move g o q) ↔ adjacent p q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [move, rotate, sign, adjacent] <;> omega

lemma turns_complete (g : Turn) : g ∈ turns := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> decide

lemma connected_cross {a s : Shape} (hs : polyomino s) (ha : a.Nonempty)
    (hsub : a ⊆ s) (hne : a ≠ s) :
    ∃ p ∈ a, ∃ q ∈ s, q ∉ a ∧ adjacent p q := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq, hqa⟩ := not_subset.mp (fun h => hne (Subset.antisymm hsub h))
  by_contra hn
  apply hqa
  have aux (v : s) (hv : Relation.ReflTransGen (fun u w : s => adjacent u.val w.val)
      (⟨p, hsub hp⟩ : s) v) : v.val ∈ a := by
    induction hv with
    | refl => exact hp
    | @tail u v _ edge hu =>
      by_contra h
      exact hn ⟨u.val, hu, v.val, v.property, h, edge⟩
  exact aux ⟨q, hq⟩ (hs.2 ⟨p, hsub hp⟩ ⟨q, hq⟩)

lemma parts_card {a s : Shape} {parts : Finset Shape}
    (hcov : parts.biUnion id = s) (hsame : ∀ p ∈ parts, congruent a p)
    (hd : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) :
    s.card = parts.card * a.card := by
  rw [← hcov]
  change (parts.biUnion fun p => p).card = parts.card * a.card
  rw [Finset.card_biUnion (fun p hp q hq hne => hd p hp q hq hne)]
  rw [Finset.sum_congr rfl (fun p hp => (congruent_card (hsame p hp)).symm)]
  simp

lemma tile_card {a s : Shape} (h : tiles a s) : a.card ∣ s.card := by
  obtain ⟨parts, _, hcov, hsame, hd⟩ := h
  exact ⟨parts.card, (parts_card hcov hsame hd).trans (Nat.mul_comm _ _)⟩

lemma full_factor {a s : Shape} (h : tiles a s) (hc : a.card = s.card)
    (hp : 0 < a.card) : congruent a s := by
  obtain ⟨parts, _, hcov, hs, hd⟩ := h
  have he : parts.card * a.card = 1 * a.card := by
    simpa only [one_mul, hc] using (parts_card hcov hs hd).symm
  have h1 : parts.card = 1 := (Nat.mul_right_cancel_iff hp).mp he
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
  simp only [Finset.singleton_biUnion, id_eq] at hcov
  subst s
  exact hs p (mem_singleton_self p)

lemma tiles_image {a s : Shape} (h : tiles a s) (g : Turn) (o : Cell) :
    tiles a (s.image (move g o)) := by
  obtain ⟨parts, hn, hcov, hs, hd⟩ := h
  let imagePart (p : Shape) := p.image (move g o)
  refine ⟨parts.image imagePart, hn.image _, ?_, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqp
      apply Finset.mem_image.mpr
      exact ⟨v, hcov ▸ Finset.mem_biUnion.mpr ⟨r, hr, hv⟩, rfl⟩
    · intro hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hv)
      exact Finset.mem_biUnion.mpr ⟨imagePart r, Finset.mem_image_of_mem _ hr,
        Finset.mem_image_of_mem _ hvr⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact congruent_trans (hs r hr) ((congruent_iff_move _ _).mpr ⟨g, o, rfl⟩)
  · intro p hp q hq hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have huv : u ≠ v := fun e => hne (congrArg imagePart e)
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hk
    obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp hk'
    obtain rfl := move_injective g o (he.trans he'.symm)
    exact Finset.disjoint_left.mp (hd u hu v hv huv) hx hy



def Touches (a b : Shape) : Prop := ∃ p ∈ a, ∃ q ∈ b, adjacent p q

lemma touches_outside {a b s : Shape} (hs : polyomino s)
    (hne : a.Nonempty) (hcov : a ∪ b = s) (hlt : a.card < s.card) : Touches a b := by
  have hsub : a ⊆ s := hcov ▸ Finset.subset_union_left
  have hn : a ≠ s := by
    intro e
    simp [e] at hlt
  obtain ⟨p, hp, q, hq, hqa, hpq⟩ := connected_cross hs hne hsub hn
  have hqb : q ∈ b := (Finset.mem_union.mp (hcov.symm ▸ hq)).resolve_left hqa
  exact ⟨p, hp, q, hqb, hpq⟩

lemma touches_image {a b : Shape} (h : Touches a b) (g : Turn) (o : Cell) :
    Touches (a.image (move g o)) (b.image (move g o)) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hq,
    (move_adjacent g o p q).mpr hpq⟩

lemma disjoint_image {a b : Shape} (h : Disjoint a b) (g : Turn) (o : Cell) :
    Disjoint (a.image (move g o)) (b.image (move g o)) := by
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hza
  obtain ⟨q, hq, hqz⟩ := Finset.mem_image.mp hzb
  have hpq := move_injective g o (hpz.trans hqz.symm)
  exact Finset.disjoint_left.mp h hp (hpq ▸ hq)

lemma ordered_three {f s : Shape} (hs : polyomino s) (hn : s.card = 15)
    (hf : f.card = 5) (ht : tiles f s) :
    ∃ a b c : Shape, congruent f a ∧ congruent f b ∧ congruent f c ∧
      (a ∪ b) ∪ c = s ∧ Disjoint a b ∧ Disjoint (a ∪ b) c ∧
      Touches a b ∧ Touches (a ∪ b) c := by
  obtain ⟨parts, _, hcov, hsame, hd⟩ := ht
  have hsize := parts_card hcov hsame hd
  rw [hn, hf] at hsize
  have hthree : parts.card = 3 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hthree
  have ha : a ∈ ({a,b,c} : Finset Shape) := by simp
  have hb : b ∈ ({a,b,c} : Finset Shape) := by simp
  have hc : c ∈ ({a,b,c} : Finset Shape) := by simp
  have hca := (congruent_card (hsame a ha)).symm.trans hf
  have acard : a.card = 5 := hca
  have bcard : b.card = 5 := (congruent_card (hsame b hb)).symm.trans hf
  have ccard : c.card = 5 := (congruent_card (hsame c hc)).symm.trans hf
  have hab' := hd a ha b hb hab
  have hac' := hd a ha c hc hac
  have hbc' := hd b hb c hc hbc
  have hcov' : a ∪ (b ∪ c) = s := by simpa using hcov
  have ha_ne : a.Nonempty := Finset.card_pos.mp (by omega)
  have ht' := touches_outside hs ha_ne hcov' (by omega)
  obtain ⟨p, hp, q, hq, hpq⟩ := ht'
  rcases Finset.mem_union.mp hq with hqb | hqc
  · have hu : (a ∪ b) ∪ c = s := by rwa [Finset.union_assoc]
    have hlt := Finset.card_union_le a b
    exact ⟨a,b,c, hsame a ha, hsame b hb, hsame c hc, hu, hab',
      disjoint_union_left.mpr ⟨hac', hbc'⟩, ⟨p,hp,q,hqb,hpq⟩,
      touches_outside hs (ha_ne.mono Finset.subset_union_left) hu (by omega)⟩
  · have hu : (a ∪ c) ∪ b = s := by
      rw [Finset.union_assoc, Finset.union_comm c b]
      exact hcov'
    have hlt := Finset.card_union_le a c
    exact ⟨a,c,b, hsame a ha, hsame c hc, hsame b hb, hu, hac',
      disjoint_union_left.mpr ⟨hab', hbc'.symm⟩, ⟨p,hp,q,hqc,hpq⟩,
      touches_outside hs (ha_ne.mono Finset.subset_union_left) hu (by omega)⟩

def offsets (a b : List Cell) : List Cell :=
  (a.flatMap (fun p => (neighbors p).flatMap fun q => b.map (q - ·))).eraseDups

private def offsetBounded (p : Cell) : Prop :=
  -16 ≤ p.1 ∧ p.1 < 16 ∧ -16 ≤ p.2 ∧ p.2 < 16

private instance (p : Cell) : Decidable (offsetBounded p) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def offsetCode (p : Cell) : ℕ :=
  32 * (p.1 + 16).toNat + (p.2 + 16).toNat

private lemma offsetCode_injective {a b : Cell} (ha : offsetBounded a) (hb : offsetBounded b)
    (h : offsetCode a = offsetCode b) : a = b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  apply Prod.ext <;> dsimp [offsetBounded, offsetCode] at * <;> omega

private def offsetSeen (seen : ℕ) (p : Cell) : Prop :=
  offsetBounded p ∧ seen.testBit (offsetCode p) = true

private lemma offsetSeen_set (seen : ℕ) (a b : Cell) (hb : offsetBounded b) :
    offsetSeen (seen ||| (2 ^ offsetCode b)) a ↔ offsetSeen seen a ∨ a = b := by
  simp only [offsetSeen, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hs | he⟩
    · exact Or.inl ⟨ha, hs⟩
    · exact Or.inr (offsetCode_injective ha hb he.symm)
  · rintro (⟨ha, hs⟩ | rfl)
    · exact ⟨ha, Or.inl hs⟩
    · exact ⟨hb, Or.inr rfl⟩

private def uniqOffsetsAux (seen : ℕ) : List Cell → List Cell
  | [] => []
  | p :: ps =>
      if offsetBounded p then
        let idx := offsetCode p
        if seen.testBit idx then uniqOffsetsAux seen ps
        else p :: uniqOffsetsAux (seen ||| (2 ^ idx)) ps
      else p :: uniqOffsetsAux seen ps

private lemma mem_uniqOffsetsAux (a : Cell) (seen : ℕ) (xs : List Cell) :
    a ∈ uniqOffsetsAux seen xs ∨ offsetSeen seen a ↔ a ∈ xs ∨ offsetSeen seen a := by
  induction xs generalizing seen with
  | nil => simp [uniqOffsetsAux]
  | cons p ps ih =>
      by_cases hp : offsetBounded p
      · by_cases hs : seen.testBit (offsetCode p) = true
        · rw [uniqOffsetsAux, if_pos hp, if_pos hs, ih]
          simp only [List.mem_cons]
          constructor
          · rintro (ha | ha)
            · exact Or.inl (Or.inr ha)
            · exact Or.inr ha
          · rintro ((rfl | ha) | ha)
            · exact Or.inr ⟨hp, hs⟩
            · exact Or.inl ha
            · exact Or.inr ha
        · simp only [uniqOffsetsAux, if_pos hp, if_neg hs, List.mem_cons]
          have ih := ih (seen ||| (2 ^ offsetCode p))
          rw [offsetSeen_set seen a p hp] at ih
          simpa only [or_assoc, or_left_comm, or_comm] using ih
      · simp only [uniqOffsetsAux, if_neg hp, List.mem_cons]
        simpa only [or_assoc] using or_congr Iff.rfl (ih seen)

/-- Deduplicate typical offsets in a compact bitmap. Offsets outside it remain eligible. -/
def fastOffsets (a b : List Cell) : List Cell :=
  uniqOffsetsAux 0 (a.flatMap fun p => (neighbors p).flatMap fun q => b.map (q - ·))

theorem mem_fastOffsets {a b : List Cell} {q : Cell} : q ∈ fastOffsets a b ↔ q ∈ offsets a b := by
  simp only [fastOffsets, offsets, List.mem_eraseDups]
  simpa [offsetSeen] using
    mem_uniqOffsetsAux q 0 (a.flatMap fun p => (neighbors p).flatMap fun z => b.map (z - ·))

theorem all_fastOffsets (a b : List Cell) (p : Cell → Bool) :
    (fastOffsets a b).all p = (offsets a b).all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, mem_fastOffsets]

private def addOffsetBit (seen : ℕ) (a : Cell) : ℕ :=
  if offsetBounded a then seen ||| (2 ^ offsetCode a) else seen

private lemma offsetSeen_addOffsetBit (seen : ℕ) (p a : Cell) :
    offsetSeen (addOffsetBit seen a) p ↔ offsetSeen seen p ∨ (offsetBounded p ∧ p = a) := by
  by_cases ha : offsetBounded a
  · rw [addOffsetBit, if_pos ha, offsetSeen_set seen p a ha]
    constructor
    · rintro (hs | rfl)
      · exact Or.inl hs
      · exact Or.inr ⟨ha, rfl⟩
    · rintro (hs | ⟨_, he⟩)
      · exact Or.inl hs
      · exact Or.inr he
  · rw [addOffsetBit, if_neg ha]
    constructor
    · exact Or.inl
    · rintro (hs | ⟨hp, rfl⟩)
      · exact hs
      · exact False.elim (ha hp)

private lemma offsetSeen_foldl (points : List Cell) (seed : ℕ) (p : Cell) :
    offsetSeen (points.foldl addOffsetBit seed) p ↔
      offsetSeen seed p ∨ (offsetBounded p ∧ p ∈ points) := by
  induction points generalizing seed with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, offsetSeen_addOffsetBit]
    simp only [List.mem_cons, and_or_left, or_assoc]

private def rawOverlapOffsets (d r : List Cell) : List Cell :=
  d.flatMap fun p => r.map (p - ·)

private theorem mem_rawOverlapOffsets {d r : List Cell} {offset : Cell} :
    offset ∈ rawOverlapOffsets d r ↔ r.any (fun q => d.contains (offset + q)) = true := by
  simp only [rawOverlapOffsets, List.mem_flatMap, List.mem_map, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    have he : p - q + q = p := by
      apply Prod.ext
      · change p.1 - q.1 + q.1 = p.1
        omega
      · change p.2 - q.2 + q.2 = p.2
        omega
    exact ⟨q, hq, he.symm ▸ hp⟩
  · rintro ⟨q, hq, hp⟩
    refine ⟨offset + q, hp, q, hq, ?_⟩
    apply Prod.ext
    · change offset.1 + q.1 - q.1 = offset.1
      omega
    · change offset.2 + q.2 - q.2 = offset.2
      omega

/-- Prepare the offsets where the placed piece hits the fixed board. -/
def overlapBitmap (d r : List Cell) : ℕ := (rawOverlapOffsets d r).foldl addOffsetBit 0

/-- Use a prepared bitmap for the common coordinate bounds. -/
def overlapWithBitmap (d r : List Cell) (mask : ℕ) (offset : Cell) : Bool :=
  if offsetBounded offset then mask.testBit (offsetCode offset)
  else r.any (fun q => d.contains (offset + q))

theorem overlapWithBitmap_eq (d r : List Cell) (offset : Cell) :
    overlapWithBitmap d r (overlapBitmap d r) offset = r.any (fun q => d.contains (offset + q)) := by
  unfold overlapWithBitmap
  split
  · rename_i h
    apply Bool.eq_iff_iff.mpr
    have hm := offsetSeen_foldl (rawOverlapOffsets d r) 0 offset
    exact (by simpa [offsetSeen, overlapBitmap, h] using hm :
      ((overlapBitmap d r).testBit (offsetCode offset) = true) ↔ offset ∈ rawOverlapOffsets d r).trans
      mem_rawOverlapOffsets
  · rfl

def placements (a b : List Cell) : List (List Cell) :=
  turns.flatMap fun g =>
    let r := b.map (rotate g)
    (offsets a r).filterMap fun o =>
      if r.any (fun q => a.contains (o+q)) then none else some (r.map (o + ·))

lemma placement_complete {a b : List Cell} {g : Turn} {o : Cell}
    (hdis : Disjoint a.toFinset (b.toFinset.image (move g o)))
    (ht : Touches a.toFinset (b.toFinset.image (move g o))) :
    b.map (move g o) ∈ placements a b := by
  apply List.mem_flatMap.mpr
  refine ⟨g, turns_complete g, List.mem_filterMap.mpr ⟨o, ?_, ?_⟩⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := ht
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    unfold offsets
    rw [List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨p, List.mem_toFinset.mp hp, List.mem_flatMap.mpr
      ⟨move g o q', (neighbors_iff _ _).mpr hpq, List.mem_map.mpr
        ⟨rotate g q', List.mem_map.mpr ⟨q', List.mem_toFinset.mp hq', rfl⟩, by simp [move]⟩⟩⟩
  · have ht : ((b.map (rotate g)).any (fun q => a.contains (o+q))) = false := by
      cases he : (b.map (rotate g)).any (fun q => a.contains (o+q))
      · rfl
      · obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp he
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
        exact False.elim (Finset.disjoint_left.mp hdis
          (List.mem_toFinset.mpr (List.contains_iff_mem.mp hqa))
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)))
    simp only [ht, Bool.false_eq_true, if_false]
    simp [List.map_map, Function.comp_def, move]

def triplePlacementBoards (a : List Cell) : List (List Cell) :=
  (placements a a).flatMap fun b =>
    (placements (a ++ b) a).map fun c => a ++ b ++ c

lemma finset_map_move (a : List Cell) (g : Turn) (o : Cell) :
    (a.map (move g o)).toFinset = a.toFinset.image (move g o) := by
  ext x
  simp

lemma triplePlacementBoards_complete {f s : Shape} {a : List Cell}
    (hs : polyomino s) (hn : s.card = 15) (hf : f.card = 5) (ht : tiles f s)
    (ha : congruent f a.toFinset) :
    ∃ cs ∈ triplePlacementBoards a, congruent s cs.toFinset := by
  obtain ⟨u,v,w, hfu,hfv,hfw, hcov,hd1,hd2,ht1,ht2⟩ := ordered_three hs hn hf ht
  obtain ⟨g,o,hau⟩ := (congruent_iff_move _ _).mp (congruent_trans (congruent_symm hfu) ha)
  have hv : congruent a.toFinset (v.image (move g o)) :=
    congruent_trans (congruent_symm ha) (congruent_trans hfv
      ((congruent_iff_move _ _).mpr ⟨g,o,rfl⟩))
  have hw : congruent a.toFinset (w.image (move g o)) :=
    congruent_trans (congruent_symm ha) (congruent_trans hfw
      ((congruent_iff_move _ _).mpr ⟨g,o,rfl⟩))
  obtain ⟨gv,ov,hav⟩ := (congruent_iff_move _ _).mp hv
  obtain ⟨gw,ow,haw⟩ := (congruent_iff_move _ _).mp hw
  let b := a.map (move gv ov)
  let c := a.map (move gw ow)
  have hb : b.toFinset = v.image (move g o) := (finset_map_move _ _ _).trans hav.symm
  have hc : c.toFinset = w.image (move g o) := (finset_map_move _ _ _).trans haw.symm
  have hab : (a ++ b).toFinset = (u ∪ v).image (move g o) := by
    rw [List.toFinset_append, hau, hb, Finset.image_union]
  have hmb : b ∈ placements a a := by
    apply placement_complete
    · rw [← hav, hau]
      exact disjoint_image hd1 g o
    · rw [← hav, hau]
      exact touches_image ht1 g o
  have hmc : c ∈ placements (a ++ b) a := by
    apply placement_complete
    · rw [hab, ← haw]
      exact disjoint_image hd2 g o
    · rw [hab, ← haw]
      exact touches_image ht2 g o
  refine ⟨a ++ b ++ c, List.mem_flatMap.mpr ⟨b, hmb, List.mem_map.mpr ⟨c,hmc,rfl⟩⟩,
    (congruent_iff_move _ _).mpr ⟨g,o,?_⟩⟩
  rw [List.toFinset_append, hab, hc, ← Finset.image_union, hcov]

structure GrowthStep where
  cell : Cell
  turn : Turn
  offset : Cell
  target : ℕ

structure GrowthEntry where
  shape : List Cell
  steps : List GrowthStep

def growthEntryCheck (targets : List (List Cell)) (entry : GrowthEntry) : Bool :=
  (entry.shape.all fun p => (neighbors p).all fun q =>
    entry.shape.contains q || entry.steps.any (fun st => st.cell == q)) &&
  (entry.steps.all fun st => match targets[st.target]? with
    | none => false
    | some target => decide (target.toFinset =
        ((st.cell :: entry.shape).map (move st.turn st.offset)).toFinset))

def GrowthCovers (initial targets : List (List Cell)) : Prop :=
  ∀ a ∈ initial, ∀ p ∈ a, ∀ q, adjacent p q → q ∉ a →
    ∃ b ∈ targets, congruent (insert q a.toFinset) b.toFinset

lemma growthCheck_sound {initial : List GrowthEntry} {targets : List (List Cell)}
    (check : initial.all (growthEntryCheck targets) = true) :
    GrowthCovers (initial.map GrowthEntry.shape) targets := by
  intro a ha p hp q he hn
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ha
  have test := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check entry hentry)
  have testq := List.all_eq_true.mp (List.all_eq_true.mp test.1 p hp) q ((neighbors_iff _ _).mpr he)
  have hstep := (Bool.or_eq_true_iff.mp testq).resolve_left (fun h => hn (List.contains_iff_mem.mp h))
  obtain ⟨st, hst, heq⟩ := List.any_eq_true.mp hstep
  have hcell : st.cell = q := beq_iff_eq.mp heq
  have htarget := List.all_eq_true.mp test.2 st hst
  split at htarget
  · contradiction
  · rename_i b hb
    refine ⟨b, List.mem_of_getElem? hb, (congruent_iff_move _ _).mpr ⟨st.turn, st.offset, ?_⟩⟩
    have htar : b.toFinset = ((q :: entry.shape).map (move st.turn st.offset)).toFinset := by
      rw [← hcell]
      exact of_decide_eq_true htarget
    rw [htar]
    ext v
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, Finset.mem_image]
    simp [List.mem_map, eq_comm]

def PartialCover (s : Shape) (rows : List (List Cell)) (size : ℕ) : Prop :=
  ∃ a ⊆ s, a.card = size ∧ ∃ b ∈ rows, congruent a b.toFinset

lemma grow_partial {s : Shape} {initial targets : List (List Cell)} {size : ℕ}
    (hs : polyomino s) (hpos : 0 < size) (hlt : size < s.card)
    (cover : GrowthCovers initial targets) (prior : PartialCover s initial size) :
    PartialCover s targets (size + 1) := by
  obtain ⟨a, hsub, hcard, b, hb, hc⟩ := prior
  have ha : a.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hpos)
  have hne : a ≠ s := by intro e; rw [e] at hcard; omega
  obtain ⟨p, hp, q, hq, hn, he⟩ := connected_cross hs ha hsub hne
  obtain ⟨g, o, hb'⟩ := (congruent_iff_move _ _).mp hc
  have hp' : move g o p ∈ b := by
    apply List.mem_toFinset.mp
    rw [hb']
    exact Finset.mem_image_of_mem _ hp
  have hq' : move g o q ∉ b := by
    intro h
    have hi := List.mem_toFinset.mpr h
    rw [hb'] at hi
    obtain ⟨r, hr, her⟩ := Finset.mem_image.mp hi
    exact hn (move_injective g o her ▸ hr)
  obtain ⟨c, hc, h⟩ := cover b hb (move g o p) hp' (move g o q) ((move_adjacent _ _ _ _).mpr he) hq'
  have hm : congruent (insert q a) (insert (move g o q) b.toFinset) := by
    refine (congruent_iff_move _ _).mpr ⟨g, o, ?_⟩
    rw [Finset.image_insert, hb']
  refine ⟨insert q a, Finset.insert_subset hq hsub, ?_, c, hc, congruent_trans hm h⟩
  rw [Finset.card_insert_of_notMem hn, hcard]

lemma partial_singleton {s : Shape} (hs : polyomino s) : PartialCover s [[(0, 0)]] 1 := by
  obtain ⟨p, hp⟩ := hs.1
  refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp, [(0, 0)], by simp, ?_⟩
  refine congruent_symm ((congruent_iff_move _ _).mpr ⟨(false, false, false), p, ?_⟩)
  simp [move, rotate, sign]

lemma finish_partial {s : Shape} {rows : List (List Cell)} {k : ℕ}
    (hc : s.card = k) (h : PartialCover s rows k) :
    ∃ a ∈ rows, congruent s a.toFinset := by
  obtain ⟨u, hsub, hsize, a, ha, hcon⟩ := h
  have he : u = s := Finset.eq_of_subset_of_card_le hsub ((hc.trans hsize.symm).le)
  exact ⟨a, ha, he ▸ hcon⟩

private def growth0 : List GrowthEntry := [
  ⟨[(0, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 0⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 1), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 0⟩]⟩
]

private def growth1 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, true), (0, 1), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, true), (0, 1), 1⟩]⟩
]

private def growth2 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, true), (0, 2), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 2⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 4⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 1), 4⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 3⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 1⟩]⟩
]

private def growth3 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, true), (0, 3), 2⟩,
    ⟨(-1, 3), (false, true, true), (0, 3), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, true), (0, 3), 2⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 6⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 8⟩,
    ⟨(-1, 2), (true, false, true), (0, 1), 10⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 7⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 4⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 5⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 8⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 11⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 8⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 2⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 3⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 6⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 3⟩,
    ⟨(-1, 1), (true, true, true), (1, 1), 3⟩,
    ⟨(0, -1), (false, false, true), (0, 1), 3⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 3⟩,
    ⟨(1, -1), (false, true, true), (1, 1), 3⟩,
    ⟨(1, 2), (false, true, false), (1, 0), 3⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 3⟩,
    ⟨(2, 1), (true, true, false), (1, 0), 3⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2)], [
    ⟨(-1, 0), (false, true, true), (1, 2), 9⟩,
    ⟨(-1, 1), (false, true, true), (1, 2), 8⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 7⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 3⟩,
    ⟨(1, 0), (false, true, false), (1, 0), 3⟩,
    ⟨(1, 3), (false, true, true), (1, 3), 7⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 8⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 9⟩]⟩
]

def pentominoes : List (List Cell) := [[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)], [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)], [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)], [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)], [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)], [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)], [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)], [(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)], [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)], [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)], [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)]]

private def grows0 : PLift (growth0.all (growthEntryCheck (growth1.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

private def grows1 : PLift (growth1.all (growthEntryCheck (growth2.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

private def grows2 : PLift (growth2.all (growthEntryCheck (growth3.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private def grows3 : PLift (growth3.all (growthEntryCheck pentominoes) = true) :=
  ⟨by decide +kernel⟩

def triominoes : List (List Cell) := growth2.map GrowthEntry.shape

def models : List (List Cell) := triominoes ++ pentominoes

lemma triominoes_complete {s : Shape} (hs : polyomino s) (hc : s.card = 3) :
    ∃ a ∈ triominoes, congruent s a.toFinset := by
  have h0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have h1 := grow_partial hs (size := 1) (by omega) (by omega) (growthCheck_sound grows0.down) h0
  have h2 := grow_partial hs (size := 2) (by omega) (by omega) (growthCheck_sound grows1.down) h1
  exact finish_partial hc h2

lemma pentominoes_complete {s : Shape} (hs : polyomino s) (hc : s.card = 5) :
    ∃ a ∈ pentominoes, congruent s a.toFinset := by
  have h0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have h1 := grow_partial hs (size := 1) (by omega) (by omega) (growthCheck_sound grows0.down) h0
  have h2 := grow_partial hs (size := 2) (by omega) (by omega) (growthCheck_sound grows1.down) h1
  have h3 := grow_partial hs (size := 3) (by omega) (by omega) (growthCheck_sound grows2.down) h2
  have h4 := grow_partial hs (size := 4) (by omega) (by omega) (growthCheck_sound grows3.down) h3
  exact finish_partial hc h4

lemma classify_factor {a s : Shape} (hp : primeShape a) (ht : tiles a s) (hn : s.card = 15) :
    a.card = 3 ∨ a.card = 5 ∨ a.card = 15 := by
  obtain ⟨k, hk⟩ := tile_card ht
  rw [hn] at hk
  have ha := hp.2.1
  have hkpos : 0 < k := by
    by_contra h
    have hzero : k = 0 := by omega
    simp [hzero] at hk
  have hk_le : k ≤ 15 := by
    have hmul := Nat.mul_le_mul_right k (show 1 ≤ a.card by omega)
    omega
  have ha_le : a.card ≤ 15 := by
    have hmul := Nat.mul_le_mul_left a.card (show 1 ≤ k by omega)
    omega
  have divisors : ∀ a k : Fin 16,
      1 < a.val → a.val * k.val = 15 → a.val = 3 ∨ a.val = 5 ∨ a.val = 15 := by decide +kernel
  exact divisors ⟨a.card, by omega⟩ ⟨k, by omega⟩ ha hk.symm

lemma tiles_congruent_factor {a b s : Shape} (hc : congruent a b) (ht : tiles a s) :
    tiles b s := by
  obtain ⟨parts, hne, hcov, hreps, hdis⟩ := ht
  exact ⟨parts, hne, hcov, fun p hp => congruent_trans (congruent_symm hc) (hreps p hp), hdis⟩

noncomputable def admissibleModels (s : Shape) : Finset (List Cell) :=
  letI : DecidablePred (fun a : List Cell => tiles a.toFinset s) := Classical.decPred _
  models.toFinset.filter fun a => tiles a.toFinset s

lemma mem_admissibleModels {a : List Cell} {s : Shape} :
    a ∈ admissibleModels s ↔ a ∈ models ∧ tiles a.toFinset s := by
  letI : DecidablePred (fun a : List Cell => tiles a.toFinset s) := Classical.decPred _
  unfold admissibleModels
  rw [Finset.mem_filter, List.mem_toFinset]

private lemma count_by_models {factors : Finset Shape} {d : Finset (List Cell)}
    (hd : ∀ t ∈ factors, ∃ a ∈ d, congruent t a.toFinset)
    (hne : ∀ p ∈ factors, ∀ q ∈ factors, congruent p q → p = q) :
    factors.card ≤ d.card := by
  classical
  let f (t : Shape) : List Cell := if ht : t ∈ factors then (hd t ht).choose else []
  have hspec (t : Shape) (ht : t ∈ factors) :
      f t ∈ d ∧ congruent t (f t).toFinset := by
    simpa only [f, dif_pos ht] using (hd t ht).choose_spec
  have hinj : Set.InjOn f (↑factors : Set Shape) := by
    intro p hp q hq hpq
    exact hne p hp q hq (congruent_trans (hspec p hp).2 (hpq ▸ congruent_symm (hspec q hq).2))
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact (hspec t ht).1)

lemma bound_with_finite_boards
    (hfinite : ∀ a ∈ pentominoes, ∀ b ∈ triplePlacementBoards a,
      ∀ s : Shape, polyomino s → s.card = 15 → congruent s b.toFinset →
        (admissibleModels b.toFinset).card ≤ 3) :
    OMA.R_oeis_a380455_R1.H2 := by
  intro j hj
  obtain ⟨s, factors, hs, hsize, hj, hparts, hdist⟩ := hj
  rw [← hj]
  by_cases full : ∃ t ∈ factors, t.card = 15
  · obtain ⟨t, ht, ht15⟩ := full
    have hpri : primeShape t := (hparts t ht).1
    have hts : congruent t s := full_factor (hparts t ht).2 (ht15.trans hsize.symm) (by omega)
    obtain ⟨g, o, he⟩ := (congruent_iff_move s t).mp (congruent_symm hts)
    have hsub : factors ⊆ {t} := by
      intro u hu
      obtain ⟨hprime, htiling⟩ := hparts u hu
      have hut : tiles u t := he.symm ▸ tiles_image htiling g o
      have hcu : u.card = t.card := hpri.2.2 u hprime.1 hprime.2.1 hut
      have hus := full_factor htiling (hcu.trans (ht15.trans hsize.symm)) (by omega)
      exact Finset.mem_singleton.mpr (hdist u hu t ht (congruent_trans hus (congruent_symm hts)))
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsmall : ∀ t ∈ factors, t.card = 3 ∨ t.card = 5 := by
    intro t ht
    rcases classify_factor (hparts t ht).1 (hparts t ht).2 hsize with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (full ⟨t,ht,h⟩).elim
  by_cases five : ∃ t ∈ factors, t.card = 5
  · obtain ⟨t, ht, ht5⟩ := five
    obtain ⟨a, ha, hta⟩ := pentominoes_complete (hparts t ht).1.1 ht5
    obtain ⟨b, hb, hsb⟩ := triplePlacementBoards_complete hs hsize ht5 (hparts t ht).2 hta
    apply le_trans (count_by_models (d := admissibleModels b.toFinset) ?_ hdist) (hfinite a ha b hb s hs hsize hsb)
    intro u hu
    have hmodel : ∃ m ∈ models, congruent u m.toFinset := by
      rcases hsmall u hu with h3 | h5
      · obtain ⟨m, hm, hcon⟩ := triominoes_complete (hparts u hu).1.1 h3
        exact ⟨m, List.mem_append_left _ hm, hcon⟩
      · obtain ⟨m, hm, hcon⟩ := pentominoes_complete (hparts u hu).1.1 h5
        exact ⟨m, List.mem_append_right _ hm, hcon⟩
    obtain ⟨m, hm, hmu⟩ := hmodel
    obtain ⟨g, o, hmo⟩ := (congruent_iff_move _ _).mp hsb
    have ht' := tiles_image (tiles_congruent_factor hmu (hparts u hu).2) g o
    exact ⟨m, mem_admissibleModels.mpr ⟨hm, hmo.symm ▸ ht'⟩, hmu⟩
  · apply le_trans (count_by_models (d := triominoes.toFinset) ?_ hdist)
    · decide +kernel
    · intro t ht
      have h3 := (hsmall t ht).resolve_right (fun h => five ⟨t,ht,h⟩)
      obtain ⟨m, hm, htm⟩ := triominoes_complete (hparts t ht).1.1 h3
      exact ⟨m, List.mem_toFinset.mpr hm, htm⟩



def coveringPlacements (a : List Cell) (q : Cell) : List (List Cell) :=
  turns.flatMap fun g =>
    let r := a.map (rotate g)
    r.map fun c => r.map ((q - c) + ·)

lemma coveringPlacements_complete {a : List Cell} {p : Shape} {q : Cell}
    (h : congruent a.toFinset p) (hq : q ∈ p) :
    ∃ b ∈ coveringPlacements a q, b.toFinset = p := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move _ _).mp h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  let b := a.map (move g o)
  refine ⟨b, List.mem_flatMap.mpr ⟨g, turns_complete g, List.mem_map.mpr ⟨rotate g x,
    List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩, ?_⟩⟩, finset_map_move a g o⟩
  simp [b, move, List.map_map, Function.comp_def]

def coverCheck (a : List Cell) : ℕ → List Cell → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, q :: qs => (coveringPlacements a q).any fun b =>
    b.all (q :: qs).contains && coverCheck a k ((q :: qs).filter fun z => !(b.contains z))

lemma coverCheck_complete (a : List Cell) (k : ℕ) (board : List Cell) (parts : Finset Shape)
    (hcap : parts.card ≤ k) (hcov : parts.biUnion id = board.toFinset)
    (hc : ∀ p ∈ parts, congruent a.toFinset p)
    (hd : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) :
    coverCheck a k board = true := by
  induction k generalizing board parts with
  | zero =>
      have hemp : parts = ∅ := Finset.card_eq_zero.mp (by omega)
      have hb : board = [] := by simpa [hemp] using hcov.symm
      simp [hb, coverCheck]
  | succ k ih =>
      cases board with
      | nil => rfl
      | cons q qs =>
          have hq : q ∈ (q :: qs).toFinset := List.mem_toFinset.mpr (by simp)
          obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hq)
          obtain ⟨b, hb, hbp⟩ := coveringPlacements_complete (hc p hp) hqp
          apply List.any_eq_true.mpr
          refine ⟨b, hb, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
          · apply List.all_eq_true.mpr
            intro z hz
            apply List.contains_iff_mem.mpr
            have hzp : z ∈ p := hbp ▸ List.mem_toFinset.mpr hz
            exact List.mem_toFinset.mp (hcov ▸ Finset.mem_biUnion.mpr ⟨p,hp,hzp⟩)
          · let rest := (q :: qs).filter fun z => !(b.contains z)
            change coverCheck a k rest = true
            apply ih rest (parts.erase p)
            · rw [Finset.card_erase_of_mem hp]
              omega
            · ext z
              constructor
              · intro hz
                obtain ⟨part, hpart, hzpart⟩ := Finset.mem_biUnion.mp hz
                obtain ⟨hne, hpart'⟩ := Finset.mem_erase.mp hpart
                apply List.mem_toFinset.mpr
                apply List.mem_filter.mpr
                refine ⟨List.mem_toFinset.mp (hcov ▸ Finset.mem_biUnion.mpr
                  ⟨part, hpart', hzpart⟩), ?_⟩
                simp only [Bool.not_eq_true']
                cases hc' : b.contains z with
                | false => rfl
                | true =>
                    exact False.elim (Finset.disjoint_left.mp (hd part hpart' p hp hne) hzpart
                      (hbp ▸ List.mem_toFinset.mpr (List.contains_iff_mem.mp hc')))
              · intro hz
                obtain ⟨hzboard, hznot⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
                obtain ⟨part, hpart, hzpart⟩ := Finset.mem_biUnion.mp
                  (hcov.symm ▸ List.mem_toFinset.mpr hzboard)
                apply Finset.mem_biUnion.mpr
                refine ⟨part, Finset.mem_erase.mpr ⟨?_, hpart⟩, hzpart⟩
                intro he
                have hzb := List.mem_toFinset.mp (hbp.symm ▸ (he ▸ hzpart))
                have := List.contains_iff_mem.mpr hzb
                simp_all
            · intro part hpart
              exact hc part (Finset.mem_of_mem_erase hpart)
            · intro u hu v hv hne
              exact hd u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne

def tileCheck (a b : List Cell) : Bool := coverCheck a b.length b

lemma tileCheck_complete {a b : List Cell} (ha : a ≠ [])
    (ht : tiles a.toFinset b.toFinset) : tileCheck a b = true := by
  obtain ⟨parts, _, hcov, hc, hd⟩ := ht
  unfold tileCheck
  apply coverCheck_complete a b.length b parts _ hcov hc hd
  have hsize := parts_card hcov hc hd
  have hle := List.toFinset_card_le b
  have hpos : 0 < a.toFinset.card := Finset.card_pos.mpr (by simpa using ha)
  have hm := Nat.mul_le_mul_left parts.card hpos
  omega

def boardCheck (b : List Cell) : Bool := decide ((models.filter fun a => tileCheck a b).length ≤ 3)

lemma boardCheck_sound {b : List Cell} (h : boardCheck b = true) :
    (admissibleModels b.toFinset).card ≤ 3 := by
  have hlen : (models.filter fun a => tileCheck a b).length ≤ 3 := of_decide_eq_true h
  refine le_trans (Finset.card_le_card (t := (models.filter fun a => tileCheck a b).toFinset) ?_)
    (le_trans (List.toFinset_card_le _) hlen)
  intro a ha
  obtain ⟨hm, hta⟩ := mem_admissibleModels.mp ha
  have han : a ≠ [] := by
    intro h
    subst a
    have hc : ([] : List Cell) ∉ models := by decide +kernel
    exact hc hm
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, tileCheck_complete han hta⟩)

lemma placement_nodup_disjoint {a b c : List Cell} (hm : c ∈ placements a b)
    (h : b.Nodup) : c.Nodup ∧ List.Disjoint a c := by
  obtain ⟨g, _, hc⟩ := List.mem_flatMap.mp hm
  obtain ⟨o, _, hx⟩ := List.mem_filterMap.mp hc
  have hclash : (b.map (rotate g)).any (fun q => a.contains (o+q)) = false := by
    cases hh : (b.map (rotate g)).any (fun q => a.contains (o+q))
    · rfl
    · simp only [hh, if_true] at hx
      cases hx
  simp only [hclash, Bool.false_eq_true, if_false, Option.some.injEq] at hx
  have hm' : c = b.map (move g o) := by
    rw [← hx]
    simp [List.map_map, Function.comp_def, move]
  rw [hm']
  refine ⟨List.Nodup.map (move_injective g o) h, ?_⟩
  intro p hp hpc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpc
  have htrue : (b.map (rotate g)).any (fun q => a.contains (o+q)) = true :=
    List.any_eq_true.mpr ⟨rotate g x, List.mem_map_of_mem (f := rotate g) hx, List.contains_iff_mem.mpr hp⟩
  simp only [hclash, Bool.false_eq_true] at htrue

lemma triple_nodup {a b : List Cell} (ha : a.Nodup) (hb : b ∈ triplePlacementBoards a) :
    b.Nodup := by
  obtain ⟨p, hp, hb'⟩ := List.mem_flatMap.mp hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb'
  obtain ⟨hnp, hdp⟩ := placement_nodup_disjoint hp ha
  obtain ⟨hnq, hdq⟩ := placement_nodup_disjoint hq ha
  exact List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨ha, hnp, hdp⟩, hnq, hdq⟩

private lemma model_nodup {a : List Cell} (ha : a ∈ pentominoes) : a.Nodup := by
  have h : pentominoes.all (fun l => decide l.Nodup) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

private lemma model_card {a : List Cell} (ha : a ∈ pentominoes) : a.toFinset.card = 5 := by
  have h : pentominoes.all (fun a => decide (a.toFinset.card = 5)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

lemma projections_move (b : List Cell) (g : Turn) (t : Cell) :
    Projection.projections (b.map (move g t)) = Projection.projections b := by
  obtain ⟨s,x,y⟩ := g
  let bs := if s then b.map (fun p => (p.2,p.1)) else b
  let bx := if x then bs.map (fun p => (-p.1,p.2)) else bs
  let by' := if y then bx.map (fun p => (p.1,-p.2)) else bx
  have hs : Projection.projections bs = Projection.projections b := by
    cases s <;> simp [bs, Projection.projections_swap]
  have hx : Projection.projections bx = Projection.projections bs := by
    cases x <;> simp [bx, Projection.projections_flipX]
  have hy : Projection.projections by' = Projection.projections bx := by
    cases y <;> simp [by', Projection.projections_flipY]
  have he : b.map (move (s,x,y) t) = by'.map (fun p => (t.1+p.1,t.2+p.2)) := by
    cases s <;> cases x <;> cases y <;>
      simp [bs,bx,by',move,rotate,sign,List.map_map,Function.comp_def] <;> intros <;> rfl
  rw [he, Projection.projections_translate, hy, hx, hs]

lemma packed_congruent {a b : List Cell} (ha : a.Nodup) (hb : b.Nodup)
    (h : congruent a.toFinset b.toFinset) : Projection.packed a = Projection.packed b := by
  obtain ⟨g,t,he⟩ := (congruent_iff_move _ _).mp h
  have hm := List.perm_of_nodup_nodup_toFinset_eq
    (List.Nodup.map (move_injective g t) ha) hb ((finset_map_move a g t).trans he.symm)
  unfold Projection.packed
  rw [← Projection.projections_perm hm, projections_move]

private def cellOrder (a b : Cell) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

private def boardLE : List Cell → List Cell → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a == b then boardLE as bs else cellOrder a b

private def insertCell (x : Cell) : List Cell → List Cell
  | [] => [x]
  | y :: ys => if cellOrder x y then x :: y :: ys else y :: insertCell x ys

private def sortCells : List Cell → List Cell
  | [] => []
  | x :: xs => insertCell x (sortCells xs)

private lemma insertCell_perm (x : Cell) (xs : List Cell) :
    (insertCell x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      unfold insertCell
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortCells_perm (xs : List Cell) : (sortCells xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertCell_perm x (sortCells xs)).trans (List.Perm.cons x ih)

def normalizeWith (g : Turn) (a : List Cell) : List Cell :=
  let r := a.map (rotate g)
  let t : Cell := (-((r.map Prod.fst).min?.getD 0), -((r.map Prod.snd).min?.getD 0))
  sortCells (r.map (t + ·))

private lemma normalizeWith_view (g : Turn) (a : List Cell) :
    ∃ t, (normalizeWith g a).Perm (a.map (move g t)) := by
  let r := a.map (rotate g)
  let t : Cell := (-((r.map Prod.fst).min?.getD 0), -((r.map Prod.snd).min?.getD 0))
  refine ⟨t, ?_⟩
  change (sortCells (r.map (t + ·))).Perm (a.map (move g t))
  have hr : r.map (t + ·) = a.map (move g t) := by
    simp only [r, List.map_map, Function.comp_def]
    rfl
  rw [hr]
  exact sortCells_perm _

private def pickList (a b : List Cell) : List Cell :=
  if boardLE a b then a else b

private lemma pickList_preserves {P : List Cell → Prop} (a b : List Cell) (ha : P a) (hb : P b) :
    P (pickList a b) := by
  unfold pickList
  split <;> assumption

private lemma pickFold_preserves {P : List Cell → Prop} (a : List Cell) (bs : List (List Cell))
    (ha : P a) (hb : ∀ b ∈ bs, P b) : P (bs.foldl pickList a) := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
      exact ih (pickList a b) (pickList_preserves a b ha (hb b (by simp)))
        (fun c hc => hb c (by simp [hc]))

def normalizeBoard (a : List Cell) : List Cell :=
  (turns.map (fun g => normalizeWith g a)).foldl pickList (normalizeWith (false,false,false) a)

private lemma normalizeBoard_view (a : List Cell) :
    ∃ g t, (normalizeBoard a).Perm (a.map (move g t)) := by
  apply pickFold_preserves (P := fun b => ∃ g t, b.Perm (a.map (move g t)))
  · obtain ⟨t,h⟩ := normalizeWith_view (false,false,false) a
    exact ⟨(false,false,false), t,h⟩
  · intro b hb
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,h⟩ := normalizeWith_view g a
    exact ⟨g,t,h⟩

lemma normalizeBoard_congruent (a : List Cell) :
    congruent a.toFinset (normalizeBoard a).toFinset := by
  obtain ⟨g,t,h⟩ := normalizeBoard_view a
  exact (congruent_iff_move _ _).mpr ⟨g,t,
    (List.toFinset_eq_of_perm _ _ h).trans (finset_map_move _ _ _)⟩

lemma normalizeBoard_nodup {a : List Cell} (ha : a.Nodup) : (normalizeBoard a).Nodup := by
  obtain ⟨g,t,h⟩ := normalizeBoard_view a
  exact h.nodup_iff.mpr (List.Nodup.map (move_injective g t) ha)

private lemma placement_view_touch {a b c : List Cell} (hc : c ∈ placements a b) :
    congruent b.toFinset c.toFinset ∧ Touches a.toFinset c.toFinset := by
  obtain ⟨g,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨t,ht,hc⟩ := List.mem_filterMap.mp hc
  have he : c = b.map (move g t) := by
    split at hc
    · contradiction
    · rw [← Option.some.inj hc, List.map_map]
      rfl
  subst c
  refine ⟨(congruent_iff_move _ _).mpr ⟨g,t,finset_map_move _ _ _⟩, ?_⟩
  unfold offsets at ht
  rw [List.mem_eraseDups] at ht
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨r,hr,he⟩ := List.mem_map.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  have hmove : move g t v = q := by rw [← he]; simp [move]
  exact ⟨p, List.mem_toFinset.mpr hp, move g t v,
    List.mem_toFinset.mpr (List.mem_map_of_mem hv), hmove ▸ (neighbors_iff _ _).mp hq⟩

def compactDoubles (a : List Cell) : List (List Cell) :=
  ((placements a a).map (fun b => normalizeBoard (a ++ b))).eraseDups

def compactTriples (a : List Cell) : List (List Cell) :=
  (compactDoubles a).flatMap fun d => (placements d a).map fun c => d ++ c

lemma compactTriples_nodup {a b : List Cell}
    (ha : a.Nodup) (hm : b ∈ compactTriples a) : b.Nodup := by
  obtain ⟨d,hd,hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  unfold compactDoubles at hd
  rw [List.mem_eraseDups] at hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  obtain ⟨hen,hed⟩ := placement_nodup_disjoint he ha
  obtain ⟨hcn,hcd⟩ := placement_nodup_disjoint hc ha
  exact List.nodup_append'.mpr ⟨normalizeBoard_nodup (List.nodup_append'.mpr ⟨ha,hen,hed⟩),hcn,hcd⟩

lemma compactTriples_cover {a b : List Cell} (ha : a.Nodup)
    (hm : b ∈ triplePlacementBoards a) : ∃ c ∈ compactTriples a, congruent b.toFinset c.toFinset := by
  obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  let d := normalizeBoard (a++p)
  have hd : d ∈ compactDoubles a := by
    unfold compactDoubles
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨g,t,hdt⟩ := (congruent_iff_move _ _).mp (normalizeBoard_congruent (a++p))
  obtain ⟨hfactor, htouch⟩ := placement_view_touch hq
  obtain ⟨_,hdisj⟩ := placement_nodup_disjoint hq ha
  have hdisj' : Disjoint (a++p).toFinset q.toFinset :=
    Finset.disjoint_left.mpr fun v hv hv' => hdisj (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
  obtain ⟨g',t',ht'⟩ := (congruent_iff_move _ _).mp
    (congruent_trans hfactor ((congruent_iff_move _ _).mpr ⟨g,t,rfl⟩))
  let r := a.map (move g' t')
  have hr : r ∈ placements d a := by
    apply placement_complete
    · rw [← ht', hdt]
      exact disjoint_image hdisj' g t
    · rw [← ht', hdt]
      exact touches_image htouch g t
  refine ⟨d ++ r, List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,
    (congruent_iff_move _ _).mpr ⟨g,t,?_⟩⟩
  rw [List.toFinset_append, hdt, finset_map_move, ← ht', ← Finset.image_union, ← List.toFinset_append]

lemma compactTriples_complete {f s : Shape} {a : List Cell}
    (hs : polyomino s) (hn : s.card = 15) (hf : f.card = 5) (ht : tiles f s)
    (ha : congruent f a.toFinset) (han : a.Nodup) :
    ∃ cs ∈ compactTriples a, congruent s cs.toFinset := by
  obtain ⟨b,hb,hcon⟩ := triplePlacementBoards_complete hs hn hf ht ha
  obtain ⟨c,hc,hmove⟩ := compactTriples_cover han hb
  exact ⟨c,hc,congruent_trans hcon hmove⟩

def packedBucketLookup (key : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bucket =>
      if bucket = 0 then 0
      else
        let record := bucket &&& 0x7fffffff
        if record >>> 12 == key then record &&& 4095
        else packedBucketLookup key fuel (bucket >>> 31)

def tilingLabels (mask : ℕ) : List (List Cell) :=
  ((pentominoes.zipIdx).filter (fun tagged => mask.testBit tagged.2)).map Prod.fst

def boardMask (table : ℕ → ℕ) (b : List Cell) : ℕ :=
  let key := Projection.packed b
  packedBucketLookup (key / 8192) 16 (table (key % 8192))

def prunedTriominoes (b : List Cell) : List (List Cell) :=
  if A380455Color.balancedCheck b then
    triominoes.filter (fun a => tileCheck a b)
  else
    [[(0, 0), (0, 1), (1, 0)]]

private theorem mem_prunedTriominoes {b m : List Cell} (hb : b.Nodup)
    (hm : m ∈ triominoes) (ht : tiles m.toFinset b.toFinset) :
    m ∈ prunedTriominoes b := by
  by_cases hbal : A380455Color.balancedCheck b = true
  · rw [prunedTriominoes, if_pos hbal]
    apply List.mem_filter.mpr
    refine ⟨hm, tileCheck_complete ?_ ht⟩
    intro he
    subst m
    have hnil : ([] : List Cell) ∉ triominoes := by decide +kernel
    exact hnil hm
  · rw [prunedTriominoes, if_neg hbal]
    have hlist : triominoes =
        [[(0, 0), (0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]] := by decide +kernel
    rw [hlist] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · exfalso
      subst m
      have hbar : ([(0, 0), (0, 1), (0, 2)] : List Cell).toFinset =
          A380455Color.bar := by decide +kernel
      rw [hbar] at ht
      exact hbal (A380455Color.balancedCheck_complete hb ht)
    · exact hm


/-- Counts the three residues of the second diagonal. -/
def balancedMinusCheck (b : List Cell) : Bool :=
  A380455Color.balancedCheck (b.map fun p => (p.1, -p.2))

theorem balancedMinus_complete {b : List Cell} (hb : b.Nodup)
    (ht : tiles A380455Color.bar b.toFinset) : balancedMinusCheck b = true := by
  let g : Turn := (false, false, true)
  let f := move g (0, 0)
  have hf : f = (fun p : Cell => (p.1, -p.2)) := by
    funext p
    rcases p with ⟨x, y⟩
    simp [f, g, move, rotate, sign]
  unfold balancedMinusCheck
  rw [← hf]
  apply A380455Color.balancedCheck_complete (hb.map (move_injective g (0, 0)))
  rw [finset_map_move]
  exact tiles_image ht g (0, 0)


private def straightTriomino : List Cell := [(0,0),(0,1),(0,2)]
private def elbowTriomino : List Cell := [(0,0),(0,1),(1,0)]

private lemma triominoes_eq_straight_elbow : triominoes = [straightTriomino, elbowTriomino] := by
  decide +kernel

private def stripeBoard : List Cell :=
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(1,5),
    (2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem stripeBoard_lCheck : tileCheck elbowTriomino stripeBoard = false := by
  decide +kernel

private lemma stripeBoard_not_elbow {b : List Cell} (hb : normalizeBoard b = stripeBoard) :
    ¬ tiles elbowTriomino.toFinset b.toFinset := by
  intro ht
  obtain ⟨g, t, he⟩ := (congruent_iff_move _ _).mp (normalizeBoard_congruent b)
  have hh := tiles_image ht g t
  rw [← he, hb] at hh
  have hd := tileCheck_complete (a := elbowTriomino) (b := stripeBoard) (by decide) hh
  rw [stripeBoard_lCheck] at hd
  contradiction

/-- A conservative list of triomino factors, with two geometric pruning tests. -/
def stripeTriominoes (b : List Cell) : List (List Cell) :=
  if A380455Color.balancedCheck b then
    if balancedMinusCheck b then
      if normalizeBoard b == stripeBoard then [straightTriomino] else prunedTriominoes b
    else [elbowTriomino]
  else prunedTriominoes b

private theorem mem_stripeTriominoes {b m : List Cell} (hb : b.Nodup)
    (hm : m ∈ triominoes) (ht : tiles m.toFinset b.toFinset) : m ∈ stripeTriominoes b := by
  by_cases hbal : A380455Color.balancedCheck b = true
  · by_cases hminus : balancedMinusCheck b = true
    · by_cases hnorm : normalizeBoard b = stripeBoard
      · simp only [stripeTriominoes, hbal, hminus, hnorm, beq_self_eq_true, if_true]
        rw [triominoes_eq_straight_elbow] at hm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl
        · simp
        · exact False.elim (stripeBoard_not_elbow hnorm ht)
      · simpa [stripeTriominoes, hbal, hminus, hnorm] using mem_prunedTriominoes hb hm ht
    · simp only [stripeTriominoes, hbal, if_true, hminus]
      rw [triominoes_eq_straight_elbow] at hm
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · exfalso
        have hbar : straightTriomino.toFinset = A380455Color.bar := by decide +kernel
        rw [hbar] at ht
        exact hminus (balancedMinus_complete hb ht)
      · simp
  · simpa [stripeTriominoes, hbal] using mem_prunedTriominoes hb hm ht

def multiBoundsCheck (mask : ℕ) (b : List Cell) : Bool :=
  decide ((stripeTriominoes b ++ tilingLabels mask).length ≤ 3) || boardCheck b

def rowBoundsCheck (mask label : ℕ) (b : List Cell) : Bool :=
  (mask == (1 <<< label)) || multiBoundsCheck mask b

def packedRowCheck (table : ℕ → ℕ) (tagged : List Cell × ℕ) : Bool :=
  (compactTriples tagged.1).all fun b =>
    let mask := boardMask table b
    mask.testBit tagged.2 && rowBoundsCheck mask tagged.2 b

lemma left_packedRowCheck {table : ℕ → ℕ} {tagged : List Cell × ℕ} {b : List Cell}
    (h : packedRowCheck table tagged = true) (hb : b ∈ compactTriples tagged.1) :
    (boardMask table b).testBit tagged.2 = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)).1

lemma labelled_of_tiles {table : ℕ → ℕ} (hcheck : (pentominoes.zipIdx).all (packedRowCheck table) = true)
    {a b m : List Cell} {s : Shape} (ha : a ∈ pentominoes)
    (hb : b ∈ compactTriples a) (hs : polyomino s) (hn : s.card = 15)
    (hbs : congruent s b.toFinset) (hm : m ∈ pentominoes)
    (ht : tiles m.toFinset b.toFinset) : m ∈ tilingLabels (boardMask table b) := by
  obtain ⟨g, t, hmove⟩ := (congruent_iff_move _ _).mp (congruent_symm hbs)
  have hts : tiles m.toFinset s := hmove.symm ▸ tiles_image ht g t
  have hrefl : congruent m.toFinset m.toFinset := by
    refine (congruent_iff_move _ _).mpr ⟨(false,false,false),0,?_⟩
    have hid : move (false,false,false) 0 = id := by funext p; simp [move, rotate, sign]
    rw [hid, Finset.image_id]
  obtain ⟨c, hc, hsc⟩ := compactTriples_complete hs hn (model_card hm) hts hrefl (model_nodup hm)
  have hk := packed_congruent (compactTriples_nodup (model_nodup ha) hb) (compactTriples_nodup (model_nodup hm) hc)
    (congruent_trans (congruent_symm hbs) hsc)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  have hmidx : (m,n) ∈ pentominoes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hn
  have hflag := left_packedRowCheck (List.all_eq_true.mp hcheck (m,n) hmidx) hc
  unfold tilingLabels
  apply List.mem_map.mpr
  refine ⟨(m,n), List.mem_filter.mpr ⟨hmidx, ?_⟩, rfl⟩
  simpa only [boardMask, hk] using hflag


private lemma admissibleModels_congruent {a b : Shape} (h : congruent a b) :
    admissibleModels a = admissibleModels b := by
  obtain ⟨g,t,ht⟩ := (congruent_iff_move _ _).mp h
  obtain ⟨g',t',ht'⟩ := (congruent_iff_move _ _).mp (congruent_symm h)
  ext m
  simp only [mem_admissibleModels]
  exact and_congr_right (fun _ => ⟨fun hd => ht.symm ▸ tiles_image hd g t,
    fun hd => ht'.symm ▸ tiles_image hd g' t'⟩)

private lemma singleton_mask_labels {mask i : ℕ} (hi : i < 12)
    (hm : (mask == (1 <<< i)) = true) : (tilingLabels mask).length ≤ 1 := by
  have hs : ∀ j : Fin 12, (tilingLabels (1 <<< j.val)).length ≤ 1 := by decide +kernel
  rw [beq_iff_eq.mp hm]
  exact hs ⟨i,hi⟩

lemma packedCensus {table : ℕ → ℕ}
    (checked : (pentominoes.zipIdx).all (packedRowCheck table) = true) :
    OMA.R_oeis_a380455_R1.H2 := by
  apply bound_with_finite_boards
  intro a ha raw hraw s hs hn hsraw
  obtain ⟨b, hb, hmove⟩ := compactTriples_cover (model_nodup ha) hraw
  rw [admissibleModels_congruent hmove]
  have hsb := congruent_trans hsraw hmove
  obtain ⟨n, hnidx⟩ := List.mem_iff_getElem?.mp ha
  have hidx : (a,n) ∈ pentominoes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hnidx
  have hrow := List.all_eq_true.mp checked (a,n) hidx
  have hresult := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrow b hb)).2
  have hbNodup := compactTriples_nodup (model_nodup ha) hb
  have cap_count (small : List (List Cell))
      (hsmall : ∀ m ∈ triominoes, tiles m.toFinset b.toFinset → m ∈ small)
      (hcount : (small ++ tilingLabels (boardMask table b)).length ≤ 3) :
      (admissibleModels b.toFinset).card ≤ 3 := by
    let guesses := small ++ tilingLabels (boardMask table b)
    refine le_trans (Finset.card_le_card (t := guesses.toFinset) ?_)
      (le_trans (List.toFinset_card_le _) hcount)
    intro m hm
    obtain ⟨hlist, ht⟩ := mem_admissibleModels.mp hm
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hlist with htria | hpenta
    · exact List.mem_append_left _ (hsmall m htria ht)
    · exact List.mem_append_right _ (labelled_of_tiles checked ha hb hs hn hsb hpenta ht)
  rcases Bool.or_eq_true_iff.mp hresult with hsingle | hmore
  · have hnlt : n < 12 := (List.mem_zipIdx' hidx).1
    have hp := singleton_mask_labels hnlt hsingle
    apply cap_count triominoes (fun _ hm _ => hm)
    rw [List.length_append]
    have ht : triominoes.length = 2 := by decide +kernel
    omega
  · rcases Bool.or_eq_true_iff.mp hmore with hshort | hfull
    · exact cap_count (stripeTriominoes b)
        (fun _ hm ht => mem_stripeTriominoes hbNodup hm ht) (of_decide_eq_true hshort)
    · exact boardCheck_sound hfull


end PolyominoH2

namespace OMA.PolyominoProjection

def encode (xs : List ℤ) (base : ℤ) : ℕ :=
  (xs.map (fun x => 1 <<< (4 * (x - base).toNat))).sum

def lower (xs : List ℤ) : ℤ := xs.min?.getD 0

def upper (xs : List ℤ) : ℤ := xs.max?.getD 0

structure Summary where
  least : ℤ
  greatest : ℤ
  rising : ℕ
  falling : ℕ

def summarize (xs : List ℤ) : Summary :=
  ⟨lower xs, upper xs, encode xs (lower xs), encode (xs.map (- ·)) (-upper xs)⟩

def Summary.combine (a b : Summary) (shift : ℤ) : Summary :=
  let lo := min a.least (shift + b.least)
  let hi := max a.greatest (shift + b.greatest)
  ⟨lo, hi,
    (a.rising <<< (4 * (a.least - lo).toNat)) +
      (b.rising <<< (4 * (shift + b.least - lo).toNat)),
    (a.falling <<< (4 * (hi - a.greatest).toNat)) +
      (b.falling <<< (4 * (hi - (shift + b.greatest)).toNat))⟩

def Summary.key (s : Summary) : ℕ := min s.rising s.falling

private theorem sum_shift (xs : List ℕ) (d : ℕ) :
    (xs.map (· <<< d)).sum = xs.sum <<< d := by
  simp only [Nat.shiftLeft_eq]
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem encode_rebase (xs : List ℤ) {a b : ℤ} (hab : a ≤ b)
    (hb : ∀ x ∈ xs, b ≤ x) :
    encode xs a = encode xs b <<< (4 * (b - a).toNat) := by
  unfold encode
  rw [← sum_shift, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have he : x - a = (x - b) + (b - a) := by omega
  rw [Function.comp_apply, ← Nat.shiftLeft_add, he,
    Int.toNat_add (sub_nonneg.mpr (hb x hx)) (sub_nonneg.mpr hab), Nat.mul_add]

private theorem encode_append (xs ys : List ℤ) (base : ℤ) :
    encode (xs ++ ys) base = encode xs base + encode ys base := by
  simp [encode]

private theorem encode_translate (xs : List ℤ) (t base : ℤ) :
    encode (xs.map (t + ·)) (t + base) = encode xs base := by
  unfold encode
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (1 : ℕ) <<< (4 * ((t + x) - (t + base)).toNat) = _
  rw [show (t + x) - (t + base) = x - base by omega]

private theorem lower_spec {xs : List ℤ} (hx : xs ≠ []) :
    lower xs ∈ xs ∧ ∀ x ∈ xs, lower xs ≤ x := by
  cases he : xs.min? with
  | none =>
    have hs := List.isSome_min?_of_ne_nil hx
    simp [he] at hs
  | some a => simpa [lower, he] using List.min?_eq_some_iff.mp he

private theorem upper_spec {xs : List ℤ} (hx : xs ≠ []) :
    upper xs ∈ xs ∧ ∀ x ∈ xs, x ≤ upper xs := by
  cases he : xs.max? with
  | none =>
    have hs := List.isSome_max?_of_ne_nil hx
    simp [he] at hs
  | some a => simpa [upper, he] using List.max?_eq_some_iff.mp he

private theorem lower_join {xs ys : List ℤ} (hx : xs ≠ []) (hy : ys ≠ []) (t : ℤ) :
    lower (xs ++ ys.map (t + ·)) = min (lower xs) (t + lower ys) := by
  have hxs := lower_spec hx
  have hys := lower_spec hy
  change (xs ++ ys.map (t + ·)).min?.getD 0 = _
  suffices hr : (xs ++ ys.map (t + ·)).min? = some (min (lower xs) (t + lower ys)) by
    rw [hr, Option.getD_some]
  apply List.min?_eq_some_iff.mpr
  constructor
  · by_cases h : lower xs ≤ t + lower ys
    · rw [min_eq_left h]
      exact List.mem_append_left _ hxs.1
    · rw [min_eq_right (le_of_not_ge h)]
      exact List.mem_append_right _ (List.mem_map_of_mem hys.1)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (min_le_left _ _).trans (hxs.2 a ha)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hb' : t + lower ys ≤ t + b := by have := hys.2 b hb; omega
      exact (min_le_right _ _).trans hb'

private theorem upper_join {xs ys : List ℤ} (hx : xs ≠ []) (hy : ys ≠ []) (t : ℤ) :
    upper (xs ++ ys.map (t + ·)) = max (upper xs) (t + upper ys) := by
  have hxs := upper_spec hx
  have hys := upper_spec hy
  change (xs ++ ys.map (t + ·)).max?.getD 0 = _
  suffices hr : (xs ++ ys.map (t + ·)).max? = some (max (upper xs) (t + upper ys)) by
    rw [hr, Option.getD_some]
  apply List.max?_eq_some_iff.mpr
  constructor
  · by_cases h : t + upper ys ≤ upper xs
    · rw [max_eq_left h]
      exact List.mem_append_left _ hxs.1
    · rw [max_eq_right (le_of_not_ge h)]
      exact List.mem_append_right _ (List.mem_map_of_mem hys.1)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hxs.2 a ha).trans (le_max_left _ _)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hb' : t + b ≤ t + upper ys := by have := hys.2 b hb; omega
      exact hb'.trans (le_max_right _ _)

private theorem negative_lower_bound {xs : List ℤ} (hx : xs ≠ []) :
    ∀ x ∈ xs.map (- ·), -upper xs ≤ x := by
  intro a ha
  obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp ha
  exact neg_le_neg ((upper_spec hx).2 x hxmem)

theorem summarize_join {xs ys : List ℤ} (hx : xs ≠ []) (hy : ys ≠ []) (t : ℤ) :
    summarize (xs ++ ys.map (t + ·)) = (summarize xs).combine (summarize ys) t := by
  let lo := min (lower xs) (t + lower ys)
  let hi := max (upper xs) (t + upper ys)
  have hleft := encode_rebase xs (min_le_left (lower xs) (t + lower ys)) (lower_spec hx).2
  have hyshift : ∀ x ∈ ys.map (t + ·), t + lower ys ≤ x := by
    intro a ha
    obtain ⟨y, hymem, rfl⟩ := List.mem_map.mp ha
    have := (lower_spec hy).2 y hymem
    omega
  have hright := encode_rebase (ys.map (t + ·)) (min_le_right (lower xs) (t + lower ys)) hyshift
  rw [encode_translate] at hright
  have hs : (xs ++ ys.map (t + ·)).map (- ·) =
      xs.map (- ·) ++ (ys.map (- ·)).map (-t + ·) := by
    simp [List.map_map, Function.comp_def, add_comm]
  have hrevleft := encode_rebase (xs.map (- ·))
    (neg_le_neg (le_max_left (upper xs) (t + upper ys))) (negative_lower_bound hx)
  have hyrevshift : ∀ x ∈ (ys.map (- ·)).map (-t + ·), -t + -upper ys ≤ x := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := negative_lower_bound hy b hb
    omega
  have hhib : -hi ≤ -t + -upper ys := by
    have h := le_max_right (upper xs) (t + upper ys)
    change t + upper ys ≤ hi at h
    omega
  have hrevright := encode_rebase ((ys.map (- ·)).map (-t + ·)) hhib hyrevshift
  rw [encode_translate] at hrevright
  have hlexp : -upper xs - -hi = hi - upper xs := by omega
  have hrexp : -t + -upper ys - -hi = hi - (t + upper ys) := by omega
  simp only [summarize, Summary.combine, lower_join hx hy, upper_join hx hy, hs, encode_append]
  change Summary.mk lo hi (encode xs lo + encode (ys.map (t + ·)) lo)
      (encode (xs.map (- ·)) (-hi) + encode ((ys.map (- ·)).map (-t + ·)) (-hi)) = _
  rw [hleft, hright, hrevleft, hrevright, hlexp, hrexp]

private theorem negative_lower {xs : List ℤ} (hx : xs ≠ []) :
    lower (xs.map (- ·)) = -upper xs := by
  unfold lower
  suffices h : (xs.map (- ·)).min? = some (-upper xs) by rw [h, Option.getD_some]
  exact List.min?_eq_some_iff.mpr
    ⟨List.mem_map_of_mem (upper_spec hx).1, negative_lower_bound hx⟩

theorem summary_key {xs : List ℤ} (hx : xs ≠ []) :
    (summarize xs).key = min (encode xs (lower xs))
      (encode (xs.map (- ·)) (lower (xs.map (- ·)))) := by
  rw [negative_lower hx]
  rfl

end OMA.PolyominoProjection

namespace OMA.PolyominoProjection

abbrev Cell := ℤ × ℤ

structure FourSummary where
  x : Summary
  y : Summary
  plus : Summary
  minus : Summary

def fourSummarize (b : List Cell) : FourSummary :=
  ⟨summarize (b.map Prod.fst),summarize (b.map Prod.snd),
    summarize (b.map (fun p => p.1+p.2)),summarize (b.map (fun p => p.1-p.2))⟩

def FourSummary.combine (a b : FourSummary) (offset : Cell) : FourSummary :=
  ⟨a.x.combine b.x offset.1,a.y.combine b.y offset.2,
    a.plus.combine b.plus (offset.1+offset.2),
    a.minus.combine b.minus (offset.1-offset.2)⟩

def FourSummary.projections (s : FourSummary) : (ℕ×ℕ)×(ℕ×ℕ) :=
  (Projection.sortedPair s.x.key s.y.key,Projection.sortedPair s.plus.key s.minus.key)

def FourSummary.packed (s : FourSummary) : ℕ :=
  let k := s.projections
  (1000003*k.1.1+1000033*k.1.2+1000037*k.2.1+1000039*k.2.2)%4294967291

lemma map_nonempty {α β : Type*} (f : α → β) {xs : List α} (h : xs ≠ []) :
    xs.map f ≠ [] := by simpa using h

lemma summarize_axis_join (f : Cell → ℤ)
    (hadd : ∀ a b, f (a+b)=f a+f b)
    {d r : List Cell} (hd : d ≠ []) (hr : r ≠ []) (offset : Cell) :
    summarize ((d ++ r.map (offset+·)).map f) =
      (summarize (d.map f)).combine (summarize (r.map f)) (f offset) := by
  have he : (d ++ r.map (offset+·)).map f =
      d.map f ++ (r.map f).map (f offset+·) := by
    simp only [List.map_append,List.map_map,Function.comp_def,hadd]
  rw [he]
  exact summarize_join (map_nonempty f hd) (map_nonempty f hr) (f offset)

theorem fourSummarize_join {d r : List Cell} (hd : d ≠ []) (hr : r ≠ [])
    (offset : Cell) :
    fourSummarize (d ++ r.map (offset+·)) =
      (fourSummarize d).combine (fourSummarize r) offset := by
  have hx := summarize_axis_join Prod.fst (fun a b => rfl) hd hr offset
  have hy := summarize_axis_join Prod.snd (fun a b => rfl) hd hr offset
  have hp := summarize_axis_join (fun p => p.1+p.2) (by intro a b; dsimp; omega) hd hr offset
  have hm := summarize_axis_join (fun p => p.1-p.2) (by intro a b; dsimp; omega) hd hr offset
  unfold fourSummarize FourSummary.combine
  rw [hx,hy,hp,hm]

lemma summarize_key_proj {xs : List ℤ} (h : xs ≠ []) :
    (summarize xs).key = Projection.proj xs := by
  simpa only [Projection.proj,Projection.raw,encode,lower] using summary_key h

theorem fourSummarize_packed {b : List Cell} (hb : b ≠ []) :
    (fourSummarize b).packed = Projection.packed b := by
  have hx := summarize_key_proj (map_nonempty Prod.fst hb)
  have hy := summarize_key_proj (map_nonempty Prod.snd hb)
  have hp := summarize_key_proj (map_nonempty (fun p : Cell => p.1+p.2) hb)
  have hm := summarize_key_proj (map_nonempty (fun p : Cell => p.1-p.2) hb)
  unfold FourSummary.packed FourSummary.projections Projection.packed Projection.projections fourSummarize
  simp only [hx,hy,hp,hm]

theorem combined_packed_eq {d r : List Cell} (hd : d ≠ []) (hr : r ≠ [])
    (offset : Cell) :
    ((fourSummarize d).combine (fourSummarize r) offset).packed =
      Projection.packed (d ++ r.map (offset+·)) := by
  rw [←fourSummarize_join hd hr]
  apply fourSummarize_packed
  intro he
  exact hd (List.append_eq_nil_iff.mp he).1

end OMA.PolyominoProjection


namespace OMA.PolyominoCached
open OMA.PolyominoProjection PolyominoH2

abbrev Cell := PolyominoH2.Cell

def baselineCheck (lookup : ℕ → ℕ) (fallback : List Cell → Bool)
    (tagged : List Cell × ℕ) (d : List Cell) : Bool :=
  (placements d tagged.1).all fun c =>
    let b := d ++ c
    let mask := lookup (Projection.packed b)
    mask.testBit tagged.2 && ((mask == (1 <<< tagged.2)) || fallback b)

def placementCheck (lookup : ℕ → ℕ) (fallback : List Cell → Bool) (index : ℕ)
    (sd sr : FourSummary) (d r : List Cell) (offset : Cell) : Bool :=
  let mask := lookup ((sd.combine sr offset).packed)
  mask.testBit index && ((mask == (1 <<< index)) || fallback (d ++ r.map (offset+·)))

def preparedRotations (a : List Cell) : List (List Cell × FourSummary) :=
  turns.map fun g =>
    let r := a.map (rotate g)
    (r,fourSummarize r)

def cachedPrepared (lookup : ℕ → ℕ) (fallback : List Cell → Bool) (index : ℕ)
    (prepared : List (List Cell × FourSummary)) (d : List Cell) : Bool :=
  let sd := fourSummarize d
  prepared.all fun rs =>
    let mb := overlapBitmap d rs.1
    (fastOffsets d rs.1).all fun offset =>
      if overlapWithBitmap d rs.1 mb offset then true
      else placementCheck lookup fallback index sd rs.2 d rs.1 offset

def cachedCheck (lookup : ℕ → ℕ) (fallback : List Cell → Bool)
    (tagged : List Cell × ℕ) (d : List Cell) : Bool :=
  cachedPrepared lookup fallback tagged.2 (preparedRotations tagged.1) d

lemma placementCheck_eq (lookup : ℕ → ℕ) (fallback : List Cell → Bool) (index : ℕ)
    {d r : List Cell} (hd : d ≠ []) (hr : r ≠ []) (offset : Cell) :
    placementCheck lookup fallback index (fourSummarize d) (fourSummarize r) d r offset =
      (let b := d ++ r.map (offset+·)
       let mask := lookup (Projection.packed b)
       mask.testBit index && ((mask == (1 <<< index)) || fallback b)) := by
  unfold placementCheck
  rw [combined_packed_eq hd hr offset]

theorem cached_eq (lookup : ℕ → ℕ) (fallback : List Cell → Bool)
    (tagged : List Cell × ℕ) (d : List Cell)
    (ha : tagged.1 ≠ []) (hd : d ≠ []) :
    baselineCheck lookup fallback tagged d = cachedCheck lookup fallback tagged d := by
  unfold baselineCheck placements cachedCheck cachedPrepared preparedRotations
  simp only [List.all_flatMap,List.all_filterMap,List.all_map]
  apply List.all_congr rfl
  intro g
  simp only [Function.comp_apply]
  rw [all_fastOffsets]
  apply List.all_congr rfl
  intro offset
  rw [overlapWithBitmap_eq]
  cases he : (tagged.1.map (rotate g)).any (fun q => d.contains (offset+q)) with
  | false =>
    simp only [he,Bool.false_eq_true,ite_false]
    exact (placementCheck_eq lookup fallback tagged.2 hd
      (OMA.PolyominoProjection.map_nonempty (rotate g) ha) offset).symm
  | true =>
    simp only [he,ite_true]

end OMA.PolyominoCached

namespace PolyominoH2
/- Finite lookup data. The row checks verify its use on all placements. -/
/- The lookup selects one packed page. Each page stores 17 byte offsets
   followed by bucket data in consecutive 31-bit records. -/
private def bucketPage (page : ℕ) : ℕ :=
  if Nat.ble 256 page then
    if Nat.ble 384 page then
      if Nat.ble 448 page then
        if Nat.ble 480 page then
          if Nat.ble 496 page then
            if Nat.ble 504 page then
              if Nat.ble 508 page then
                if Nat.ble 510 page then
                  if Nat.ble 511 page then
                    0xbfe161014ac8000a48818011276600412ea400419e901025a0104044b2100279a2a0803571008051ad8800602a008a1f4e0086038808071f00026602b008c45ba20169c64012803f0023425c08031c5e101571144029cfb0014f9d2080f4ce2011ddfcc011428b0027c8a00023502e0083eda440197a084013289002a81f62010b1e400848938404f6a30803a9a00204714001396e70025e508008569940059c0d0802d05b08051d7800896012004a4a60010e7db20001118080e73a6004b9758013ea2a8403c5c5004472120106723808014fc8046e88d040431ca010303bc20058180020328f0043c36302d2724211e1c1916130c0a050400
                  else
                    0x1cbb48202bb35801497ca0087c43a100dbc7c009a19d8027ee79080e7a180059d42820316858015807d080a494210111224011842b90027db30020539c00972d4c20275ac80813ea2002ded220052eb89001f66b00107fcf0042f5e21002ce5400806c80807d225004d655e0810ab98201a870040109ce080fbb74005bec30023557380163b74004a02de1008f284008cc028027302c002c5c5a008f26ac02188a3001239ef1002a6c6801fd0bc00a3db22003414f100659f20041a3c80221504001726af002b120a0054a82c008b9cc0100b364080f5520005d279c00a0f7e8400d75b004067f0005c4ccc00aeb9e0025701b0022cbb80101721c403ce660806e565008c3c662002bc8c80218042001d80810047413a3734302d28211b1615100b060200
                else
                  if Nat.ble 509 page then
                    0xaa398008ed7ac4009a4708024692080f8fa20056ba9c021bc700800cea9040dcef600991f94023131d04007e8c0800f1de005c0384103373f81044d0d002349220104f7300107a0d80471b83008e2770101b53a8402c3358044b7910808b91a100af8f0400eda08800fa6b100be2722013b040013cad00805870804084a76008b7fec008daae8807a3bc002c943a20177cb8202edc28045d1d70208cb62004f28a42012e0c8400ff8e00477698008df5b010047088407f8eb080d9c8e009d287d00370b700469be0100c78aa008e1910202c928040555fb40071c8e009cf17c011f5aa0020b3d50103c3938342f2924201e1918100d0b060300
                  else
                    0x6de40004010940433c780025241610078cd01008bc1c2006b88001099e2002ee1c4201cc1542004e318016a602002de77420186e60009fc64a0008972080fc976101dd850022c03580434b131003c3e0008cfd680093e2c8027cc08004b9b440052abbc40249d48800b3f1002877d4100ecd1440162df840091c2002fbe12009a5ba801320ec84055d74400663920104bf4c02151090021a04a2000d51e005cc550203537200228c67100aa396008afa6c01155e88803b4aa100302e28252424201b1914100a0704010100
              else
                if Nat.ble 506 page then
                  if Nat.ble 507 page then
                    0x6f1de200a86bc013ef2a8807bc47080e11f6011747fc022373004050af710091eb2100aaf10008c8530014170d0047abd22002c87040025110016afe8004d02de0058eee400ad61080143fab008409dc00829c7c00839b680400ec1004a06e000887fb0008cd5084001394002f172e009ccec8202c6080401adec1001aed200921da42012af70400101e002c456a201519c402238ac801310af00422a94401cbfa400a34bd0011e80a0042c35620132b44009f48c801384c708006d3e009f949400ae616004586a51001d066200fd9f802131758010c6ec010d432e0212c1bc008fdb082078fcb0043c3a35312d24201b18130f0d0b07040100
                  else
                    0xec7c0200d78bc0095f9200424a9e1002998c201b7538803321d04054bde08096b800213fb700090d0784015c30004733b6101379400422a0b004425550047f39c004f6f8802151b180429d760809ae68010d6fd84001a6a8023ec384006475e200b1118004cd830400e417100d13fa0215760d00375fd9005b1fd020b3bec2005d3ac023573e8046954b20095412100626d42032c440803a202400d7b3610109778008d8300107ff89080618060402e5201003e4a0807e1a6004b691e004acd70201268880221bc2008342f2b282722201d1816120e0c09050400
                else
                  if Nat.ble 505 page then
                    0x1e8e5800776ae0206215c004c1e4c0054c5c401286e08046cbe8002b549c10126c2440206d8802377020800be24100b19300207b7d8207cd4e400d531c040e80702035f55080023b7008f4f280054e4301027fe70043c2c02006f1c6010720d5000620a8010a1b4400c3e60009356844021d4280430e70008db7dc0114c390011540908052e5a00856d540081547500143c58022422c100404880081385c009895c0042001508007e4a201e4368023a8030015a58a0208f0ce010750041005a9580105bc508009444201f6794203a53f0016b338020cd99200590850011dfe08403b1c6080717fe010db0f0201abee8402dddd0043f393833312e2c24201d1a1613120b0800
                  else
                    0x389fd004604861008e51008116958020c864001679d210083cd6100f254c403f63080216c75200e9c861003430c00b9320040696df002adf2000553b1c022a3f50802c8d3004542340102cdb000bf8858044f9590022318c009e84040230d7a04060dd9100669e8100b39b0202dea484048219020765b02001e86400aff468015629f400abacc80142a6840386ff8104026908017fa80096f090009f1b9a002cabf00816df6081410644011bbe2001aeac1007084a040a7ab8203685f0045b4fb00463876008b64040105a4d04006633020dec1a010fb458021a3348802f25b4001bf76008287f840362fb0010ef9b0083e393634322a27221e1a1713100e080200
            else
              if Nat.ble 500 page then
                if Nat.ble 502 page then
                  if Nat.ble 503 page then
                    0x12b1ec01194c68400e949080eab5a04102e30009f1fb0023217500421a74004f3fdc401774b8042dd00080c2102201a017c01220fe04029eca04002b60009aa7c00227f540401872010000228005cf38008237f100237046010e97ee20171388202a5f70014101f2005644c2000fa3c202441d802168cb080223e00402f5ec20197ea8402caa0004c3f4e010fd15020142c98807f1ae400e683c101c9e3801156d3801286890403b3660097666c2019f45804315fb0022f2e2c2724231f1d1b18120e0c0c090300
                  else
                    0x60487100b4a52041430fc00a73cb8022f2930080f948009aadf800afdf180213247004121f8008106cc20271f70404e2fa0807be26004b85a400b83f78805a21f0803eca8009e9fa00130297840444e108084536004f5538081e12e0800d39f004c369620172bd00229f608022757d100ae37c0094b6a400a77fd00237dbe004b2fc6004cfe440097ada80175a74008cd304005555c40124a8200145c26080585f21008d950203a9160022bc810203de1a009fdbdc022e707080552a50049a17020123124008263d00171325002a7c4c0048af90400d6618020ce5c00239332e2a272424201c18150f0e0b070500
                else
                  if Nat.ble 501 page then
                    0x1fef0840381b18015540e004a3126004d955000b9af58802c2bc01051d742005eed000aa56080138b9e0027b642100badc00096856080101b90040ea08101ccbb000af44100410ef6004dff70009b47a80135ad304047a7000438a26400557e0103b9df0802b50b002210b20090e498011fbcf8803f2a510072f7820062150400b45e0801637a080ee1c6005d7e108037e748015fd1c100abaa4008eb5c440112150010a17e10012f7620006e48402d1b98044d2fc0084deb02005a2f440015e48017f18a002dcb920058d4c0202b240840503fa1009f426008faf4c008325300100572004b1df6011f32ec00ba512001473870101f958004a2078200f651004137dd080433e3a383331302a272016110807030000
                  else
                    0x1399a8401d8fc80472724100817e0100abd7c200ffbc0020d9d5002163262011ce9400a2a99080423aa008599ca00931064202318a0013f7b5400301d02002d66c02369dc08055b510089643e00455e6840006d620073a3f0021512c005bd1d00435c7280238c31004db31c20185e3c80244150013c2f10405ce78101532f440195f20022c03f088fa9de041d46b400b1d0d0025e042002a17ee021376340114bec801283d1010f71d60416d3b401378dd8406b15600284d141015373402259b3040467eb08074c52010933e402004b68017c0da080b5e6400539c34022188700421f3e0082a22c00804f9c00b7e5c8040de642003f3d37332e2e2927241f1c14120f090200
              else
                if Nat.ble 498 page then
                  if Nat.ble 499 page then
                    0x21ef001089c58008c09d080682270807c5f2100f3364401cade0401703b080101a4201cd7800834ab102058040400a6f42004a93f00139ff50805add40049a106200e54d4401c28780113da500427a3610192b74012ea548802b10600277028005a95b4202c47780222bbf0083532a0804f4240201a540020064d002d88bc005a87e0021ddd388038ec700436d840056907840189da0046b6ff00249b9a0080bedc203eb1708043f7400251d3e004957ec008a83400224f99002302f2d2b2723221b1817100b0906060100
                  else
                    0x1973e420329488045596900807a041000aa88083533e8012665f008de9b0011ba3dc102ca640022374100221b2e0043c4a80201c2300234ce000462b7610063b0c00908a080212ab5080254e00083e24c2038ea80044335e02079728010e6550011b6330407e3a90806cd6e010ab5c80107b8d8803a5f100271e400089668040027d700477d86080b439420076eb8400c49f0045cb18008c1cce1004b54c01364c608046eed008b76fe20142ebc400e00180112b040800020a005e92440087090802096f2008332e2c2825221e1915110d0c0b0a080300
                else
                  if Nat.ble 497 page then
                    0x7fb48008fedbe200e6ddc00b7f09002471ee080813724009bb34010d42e8026fb500023530e0096af2001278188401d2af100f2bda8011b37c00955fb0801d4a9080ea736008de1a5000e7ce88075e78008e0ef2201b9d8c022b29580424e3208043f3810080bc900004fd01042661200dae6c201781cc40172b48010e3b61001ad9e005ede0000bda9f80215eaf1007ad5c10154afc401d47c00408ada004621f0004aa629003cea088054b1f0808976e10056f4402389ae81058fec080b16d40054b78400a64df88040b8300235322d2b2824211e191813100f0c0a0600
                  else
                    0x27b078406b5e9100afc942010683c402fe27840552a00048a0520091235c2018dc2004152120082661c01024878012b49c80243b1c0807405a100bf7b401133970401922700413ff4009189a4008ac120400e65a080c87f2101d7ae0403a66c002585e900489e700090065c008664c0407d458080e799c00492d6c400124e002315bb0802e4e600817ee42038cb080235da5004a361a201031e4021d71a001371e00020d634009e424c403c36f10074a790049fd8e008aa9fc0128aa6880129e3008c280e0115c5f4022238b8013ea9b0083c928005fde6c023dbbf002147310083a39362e2724231d1916140f0a08060300
          else
            if Nat.ble 488 page then
              if Nat.ble 492 page then
                if Nat.ble 494 page then
                  if Nat.ble 495 page then
                    0x2fee608041194008233d2011cca4800b601c8105ab25002abf26005bf750013228888019cce0802d384021d02d84033117002545b5004748f8081f4808011915600421f4300239b8e201feab88038cc70025dc0b040b630c1003e0080106dcf8400a39a40052d4480064fe84002e7f88074dab080e93ba010369b40106c9204008dda008af55c0094aa5c021e66304026ec30081e3f8101ecb28020a08800209d7d0027bac2040f40c8201333f8020f3450041bcde009339cc0125b1c0011f97d0043e012011fba5c01320fb8044df5b0049bb660110be74401616f8009d59200415e0e0041ca840226f5f080451b90046350e0419b514202136d0801693b100423f3b3734332f2825201b18130f060300
                  else
                    0x1a53a8203a95a8401dfa5001a146404095f38020b6c80800e61c08010d12005ee13c403c8e500245a2a080843e0011d017800b8d97804523790047a502004d6794401649ba000dd0c00803456009d2bb840302a180150a720046fb82010520b04005e5684046a6d002669de1003594c20019490800304a002ad06e1001a310023d1c380273011002477462003d924022468600217d2a080d3ade009a296400b167e8010f64a008035d0101a71c4402f9460804b1810046ee300082849c08235288401149d00204690201f7a1801393d8802546b31007aa14004d3a5804180ff002266080023b3a38332f27211c1a16140f0a07070400
                else
                  if Nat.ble 493 page then
                    0x3b7768046491f008c715e0112c1ec402462680415275100231b02003ca8d003d3cd0026b6660808b1e6010c099840134daa00164b8040122c00055f52c081f52e80141d41002f431801181f88022cad98014fa2840059da21014b0fc020e2c290016fde008c2b1a2015d5c80096e6c804772de00289ff0100b9400009579504024a640043874c0084cfbc40263160104b1f00045dab00082b01800bd803840727c110043eb2101afe49002e412a000566f400cd354010c17b840116228040dcbe004322a2321201f1b191817150e0a07040300
                  else
                    0x36e2590041545100704ea0108d6bc008850d04078076080af2ea004de1c42011e8188056dd71005aea0800147b401319be200444e80404093a011c6cc0022b14808050a430203ec46008610cc023827f80456206002eaade01113314401b45308067c73008086b00800174800be01a80136fdf010a7cf010055a1420073010807de890809d5c40109111002021ba001785ef080b1186400f236820203c38402a18508028d00010074440102cd28016cd35080b5caa4015aaf00204a3e88003c46080322d2926231e1c191614110d0a08060500
              else
                if Nat.ble 490 page then
                  if Nat.ble 491 page then
                    0x1a9d64022ae4a0047964b002e9344005650b800a217e8012da85008ffeee005d5ddc022afe40400d1ad008f7a06005bc1ec01375b080267f2a00493b88004f3a28201994d88007c470087d5f80108c8d400a09748043ec1b002551a0080ccf60401ea8a001356a90204d8b20040d918009670d02028eaf0042b72e1001e200022d0ad8014c7d50087141a100cb23c2033c2f00224c790800acfc801d9cdc0438b6f8026ff78100a7d1c0092a088010f83400116f451001c338004ef4a4200ac831006da16002cf5e210122d74400a2f98400f1590040e50e1017c7f820264308021b70c0803b393430282623221e1a1614130b090300
                  else
                    0x794bd002344ae0106384400b0d51040518c80043764a01016ef88030768840454bb00483992008d143c2017e2710027707004161aa01066d480108a078046069b0082630a004a0d28080dacd001122b8008f0bca101036d840191a80017ea2c00412fb6800245b4010104880128051008ae4900110a46c011c190002287f5004ba1a8009533fc01285488024048a00878846004f0f2c4008739001511af0028dc061002bcfc20336b080166553080befa201156b7020086118016b4c3100ab09e1013900402110510020ed8400235322e27252320201d1918140d0a050200
                else
                  if Nat.ble 489 page then
                    0x18791400aa81080132ac201060576009eef9800bc32e001268e5004d515c0097a718009240700115fcf008e481e005201402019bed8041480410062af40409efd001374618046ac18002914a8008ea58c200b40904062dc6100bea040041b2fc00ad987001581ae0086bbaa010b9fa000a9d2480234534002e1e644006c18080098d80010e0a310000782004422d80102b30a006dbc4002b8356010c6e80040fc8300100b01001b08360112295c200a5548010a871040c957a0097c908202d50b801551c508096e4600917afc0219815080312ce0803733302c2826211e1a181413110c080800
                  else
                    0x98262200c87b00107a7390000b9a100504f800409b900080b912003b25a200f15b4009e5c84202f56800163f4e0048f4f6200918f4203288b040371bc00852b100046344c008c4c308059eec004b3526009306080105fef08071bd8100ab1900109fba4401361a0401d8bb00831a9c0047e78400898c088068603020924d010024df8012a841880541e610061092011cb89c0233dc1802551ff00201bb8201622ec012bf278044fddc1004901e8008ecb8200dc1280411ab5020ed9da201a933008294348041cc3d002ee39c101c29ac103399d00437f82001383431302f2d2a25211b1916130f080400
            else
              if Nat.ble 484 page then
                if Nat.ble 486 page then
                  if Nat.ble 487 page then
                    0xabda220120e78009d4920021f243100c1c5e0093b8d0201de3480131137100ee112201914ac201ecb20026a196002c164c008d5be020120d68024b55d0086a808009d45e00133be58404500f100c12820057439c201de0b0010eef310004a7c00408dc0082fedf0015924f0086e74a004bb4fc01108828020567040063e5c0103ff3001001e88012fb8200429400011f124c403af6c1006fa3d08075aca1006c9b0023491500400ae2002dc74e1015d63c0812c128406f0cf0019d38e20063df820085bf880034b50083434302c29272523201a14110f0a080500
                  else
                    0xf268e201a65a400ae27f8403c6d1100376b00049ca3400853d604024091004afd4a100e6404008f8f2040039c4080e3fdc101bfc2c020adf90406bfd310064418200ac5ac008bb670020ec4b002f12de0053efac02024858807911500247154200bebe00413c9480160942004ba4ac00929a68203c4d100269fed00490a06021da66880373a30041cf6008039db0021bf1ec00b5ec90023a6fa1005cd4e200420f800864d304060a9100297ddc011be4d800b4725801552fd0408a182100bd7402013f080011a9c2008201be011de3b401273580012f56e004383331302c2924211f1d1a17130d0b0300
                else
                  if Nat.ble 485 page then
                    0x6cdd00044f2ce008582dc2022c7e0801205c002baf7204163e3c802826880445e6500175a0001032c5c2001999002791800049d21410117e510007d3d8404065000205822101f78bc008e43e001093461000ed4e01165fd001214e08043307d0045e8721016c4c801272e0840304800802d1d60056742c202c942820211410020463000981500011028e0407d5c2002f2506011873cc201a1c48017547f0084af200088f92410346ce020683c0100c8f5a101818780128fc688033c90002312e2c25211f1d1b1a1713130f0d090600
                  else
                    0x1dcb10022f40620196f202028a7c8404652e0045cad0100b37e42004f6388030a4b080452f8011c0b3c005dd9f0207e281040e9b56201aac70011c563040146dc004b79b800537f2c401b91980106964004fd6f0081bf6c402327108013e2be0086b42c100b985c008645580406346080981c81011417c023e0848024d60d10096728101610502028da30404232801082ad2008ccc58402854c0802029a0100b01c101524bc202754f04023b200802be5410166be420210789002e90f100368de0083b804023754c8405ce240089efa42012bcf420062c18016a158100c9f880116ae58021ae4200105c4a0803d3b3533312c28201e1b16130f0a050300
              else
                if Nat.ble 482 page then
                  if Nat.ble 483 page then
                    0xb033210156bf0202706901039d780026ddc20808911402083c780867761004c1e68008d3f5420098e500407e78100edc3c00588f4c2020e31001259bc002402ae0044b45802393e6820466920805b18e0087a30004061148047a7b3008a020a1013b644009939e8807654f002cb59c009485a82022c5604009791008082bc005671e8012c1750803a1a70024fe1600822988042bf8304052ef208093b9c200dc6e00116a638021c408100e49c00040428c023514e801200ba100f977c011a646800b4c818014afce0803201c0083d368201cd139004eb300806446a20091ee820053cf00405f460043c3a3635302a25211b1610100e0c060500
                  else
                    0x5832d00296098004eac8800a7f680044d7de08026d8200433ec0402127c0012ce5f0024cc1a1018830c203097d820513100206303e100b475c0088a6b8803cea20023aae80045a72400861f080205b67020fb1042010e14c009eb499003a7d20024b31c011e40e8202b254802489e300255c96008456cc203c0eb0026557c0026ad4c004c78a880021238806a6910089b2ac0101e54c00832be801788e2004e3f4c0095beec00a89be8014882b08074a2a0087dbf4008cc8182018dc8040afb2c00512a6c00bcffc0016e8c0002d311810192900403bcea0014452000274012100ba7a80085a2a0400706501096fda040d4f6c20164271002a2370024caa41002faf40130ae602039cb308045423e3b35302b2624211d14120e080200
                else
                  if Nat.ble 481 page then
                    0x7b64f100db2be01195b7c802bca784055cd02004b88a0046a38c010785084004b52100e34800051502c00a1c38004398cb0043ecf6201e8568010835f00108711004015cc1015bf2c008e6080011a8040809c692200bece8401168500408f9e0049aede101b5dac00a2f9a04034f01080b592c010c4594200c5e508077219008e8ba22010b4fc0088d168015c2c000221bb8005d2d5040280d18014fbb10409e43a010b507c0093dc50021f908800df724011be31c0134821008339bf00260fd600884454400e96e0011564808024bec101d78ec403818f82040efe10053bb0009715dd002478980134a2a0023d36342f2b282423201d1917100c070300
                  else
                    0xfa680010b1498009542800209fb8004006e8011f0b6c20230728013667e100f3270010de5dc01102ad0024253c10016c94011ed900401ce6f00235cdb01017d18005aa69c00941a6004076ec0020780e005cb924203734f04054c6708054d0608139f1c00a678988076c71002d467e0054e45802276c400123235080e3748005963bc009a1590020668300403bbe009ad8d8402cc1a8401b5f100432e1c100474981036781801417fe1002de540045894c203dfc0004769e5002e11ee101b3a6c02264c38081d0fc004dcaca010d9960403a427001383cd0043833302d2b2723211f1d18130e0a040200
        else
          if Nat.ble 464 page then
            if Nat.ble 472 page then
              if Nat.ble 476 page then
                if Nat.ble 478 page then
                  if Nat.ble 479 page then
                    0x4131a008029c210003464203d7328044c9ad004408a000850f84081dd030023d2ba200fea22011c0744103fddc804702e7400bd9fa10178dc4009fae284032bcc00429544005050ac021570580119a66080fd78420169f25001cf33900386c00104f7d62000c43820012a78806c0804009ad261012b9e8041f82000237a0d080426be0086450c01024fb0207d5f5002f85d810136a50009eb6c0042dd10004930b24006d5c00095ec900807caa080ae36820125d6400a168880134e0100845dfc0116f80402228758802288300235322e2d2c2a23201914110e0c0a080300
                  else
                    0xff5060054f8a0201f7da0012ac7c002ea816004ce65c012f0f120035d360021d2fa005da2e0010e2478400bf64002ef6961015ff8002253e68803b1051001f6aa101ea46000ae4e10012a6fa0022c7240104561802055ec010032b7002e7056101be4f0402aa698023c13e00417f90009eed582033d8c8015b74d00480156008892b800907ec0040620e0200b03e009cc1c8401a4fe002297e0008035dc0042bdb8403937b8026f5e4100d9b8c10117954009d3a100804423100daaae005b543840354fa01067636002b67ce010efe1c201c0c98106c11308034762008526780082160801186e1100f6b68101c573c00af8c10204945d00280d40040a5e7840147cd00426ae608044403e3c3b38332c271f1b1a140d090800
                else
                  if Nat.ble 477 page then
                    0x3c5c188048aaa0086bf96008727cc008c2b60405918d0042e03810075f2020063008024577700440b0400442f3c8031d030012b72d00239a24005f2aa0009dd8e8022361a00822b661016f99c009b0ff801244331009d3f21008d86c020184e00146fa600207752201d2d184039d7280466b4f008a4908100a70380092aab8402094b080263a600566dec20271ef08009325080d752a004e56500111c850040c314200b50ec01161e2c023933302029ed90042d3b2011473ac0089f5300409b58008322d2b2926231f1c19170f0c0806050300
                  else
                    0x3f1328207030a002c509c1005890c013c33d0405338c0046e8de009e0740008288e8044a37b008893e00810b2184008e250020cca640094224401260fc00a46dc01015679400fb208200a9fac02151ba84005d01002194f2009e29d400b84248014bc6c0026d174009647540214d6108062cde002b5d10004dff480115fe6880738d2010d33000218a404022eca50406e07300852b5801057a1c403affc04063c960029e8ae1006a5d8010b240004164710088b04200495e04200f5e504009540008d925e00566c8000997670082952f08036322f2d282624201f1b1915110e080400
              else
                if Nat.ble 474 page then
                  if Nat.ble 475 page then
                    0xd9676201c0c04203624f004592af00231bbc20056cd000b23908024f80404083e2c010131b400ac5220040fd18004d56ca0059b924022fa030402f29f08052608004973f801063360010473e002c9eb61015ceb4200398908064218080bf4be100b628820253f60400991b0808e64c100ab9bc200fd170404f4180087be24004c73c0011277f01050311002744c40080a894010261704075692008fe12e10109a5c008ed2b0806ceeb004be0ca10101adc80128780047b481004a85582009ce1c2008c0b8020abd708034332e2a28201d1a1815110e0d0c090500
                  else
                    0x6482e00488638004ce0cc102cf5e0024a51f080e1f7e005726f002150f384009aae08059e16101893a80220c5d801058110045c556011e9e60402ab3e0014dc5e080718cc0093ec84203b85c04065003004297a6201680e04025841002274ae40045d30011a14a8201950e00477daf080e89a010182be440296f10803ff6108065fe620197a5c2032cf7880532950049301e8003b954013c8c70010a40900429292624201f1d1c1b1716130f0d070200
                else
                  if Nat.ble 473 page then
                    0xe9064201c5e8800ae74a0013d0fd0805eebe0058844c012ac630404a0f3004893d000909554008b766001066db1008bf8801136ad8012389182078cf1008e601c101bfbb400b24aa080627e6004bb372801739bc012367d8401c76210070922004900f4008e82e8805d49e00481ed8008664700105bd48045b2a808099614201c9ef800b85b60024560f0044a0a0008d2e85000255c000f1173008c792a100724c4400c8df020014dd002829e8100a9370403c7e98401d3e4020ec46c041bdca0022349d8010f1ba008342f282725231c191615130f0d08060400
                  else
                    0x1a01a800a40c30017d7de100eb4ec005b79e8013318880268cc0400b5a1220167510201f088004679301007815402074c40010e3d700113d170081849e0059cfac012a3f50044bbd2020089e010008010012dcaca005b2b42009b33a00428ffc200cf0a0401738e0045399c10087c0c0234c6f88052e990024a402010835f800825c40017d491080b31a6004bb798400dd1880114c770801e63a1017fed4021fa998801de5c0803ae94201cec8820372348043ac79008defe080194bd8011b2c18022e2ec002140f000499cc8401290d00101009004c5762010bccb9000084f8800044c0043b3935312b2622201e19130f0c07040000
            else
              if Nat.ble 468 page then
                if Nat.ble 470 page then
                  if Nat.ble 471 page then
                    0x8619c004de4044003a360407e514080c4e000090db780115f0a8024ca492006a60c100abe0400937ec0801e583002b8a0e008bba6002068260017c13600295e080088e00420033760806928f010714fe004a0ee0010dd7780203716002aff06201227101011a9200175684080e382c201790f4012df028024bc7e00282b20004a1b8840367358011c78f0802caea0082829c201b2ee00209fff10007e4c201bdcfc0234e4b0043c2f740020f7a00421e58803c1ce8402655508039ac0004264f0023fc720024633e00866172200ae844400fd1aa007a0770205b61a0400bde8202dea580159d3e080af304004971e8203fa10004720f7080db2142015019c0213eb2004012c501044413d3835312c29221e1b16120d0a0600
                  else
                    0x9fc3a008e3ddc400864300236bfe0089c9c610113e2c0415e138027d365080d86de0093b8dc0081856002617f200297eae004f363c009b2d480115d55080be5dc1012e99c008e4740010901e0043ce160046c524013e58704040bf4004519a800431a680080b4184071396080d02de2015badc010e40940014db1008179e001029370023e3218025c5591009ee7e0042718c083e4a80027acd2004cd926004e190d000c0eb04071110080a599880127310082226d80109480008ec94c201abb88021529b002280900042df581002e318803dc4a8406c220100d3e800093e43c00a21468043f3b10803c393835312c2826211c1a16110c060000
                else
                  if Nat.ble 469 page then
                    0x60876008a243e008562842036f5a80250eec1009885a00518abc800b1900010b0321001428220099ae84008fb580407b3a080d8dc200578718080e3aa080090e7040f8748009a1d1c201c5f00081a4a8008256540081fcdc00afc6d8012f0fc0042cb080098081c009e1832001946d0082f41e01045b68203d47100278e32080b3a400101d08000b248b04025b1a0082d1b8101fd61c0136af48015a42d100ae3e620052d08004698680109e290800e35a005a566c023241b0042c9750021c690081ce4044008658801228eb08035322b2824221e1b1b16120f0807030100
                  else
                    0x70bc60028da7a004e420c401a50d08028b09200e7f0c0803567400bcb4e00247c880085f66e101630b4010d8550017558d010dd0cc200f2ef801092b80080a2c2020892aa00929198009f4a600123b180801fcd0101dc80410219690403cfd61006628a00590468008cd418801716300809fd8005067440099c84010257ed002344fc0104033840230cf0043d3001004d9580083f818400eb60002182d80080a62e0097c78c009ac3d84074dd300268d741009cec0008390f0027b922080e1d300050f08802049b88400770600235302e2b2924231f1b17120f0e0b090500
              else
                if Nat.ble 466 page then
                  if Nat.ble 467 page then
                    0x6217908070fd800409a75003aec50806e38b080bab14005555c00085e9980409605040505522017b7ac202b0098403c65f0025738004088690080f7ba00277b911008b0a2010a8970010bbbb00110d6f10014a6801160bb4008814e00109401008fdbb42010e49c011e4c800229cc9002466320048288c40306e5820592b2002a731c008a0308021400a002168be100b431c0114d588201f2dd8011ce3e004acb8a04125ba80099d3b004180f340085d0e01092b24200797b8403852300236bd00024003420007740017830b002e699a00947b7c20251f7840177230023936302f2923201a171414100e0c090500
                  else
                    0x2d972802401b60025b6304007e12c4001061880641db04094458040b1f90010a0ac100787a4002adb8c20095ef80202747804601ba400b692a009188440113a18802708ab008466d020068aa000b0f0c80172bef02081fea1006e12840286f204048baf0028d8f010023574011987080127d69100fa4f2011d871c007ac84804705e01009e8861010f5c00093fbb8400c3ab002fd5a2009a1ec02033f7c040629ae20086398101f9d8400a774184043494008796da011c9aa0022dd4d0024f9b10808230620058694200acdf8020a208080d83d00059b9ac00b05d50015f2db0806a59c100a9e04200d07300119b691003e3935312d2a292622201f18130f080200
                else
                  if Nat.ble 465 page then
                    0xdf24c00937c34013842b001497490026e10a004a44640081f4a0015b7ff080aa072005488a0202655381074216008bf37800941c1c0825ac2810025f10043ef640107a7c002060b30407f30c020fc708201e5ce801042fb00273ffd0048aaa8009fa08800b538000172313100c54aa0097239c00a1f8008043e1e0085451001087f08013b083001754ae004ba32c10168fe8009e2c10045936e004500680044de082032fc684062747002b0fc02010a89c202ae200012657200201c3820000fc4011e700840282e80028b7b60049b18c0111d0200110b3a0043836312d2825211f1d16110e0a06040000
                  else
                    0x1c5a34201cf9b040248c41003f066005e34f000b61428021ecd00040d60a200170504034c920801b2d4100061e800402fe400b8e7e80143dbe00209ec2008052d8202db9c04051961002947861006108c02368cf8023856100269e302008381402033220804d82900272eda00899ab00201de280202a42080f8f34101ecf5000b4a840044f1cb2007e69e100887ac020946a00406c6c0800605a100f86cc0098c860407cc1d020be6800055a5f0009d872001772c300288382201884840125eb88087b5d70088030210108a7c40148a30400de95002eec96005950c8201affc8011566c0043b37322e2a26211c1813110d0b09070400
          else
            if Nat.ble 456 page then
              if Nat.ble 460 page then
                if Nat.ble 462 page then
                  if Nat.ble 463 page then
                    0x38c138402464a002d63502019b41c00a8e1690051ae600252a2e0104ba04010767d0047caed0029c1621010697001061b3840061aa0080c116005c6bc84025271840387fa004f845e00546d3c201f5f40022d5140084a7f2021a0f5000b370710068e9a004b6c46004cb2f00205236a003b9be002490f2041b2bec00acf9a8801c45d1002a7c6005fc52800b6c1900264c610087b792020bd38400bdaf20016daac080ac138800de094401788200211e84010d360200581d40403dfb408074d82004da93810155d840829d268011a044010ba786004e61602017d2a8042c6cf1004055010078004020baa48020d8f60043e3c352f2c2725211f1d1b16100e090800
                  else
                    0x3d899100731d61001c2f400bf499001499e40028745c005d4ab00125b788402557e08048cdc080050a4200088f000e6f760024bf18111fc07400a80ce00244c7f08062e1c004033cc00b92ec8806ae9108052700200382cc010463d0016e527080d86d00097ed94080054a0045a40c10074236004b0d1440028ab0406ea4e0026e19e020433f44000b0b00477c5a20083916040aa43810091b1840758f3200e698c0094773c2023d5b0084156f01040e800106c12000b978e08070210100a1d60400eea74009f8120403041c00251c1010018fcc013a7a60017104b0806af20005de4700136a288846adfa004d357000573de810263b300445d17004408680105e8b420216e12000889200245423f3937322d2925211d16120e0b0200
                else
                  if Nat.ble 461 page then
                    0x80a04009eff088030a1e080557a080053178100f364000f80b500490dea2012042880128348801378240025e140101495000a78058044915508047e241004e3f808042741000797f002cde9a0402bc1c022766d8404a28a00263c74040c2a3400b85b68806eec700175906008b03e8400568904002fb6002605d80105b590012c38b00448b61100846be080d596c011a4a880120373004fb16c00988fc440213b4900302ff10048f74201790f4010f0de002735d70807e8ce010cf650011310100474ce8080e393a009119780214bad0012858d080fb5cc005576dc009ca548800665a0203b3a36352e282623221c1a140f0d090400
                  else
                    0x1d797420257fb0024336d0043ebcc1004f3980209d958027752c008bf2f800578f1c802db578014926c4005978a00848f4400aa1d8840452b110068bf200580554012c30d804164c2080130a01016d03c20254cc04013064100087ac00586c80010a647840600a8002b90fc100cb85004141180401d1c0002a6ec420148f4c0139c9100869dc4080bab6e011270b008025d2004703001809b576004b99302006d7084076918080da866005af8404004d7e840693f0040a49c2020ee6a4013c31e80456c640808dd6808044dac012d01880142c3e002231b22000aa90013861b0026335a0803b352e2b2723211c1a1511100d0a060200
              else
                if Nat.ble 458 page then
                  if Nat.ble 459 page then
                    0x291c58014b373002e94160096cc640415fae808220930023fb8220045610009d8fa8800d347080073f4004c5888009294c80205154400311480042e4502019e000407d3e4100e410e201169340095c9200104283080d73400097010001048ec0016b0e508080d280085ae180113a5c00225c1900227ed2009d8f7c4032e71802469b80046a8f8200b5eec00ba12c8407134d002d28da0055a7b4202577d8043600900260bde2003e6dc020359880163de7008da80a005989f80130f7b80149d3920032302a29272422211c1916130e08050400
                  else
                    0x35e968400a11c0040b1ce021a9c84013a80080172a8b00295474005d7880012c6dc200500dd08067164004b627c008815781004418002e15141013e36c20144200401d9851002a9fe101f1384403b18f002540de008313040045aa38010abd38806722a080bc306401418dc200b61b0025c37d002c86a220122348008cbd508007b070026977c008645f82004e5200265f4e080abf40200f142800bad86001432ed002862e62006cc4c00af2f60041efaa0042e2b2a2827201b1511100c090605020100
                else
                  if Nat.ble 457 page then
                    0x1bd2c0013450908067f04002cec1600564cf9002647c8401f2a7080dfab0011955c020299150012d7210044d54c101b0f7c40355300406155e020b47bc008d522c2003265900517990029e8ea4013bd540219ef608032613002639f01002768000b50d780204b93004f4458201e74402034c4c10056a6d040198ec2002439440024a1802509940043e8f4081c4a9c011ac81900193ca00822bd6201ae800022b770880483e2400fb804081c75c80101efa8100046a002de302004d47702017f4d0047e874080460540107853c020849e00426cb8002ec7462018e0c001242718801d7ad008e1652101354b020182420015d8b8008aac98008fea80009481084025f7b002433c37312a28211f1b1814110d0c080500
                  else
                    0xf51da00550e8c200444700167ee60049bd98004b7e34008a59100173f7b008e1290004184d82001e208027236a002da86200573028100e851001435390806f2fa1017750001214fd80440f810081b9e6009d1eb4202ab5800450d45008751e420018cd82016670080298e700212126200140c04030f89040368260806c226200b5ff8200950c00103ab3002f094e008f0f30400a6a58101019a004c64c80055a934402a8648013945500467c420106e91400ba2ff84069d91080c74fc0108a6a8008fd9c8806b4c410001bd8200a8c18800fc900800008d080b0fbc0083ec5c200361f08001dda0043c3935312d2b27221e18140e0907040100
            else
              if Nat.ble 452 page then
                if Nat.ble 454 page then
                  if Nat.ble 455 page then
                    0x1615900129cf0010b156e0049f3f000bf9190016a63a002baed8011223cc008fd16001191b1008f447e011b09f8023022d2005227a0027b7aa004c2f702012c37802165850020f3760038dfb404185e60023ea7308044f4604060b80020b4b2080685cd08011ada201bb93880314e780231445080da55620175e242026ba8880418d90107d1f0008d78ac022d14a002074d300806678011fd02400a9e18080425ec080307e6011e99b8083d1c800267f0108054214010a64682013c298010260d0803be6220108cb402206158080613a1003634322c2b23211d1b18120f0b0a040300
                  else
                    0x394a79005782b0089a378100bab700081cc60023537e0044b4920100330c4023f29001327200403d9361018af08022efd68400ed38008d904a10175a4c012ab1980154c0c100f1794009c888c2020f750013ce9a00450a4e2005df182026f9100449ea70042636c201f8124021b2c00047aebb100c74702015804c200acae0016e02200419a34011f9c0400b4f4388068a25100849aa80035a044001c9f820724b6040aabb00048303c00861e80016aaff020c1026005d5d28402b9098040b123010322d2a272424201a171512110f09050300
                else
                  if Nat.ble 453 page then
                    0x3b0bf0802a832008e56e0008f8b40010d28e840197ee020d13180818e24801189778800a594004be3a0011d0310021c4068401e1de10068948201514d800a951980142be710080348005f9eb80429e98002394cc100405242007a20c013544880435fb70805d24c005e3464020d5c600118e1500205a900098a9a4009e2ee040676c210018ce20113f2600211a1b8405a1ac004a4b4c005310c4022243f80279fcf002c654a004e61c001184268101cb4c0022e2c282423201f1b1716130f0d0b090500
                  else
                    0x38b1c804649900049941a0101d934203e9f308074239002bb0940095e47402274080402cf4f0024177e009f1620102ea308405682e00280330011bdacc4034a2d8025b097002b43320056162802100ba8017191910060f7820103320201f7458403d605002664181007bc7d00038830045bdea00877f3c008e2f7c020d0df80419d9b0042fc528003774820009bb80100382004d6b06200f8ae0040ed2602000224100d4e76009484dc013cd030042d96d080ff1e6401d24842012bfa0401b55f002f1f462018efb020237b50803385f0404adde0043e90001074e48020df8110010f30009d8538201da5d0402bfbb0025205e0043521c0086667804768d908090e94004aab240107480804584822004642413b37312f29201c1a18140b050100
              else
                if Nat.ble 450 page then
                  if Nat.ble 451 page then
                    0x3774b8026b12c0088146e004be650008113080173f3f002e1172081a7fd8012d2200403b8b10040fd76011ff42820352a58045e8e300240c1e08072f2440306b48044440101019ae64000c7fc201bf470012a04a008024ee0056c4cc0122cb60024180a0022ffca009e769c013b5958046a64e004c07f610172648012b2d18023a8540805fdf6005282e4011439c8010ca7e004c15601012d9fc021c24c001254a01001b0480082655c023a3b19006e88c080a2c0e100bfbb00105347804047e020061440008bbcfc008bff80800b89c00207f501000c9e408353d181068749020aa654008d3c44403e9e8080771d2100d1482400701e440094a48405be5f002423d3736322e2b2b271f1c16100a060100
                  else
                    0x5c40c0803d91a100913a04005fde80233e4a020650f2100b120c0092c9780212c35008e473400929a1800a270080239c2a0085e988008a43a8200150100176601100ec780200ed3ac0092edd802645ae002c4862008ed09c00850b30015fbf0002b06c40050e1f80216e0884070385004aa7780092ae60010f52780147f940803b6580042529801112e1840041ba00469df880199c1c008c52700211ef4002f156c0055a46c20257f300424a5f002362f010197920081851c0401c5a2004312f2d28211f1d1915110e0c0b09080300
                else
                  if Nat.ble 449 page then
                    0xbb3d0004512ac01006300047e8de100466f41000eadc403cac000476798080a5a5a101060a4008fa2f020074b90800c638004b64d400b53770804904b0808e002201c00501031942a001fd84080fb86200979de8009b8dc8020121b004ec6f62017c38c201fd1e8023d3c6080beb180050a9ec401e075840715f5008a15ca2012f3d8401662b801215d40803b82a800707ac0407e2a008055d9004fd5f210184e4c20274b78403b41a00259ab62009acb8020935284079829008e76d80054581401113b38041fdbf00834312e27262321201c1815140f0c050200
                  else
                    0x7d6d0002f2b0e08174354082e73f0013fa650027def0004e684440156d70202118b0803a3e01004c33c0084c4400204569100fb7780099b2a80112a440400bca4002010b6004ab8c42002cfb0017152f008d7490101041300207c7601066c2d0046832a005cb4440088e1480204248100df28e1013d9f82018d110021f28b0800831e101bb2fc009e42e0402577d080051001011039001149830404e1201004618600914f2800b5c6a0013d143002db2d6101b04500127ddf80835647100fe2ce80085150010bedc8027475f002c0534200c2188010bd78804073e200439322c2725211f1c1713110f0e0c080500
      else
        if Nat.ble 416 page then
          if Nat.ble 432 page then
            if Nat.ble 440 page then
              if Nat.ble 444 page then
                if Nat.ble 446 page then
                  if Nat.ble 447 page then
                    0x1187140121c7e0803c479002768da1007df8c40015bb00402b5b002f1cf41007fcc80426454040471be08069c4210014fcc0123042a0032c8a00448c4a201e697c00a1d14040289014002f6f20051a6c40099e120012cfef080f37f8100384d801039890806744a00277d98200835e000a122a0404181e004f9ec0009e5aa82013e928807ce20080df2d2004b97fc20090a58016bcc90041ff9c1003aed40119d5581004374002f49d6009c6738041f5fa80228e3a0042f282726221f1b181512100d0908060400
                  else
                    0x3fc7780472eb8002ce3ec0092836c8024cad804369bd100e24ea101b84282025f790013a08b0046af9c0043a32040310f38402c56e1005e25220066c302006137020054e7004cb0c80057c088081e34a00098229008ec1582017dcb000a30c91001699b002f764020127658020fb8680110f82002c523010061dcc0081761040684f0004be5580088396c0839ddf80152d840042ace80044e3a02004ddd080721d8004b3bd820165a25002c3998402ab2008049aec021c71cc012b82b8012a3d80021940a00407d4c022502e840560e50806af30040c1fa000802050405a1370803a342e2c2824201c1916110d0b06050100
                else
                  if Nat.ble 445 page then
                    0x1f63f84032cf788058999080897841007e4580083eec2007fff2004dad7620167844009460b80223b07002379ee005e66e50023b62880438fe1005b6a80104c10c40351768405eece00256946041904c40124f730022a4e508044f260207d9dc40358030403cec308053834005f6d7408382c600856f84004a3c7610108e60801116e00176f41100c976a00928f2c012377884030fb9100b2bd4005cc1f800b5d82080651e90027af6c0104bb29002c9150104f47c02090106008fd86400968538400634f0080a4be0059e09000b06ef8011ba15100f7df6009d8cd802346bd0087aa4c008f05be0117f9140137b8c0046ac18100ca9fa004d8f5c20120e388015c05080433d37322f2a27211c1b19160f0c090600
                  else
                    0x95652008ba154008e6528407bc03002d203c02197b34022d71980244aae0806fd02009f900c041bf2e001331f008060de820071bdc00a44b80013b8bb002525240109df64021305880212abb080d8794009ae460202bed104055d230809bb9e200f4fa0200a46a804725e20029aaea1018ea14012eab8002561a9004824720043f44c02067fe8400247410080e361003bd980104eda880025ba004e0e2c0052a56c010745a00473b23002e5b0c10139170201f3510042b40108044778011d2efc00af68804077f42008e52e0011b76c4402b4ae008332ae0023d3e0101cef2401390ba80269e81010a83c010091da400872898040841f0089e66a0053e7c01026fa90022b18800244413b3630292725201c1913110b040300
              else
                if Nat.ble 442 page then
                  if Nat.ble 443 page then
                    0x1ed268012aabe00225c7c002fc1800057ff9c202ff6c8402306f004308ee008483c408260b204028b9908043816101d0588402f1da04018aa20808450c010ae724201516300215ff4080821fe100379c840005a30807e311080ec472041d5e4402304a308033ac108063a240088a93000a2b1d8402915f0804efc800445d9c20219888406ee7b0207035c01072410008d7cf080265b2080272626241e1b1a191814110a0605020100
                  else
                    0x750210048d702010ea7c40213198080036fd002ac81040111e142034a9300257ded08044d5000477630082d6cc80244abf00275ba61017d978022bea680448b7400859dfa100009dc02176210802e77c1002de420118b3c4801fdda00211b8f002ee310009b54800101f060022b9fd004561ba2007959402356168014f9a30807cbbc004d0d680104d400016d573002c30560056972400a133a80441bab0806477000868274402e400801594690204c200200210b8020ebf58021b9420085b17e01050b0800841390027f982400dae86005af5d40230daf8403bad10103d1da010175b81024657004214310083d3836322f2a2724211e19120e0c090200
                else
                  if Nat.ble 441 page then
                    0x67382010bd26400930550026f9d8008721de200af06c20111eb040770451009594a200d0a24013df838407be0c004544a61008a998040db0b0020f031100d87de04124114802166108029fb9002da83e00994fec8012b64810153520020c97e0095d3a8201b4ea0102a2c6004447562007d37c00be4a80046cdf40029b17e008cf8ac0096ccd08006a65080a6a3c010b1220101020800113c16004191408003144002385cb002558d31006aea2010359741034fb0900645570048c254004e917c0087e338013fec3020d3880100b3c880805a3c840073b6200ff976201e3a10009718580473c0f008e078620113d980106d9a01009916008403d3936302c27221c16120d0c0c080500
                  else
                    0x7f416101db87002262908403cf2500275cd22009075800a29448403ab01080436b2010766700089ab00407b481004ed098011bdf984033020002639d1008f1454101c5080010eaaf0084a8c5020744020089863c401477d0011a92f00229102005f3228401a8db8041dfa900474cae100bda24040eb9e0801ae951002801a00930f7000a02468013950c008051642012153c01398af0205bb3f080a2c04008e4d54008b90c80276f451007b23a01015f8c201c1f20012179d400302f2a252322201d1a17140f0b0a050200
            else
              if Nat.ble 436 page then
                if Nat.ble 438 page then
                  if Nat.ble 439 page then
                    0x1834c420266380402d16600809c68101898d800adf70802001e6020b4e1c100dea68203b4ec802676d0080a047c004fbdb8021f5ea04022727004381a60100277801376060026003f002512302008cec0100f4b08800ee3e002ca326201685700094b330011440d040885c401073fe00100523804559c31000eada8015d6fd0017a5104064181002b2f06010d0a5400944930801fc9c080acfc20047b5c800a1dfe8802320110010bf2005cdaac401559d8802a937004d2b5401150474009e3d90802f0bc002b46860059a9ac00ae8f5004078730083733302e26201c191715100e0b08040300
                  else
                    0x20e9f080399b4080629a001068788400c7280800b4b7080f415e0057a830201b4800402921508029a96005c9bb04030d3c8043b0fb00260e68200460dc01384ed040460ab00275c182004efe040000820106ae6b080b55000813f2b8023ba56801314ff002e7210100c346840003e980137ac0080e316a101b663c401db988022a3bb08012d56005df0bc010cc2a840794ab002d2174008d3a60201731e80203578002fcf7800547630402e4c60013da1e004ebe52401825d4020608408046ba6002322c27221d1a1815140f0d0a0806040100
                else
                  if Nat.ble 437 page then
                    0x3f3a0040306760084041e01027a6c00a5c9f004178150802284a04035b2402005c90044798c0081e7ca005a221c40213ff00235b050805ffca401c705c4027fa30020a97b004ef842009630a880273c48803de9c080f8ba20098645c2023e8180269510008b95ec008ecc38011c2dc0012af9d002f6d100094a64000a7f3c08043da60024a446800784ec40360c38026c0970049306c100bd5f401140f180113d3d002eee460095d4ec00a606f84038f781004be5c1004c4f0013ff600800cbaa400322e29282723201c191914110f0e080200
                  else
                    0x363fc88039ffb0025a5c20419d29002324610203b37e001458b4100819dc202f1858012f2a50204ccbc201e3ea8201927b040105c90021eb940057d65c2021234801170240040307c200fda6c011057c0100f7b3080f553e0056ceb8101a1ea040272e308043644101bc9c0023785784066efc008bdada0053973820166ad0010a377100d58540098486800ae2ad080597c8008692220045e7b002081d60027a93c10035e680088ba7000903218040ef9500800dd2011f9c34022e453840452dc00463a94005fc5a80225ad38403e2d30803f11a00475d302030a8110037c1a0803e86e01062d3c020c338080076c70023e3b36332f2b28231c151313110f0b0600
              else
                if Nat.ble 434 page then
                  if Nat.ble 435 page then
                    0xe379c01026c68027f6ee0805d8062003029001240b800446aa600867176008b4710402e781080423e80802aef40041ed2c00bbc6e840758ab100d9722009905ac4018d9000129f8600444672005d6eb800b77670025224f0087583020055a20008256f0013be790046ce22004383d8022c0828043da7e0082fbe0005fec6c012dbcc8013db0110046fc4101e64f0203633208062720002bdc900052d07c0091fd400223191100e284c201de67040255b500244f860048632000853170103b5730045044202073b3a01067c010024f1d80219a85002373533322e2a28231d1a17130c0b060200
                  else
                    0x7bee5004f1ec42011d0f80416c8580273471004ba00a0410eed8011cc4f00272db0100d73fe00518520012b94e0015496d0804c6fe10091bd820100488404f1ea00869556008324e8013f6e90407d42d004b1f8a00555b48008548b8014e6a31001439e0119ba8d00311d20024ff5900288fa4100647f400b4880a00608bd0045f6ac004b3340403bcca8803d5ae100532e020089bf4400a7698040d411400a9ba001172bd400b9aa100463715020b55360210b41c01132db0801128c002312d292623211e1c191712100e08070600
                else
                  if Nat.ble 433 page then
                    0x9c992201bdb64203351e040489e90807aa722008bb44008e38404012882002cde422012b84c0234e900406466210036b06010bf50100121238401f62f40023ec610034a70401ace580131fdb004f740e201487cc200fb3a8011854f100295de0042b5cc1038f62001600610800ab204018a52000a2d928017ff7c1005342600464028203b6f18802d4ee080522e000512acc008eb7e0041570b004f29940054ec502014c708042396710022ca60080f1304020fd98043726e004302f2826231e1e1c1613110e0e0b080200
                  else
                    0x12168c0098d3b840747c2080bf95000959cd8021cfac08031ca30022ec76004378b00104a35004634f9100602d40088831d003583f8804efdf0805f12480083794080fb1608004253008c926610101090201186401041d09080e9e100055ee9c800cdac00452a7f0089f88a101f20c8100b544880076010048b5d0200ff638801d70b8800d42040019252005b613c00b68770015be090808c6001007d4cc403e0808015c75f1009cec610099714402d0d10104471900807ad8009a7404403304c81063ca4010b6e161006e6ec800d4300011311002037352d2a292421201d1b1813110e0a0700
          else
            if Nat.ble 424 page then
              if Nat.ble 428 page then
                if Nat.ble 430 page then
                  if Nat.ble 431 page then
                    0xdb23a0054d4f8011246600101c760049fd78004f8840009cc7790078710008947f6200d83e800b816700153fa10209027a008f70a800bcf9b00465b7a008bbdbc010fedb4009522e801284da0022a87a100512c82024b51080453530047571a005f904c013abd60017510900292cae010c84c0401b53b80231023002612bc0048623c0087a02801710d4004db4a6101a44848031c2880162408002bcbfa10057c4801279070804e31d10095bba200a2c9c008be7200161511400b343c0095d8840092af800419cf5100bd2aa0106797c0085cd2001023e30803834312e2a23221f1c1a150e0b0a090400
                  else
                    0x5df39080e2a9a005349400098e0e00204b0c008061ba8015b02400a1eb50400af8000400f90009eadb44022dfa0402b3fb004f0a9c101c9fec4033e5688039584002397800044963400bd0bc804741e5002e49d420139180009f9628802e5f40045369e081c24e000a7c27801495c50403eb88008d7034010c5c3801056d00029725c20066f0c400c66908006945080a17b4100a536c202687c8010e89a0084b2b22003c3980100fd30017c859002b65b40809c8ac40132d40801d6800022a3762002081c0238a2600235fea200c96480055b0c8010af130021443a0103938332f2c261f1b18171412100d060400
                else
                  if Nat.ble 429 page then
                    0x1e6788013cc96001400b90045d768101ddf2820318410045b8aa4006a176004703bc00b93f580256db00808ec26008e290900165a780123cd8002090c6005ac5b4009cb28004251281003347e00439ee80234d808014a013080428fc80087ad40109ed000261d3100886a182003697820340968043baf91006841c2009c37401015a5a00002f1004efeea2000b7342024916001410ab008102360041f3d0201f9a3080293cb004441be0088716c40054aa880628c9004ab9be0810df1c00927c90011c01e0022287c009d20e000970fd0021994e100d4fac10185794011a5cc880326b30203b37322b2623211e181614120d07040100
                  else
                    0x1ee4f0022a0ee0044f9c02007e9c00408a332000ef408001d78c20358af84065495002a2f46005226d40222c6600222d78080d74cc0113fadc1025f248085ad3900813f7600586cc001042b48024dab210010bf4201e87140128df48047fe09004f374e04124670009918a002234b0004330801002b12c0102fdb0040551a100daa4a004a093820132db8807144c004d965a100c275402070ab040453540805bc2c04076b58200d41e0047828b080a70bc200d7c38100816d8024356c00477b88004996c4008e68800415c3f400352e2a282523211f1d141312110d090500
              else
                if Nat.ble 426 page then
                  if Nat.ble 427 page then
                    0xedc02100bb04c008e9f90015bc4d100b4078011582b0201f52a00215c8c00425078101d694400a5b3ea004d80710063c2a200c20f80217ca6840722860044e6222004e43c0827a3b1001df83008380620102a3d0403c1f01004e4de00471e0e0802e3d801243af8014304308074986008b1734203f5d98021948b0100db480055076d002351ba00289e908029528400500c000bac9e04058ca300499e560402cbec021341c02022c8a0022c2923211d1a1614120e0b070706060200
                  else
                    0x26a1a8027e1b004096580010c0f010016a3080209e74002f2ade005dc8dc403b67308051fd41008866a010d36d8023d75080170a67020a0abc00541364201f56500109fbc004f2c82101e50c40129c4d0014bec0100360b00099348c201844280224971001c609800556758022366b80137e5b0026aee40105d5bc020646f0207bcb1100f6018009ebf8800bc68d8103051b080523ba100412b4043c04d00443bfe08064a34100b2f54009640780215c0b002f7686004e978c0088d3d8027a39d00863f761003d7c4009cdf88207df06004f5e8810102c000098c660402a011004482ea009b539020027fb82078884008b26681015f868201086b8020d98501042413c36302b28211c1a14110e0d070500
                else
                  if Nat.ble 425 page then
                    0xb60fc0114f1440127fcb804193f10802d88a009904fc10316aa00118fa91000668e010030d820390b08016d4b90087b4ce100ed3f401152c280136b8900242096005b89b400b6cbb8806ca86100c584800586ae001230100043e1990085772a00875734011aa770043100f10054a9620014bec20364500406168d00868b1820081af800becc58801947a020aa00400899fb02004941002606e6020d55ea004f43a8008c8150047c0440022c27221f1d1b1b120e0d0b0a0805040100
                  else
                    0x3c10c00462c3f0025280c01016770023bb8d0206fbc4010baea21010192c023e0cd00132c69100fcc48100a49f880088ff801081ba0080983c011f6ac8103841a0804daa400861c9a008937c800841760407f4381005059200833a48203c3438016b24b004b3e640091641001189d02002f7e5080c0b141014dd3500064110014a1dc0028711401107f44009e0a3040398f6080405622004facc00b92e680158c23800381640101d8f801015b580161afa10041ee420081d4c020fab38044a6b40803f4942003d80400836498022801310049a2a201448f8009db980012ba060041342c08184d94103048180100984008008da011e84c002208da10036659080423e3a38332d2a24211a15110d0b070300
            else
              if Nat.ble 420 page then
                if Nat.ble 422 page then
                  if Nat.ble 423 page then
                    0x14fdc420346e908007b4800149e381003cbc4803d1168807679e080d760a201838200429a8d80141fc40021911e00533ab80120b1b81040d73008238bc200efd4c009c9af001389ba00441f00002345240832d1a00463ab100484b541000b434023a15c00408206004ab6701010d984801da058022080000812054801e71f0013c5200015413a00296e9c100af6180086eb900272e2e400d9c4200962c48009f0112003dbce10056a3e201ca1cc20278f60014c62300498a66008f2350021a718080284a60043332302e27231e1d1a18130d0907030200
                  else
                    0x757e3040639d6004aa0f4023e81d804501660807fe40400c547800ad753840426e00023b984801f60f000bdb918026aca7001c208201183ec800a9b988203528e00169bac100a18cc009abdb04028304008e482e811c725000760490016a63a00263f1a20089088200fb7aa004c4fa1005adc80098152c4024edc0023347e10036686008614f020083c900107880080f3ac6010df2e00117fde00202870080fa07e20090efc00a7b440012e6de0042b1f8800483f8203c6d28026bcc1100b041c00440d50043942d08062cd8080406980204cb388002861080492094007d40a201a4a20202837a0044efe7008978280050b7500110ac7080098f4080413e3a372e2c25231c1816120e0c090700
                else
                  if Nat.ble 421 page then
                    0x172f1c202881d001467a800802d5800404dd00230b5880245fad002ec23400931350403dc1b002644ac080a3c3e00541920021996ba00129f0200f65541002b164803ab418025ac49040f97640096994c201f5140403915f0046c6cc004c79900213ad080279344002e0842101a5bfc1026c16a002f0bf100a4dba20102fb840261910046fdd9004b5720005339bc401caca80430577008130e60117905c0206fc58807cf7220095ddc100be828400cf48002418f90804e1ea20079ab802186ef8041ef5c00433302e2c2a242220191412110b09050200
                  else
                    0x3dc7f80458af10028207c004a078800847f10015a09c002e90b8005b40c0400a5208400e9a50800af50005f899410161fb004290d00044b2960105780c02091498807255d400c7e4200379db800a36760803fca50806af76140768c8020be5408016347002255ce20030ab020398710406e2dc0088fdc8200637f820011d20805674e002a3f1010132ca0101d09d0010d49f080b5f70800c3ef80233b620021cced00832322201f48d00237a1e8015b86b40099b0e004d46e802185910802ffe40805b340100afec4201650e040278df08044b5020081994004e323001198a2100ebe1a0119d0b020214760011eaac100db9a80046b1a8010aaf500877fb0020bfac8005286dc2021df380438699080464441403b352c2a25201e1b120c080500
              else
                if Nat.ble 418 page then
                  if Nat.ble 419 page then
                    0x38cc200453ddf1008ea320050f674008d6f20010eb40004048c8200f4eec080f6eb0040eba3080e80d610198ee000a331b801419190025ab1210095978023f32b0017c027008c5b300096b9544024d218403e2f4080602e8100749f0021825b0012a7340043e39e08047838008817388079a6c0109d706008c3b54200aeada0010e3a1001a25604033b940084c1200170e730042a622100de7b4020f662004154af004044c80404e1c4022ef3800158b2c0807b780200d10c0100af90802044e60802fb3e011ed6d8007bb0f80258ce5004543562009ca9001118229002029810094602201d909800ab98900248b991003e37342e26211e191713120c0b04030100
                  else
                    0xecc6a0118b17c00a71c1840460870042dfaa009a958c01361101003b7280806fa361003c52400bfb318016ea4002079750100ca0ac200c62188043c8a00487044009c557c008d67600119d9c0047d124004a3c5c020aea6a000f7be002067d2009bc5cc013145881067f3100878c5200890f480099bed00130a170045bdd22008c55420238e88043ce2a002510321004fc98008150100100778002f5ff800864cf400b2fa38102ece20803e366200674ac0085f3a0405eed7008a98de008b06a4008f0638020d553080342f2e2a2523201b1916120c0c0a050200
                else
                  if Nat.ble 417 page then
                    0x618a60029752e10128bac00b922c8402bcfc00287aec0090bd48009f490080383670023d592004b7b4c00863bc8026df9a0805599a0049e3b0021202c0026edd10806f430101adf7400b0fe188055e2b0020552c009fd7180092a508806fb2f004d4232101a0b1000b31c48805a2a4002a3ba60051a8c0401bf48840214b50029b6442017a4ec4012e311001dbd3080c860200560ec0009e84a00120ff7010cf41a0059280c80321778801011000205c1c801d3a4008388d40026f796004bf36620145818011a277801330151005361820092f9c020c4b382068e1e080a2114008f5ed41012274880010970083d3a3833312d2b2726251c1b18140f0500
                  else
                    0x7d800080bc17a0049aab42014f41a001b2370802fb34004218940217ac68011e61b001fe5cc00953850201a8a804030b4a00254c041009a928010962b0046f182004d1516100891b8010f40f8407bbe2008f1fea201d2dbc008c29888016c1f0025378e00424b8401319ee00148d500408b4fa200294f0023e2930026258c080ba080004b37740090c1804017e52080c269208175884202c9c000448abc00487c8c010ecd1c008f62b88012bef001fe5b4200afd5c0087fbd8017c1b4002e2ca4009905242030f518044a1a9080512b00048db24400a53500100afc100a415c040aa900020425184007d300403d3a3634342d2924221e18100d0b050400
        else
          if Nat.ble 400 page then
            if Nat.ble 408 page then
              if Nat.ble 412 page then
                if Nat.ble 414 page then
                  if Nat.ble 415 page then
                    0x1c35902032c9f20056196200424f6009c7d88082c489801494ac00282ae6100e0ddc00af93e8014de150800fcbc009b453800abbaf8806e4f7004cb91a1017cc04021d1b48801dbe40041ddc0009c9f540230f39804596ea004868ca008fae88080d73880158e1500471a06009d863840316910013bc1a0043d480010720d900050daa0078f16008b54a400409804202e5bb8406c50500268062101b7a3c011e21580218ef10089917601006b24200c08500413e96020f095c0055432020186f58802066d04033332f2a27251f1917110e0d0b08060400
                  else
                    0x1c7b30809937400886e0000a8c1e20031a90100535d610038bfc00b3f470404d167080806d21006f8602003eb78010767a0807aafa200dd38c201b2d38042c00e020f80b8101de458102fc178405abc20804e90e004720e4080635a0023cb22100af3ca009b8a29002565e8403201b08045c24081e57140135ebd0014e62e00295c82100a97b001090ba802562a0400ab91000899f4c20094d10010e8c6002d9564101328bc009e5d6080341de00202e0600401b38022f88f80158518400afb320110fb7800951748010107e080e3e56201b2abc00ad79684030211002cc9ca400c0e30201598480102cea1003d3c3a36302c2524231f19140e08060400
                else
                  if Nat.ble 413 page then
                    0x137c403e0668022897d0801a784005a33d4011e8138013c5ae10068d2a02140c4c01354bb8402fab01005ae480059d73001312de801491d710005ce4401bebb40422a2000113f4f008218d6011f6d5001395a688057f091002d4c60040790800a903588034d5110066f240105c6b00131a180016ada70010a29c101b9c2c802a443880022260040058a009ebb482022b4e10017adc0202726231f1e1b17130f0e0a090807040300
                  else
                    0xf9a720110f81400b7a030012a5f4100179320098071d003d7590203dbe0008724ee008d74d8200603f2006aea110043e16004222a400bd4748204310500407d7e010fc89400983ba004183800020db86009b9a200137b80020493a100479dca041c99810016ee92001f7cd100ac8180051522c01342198804ba2d00227776011f9d4002149d48801298b0802422211f1e1916130f0e0b080605030300
              else
                if Nat.ble 410 page then
                  if Nat.ble 411 page then
                    0x38b920015051710094ce0005d1d6c803882880256b2f004956da100f2b08401cc770011c6c80089023c8006a6ac2008b2100109dd208004d0a201cdcd001294720081ef370200fde201000a94203533d80254a2d100a1ba60094190802233c98013d54e100dd24a01194600402464880220efe1003b68c0045052c4003a678047ffb5002d9e9e0051964800b0b428404feac100416b2011acdc820340dd8016805a00231e8c01031ae440037a80027ed1b080ee836201ab064402beb200253cc80049e3f8080bea08203621e0015dd3d00836332c2827221c15120f0f0e0a09050200
                  else
                    0x1c2c5801318430042624e0029aa7e010396740138b100043ba4b100dc862201b850420342618802d76a0804c52c0116aa08041b47f0011e01a0042967c0040dfa820169068016004b08011276201b16a8009710388026f9c2003bc84080753c8023d62d8026150d0042b52e009a6f70012e83b8014b124080446ae1003a8242022c3d84040c860027a0280046d5c0008d9c98021591800821a2a10020e58013f899004680290209c8e220030f2010398f900267b540044e8cc01030c8c4004e118407d5db004912f61010533c011950a80203a95002bb3ac010bbc3c00912e48020501d1003b3836342f2a2927221f1a120e0d090400
                else
                  if Nat.ble 409 page then
                    0x3fceb08064a35004af040009519d0201d455001395830044c19e0044371000a47d888014c9b00818a20008977540102b7f8026e633004d23c40055fd2400891960407e403008c9050100dd68c40130850041be7f00804588004d1a9c01172608011502f00414d960057f824012ad280803f49700434728010454f8011bdcd8022985f00211b88005b769000a359780221754008c4aba200cb98001084c98017a87000471090100cb374021704c82020b3400810fc4005683f400ac0ed8024949a008ddbea00869ae820083600026222e008c3e8001116f0400924608021c2b50803a322f2f2e2d29231f1a1714110b080500
                  else
                    0x78640004eb0c800966c6c0115f330401a1240042474c801f43ec00acb7a80444dc5004f4d92011c73188021eba840411a208046a88009d612001332ac00160f1f0026fa240049d12c008bdb108077e3d002e0bc2201bdbc040365d100466050004936a6100e5b7c02197528024704410054fde01076808008687480105137002c116c005728b400a203d2002b692100d48ae008bede4010bc0d08077267002bd8b200552400200b09f001127150028890410042d18020852b0040f6e2100a42d02008e61420107150807bf65100bb716004b74d4012dbc3001008b2080393330302b251d19191814110c08050200
            else
              if Nat.ble 404 page then
                if Nat.ble 406 page then
                  if Nat.ble 407 page then
                    0x3ee60801592f60029d5da01021fa40134a7684064cff080b01be00877d0c00aeac600819c8a0041a51a0082df380200767a007984c002d54c001185394009eca20021964300831cb2004d6d204017053880173a7002e2952009a5020013114b0045fd3b01034dfa005843b4082760384000da0008fc8d6041592704021a6e80216cb5002da5940116bd78011f55200136e211005af26009946840090179a007de020807bc08201ca878402d86f820584450806509e0058cce420277cc0016aa02004ae5d6200c5a5c2001fd2001683c410085d3e01055c8001068f20010320b0023a36322d27241f1c1813110f0c0b090500
                  else
                    0x3f3170012b4f50082aba620050ee020004c30407c0b6004b029220103738020f5b8001455f5080f5b360109a654100d3870047278108026610101465f40218d8e00259718002aa17a0043ce980081b1000478ef8080e5542004ebe402016cbd00122c820023d4b81005c5c8010367f8017a66500278a7c0107b3ac00ad3b3840125c10800af48008ca4840218294001224ed008dc7100097da5c0228b5004006adf008e9f84200fcc541005f9b0012bb0a0022e292524211f1e1d1914110e0b08040100
                else
                  if Nat.ble 405 page then
                    0xb43c404355500405490d080a435620093af42004095100042e200204728009447e8009df6c00120244100377cc00444a8c0206204801558ac002897ac009e92b00131fe5802634f3080ba8384002c3a00235946802208b71006cb1010011548082b2dd8404f8a740071c98008dc87020143b80011a36a080216de04028e6d00309420805dbfe002941a410047230203e36300859c9c0046ae54008c57b10016fd00022aff908023ae60400bc6800b762600267e730049b46400922ce002236f404065b4810088ea4040d653c0122b74040418b5100754e4009fee00013186f0015a31d008a635a008d9d8420132000401c6d900436824009fdc50203b0c60013eb3d08043423b35332f2e2c2a221e16110e0b0300
                  else
                    0x1b04e0021ceef80130f6201057d320408121c00b55970406037500284460100bf9540120b500101b7ee002177fe101fa66c0099263804088cd002ca1f21008d015002cf040104744d0047fca6040986dc200a82d0045b87900216844005ea8700220b808401888f0020aedc00591038402b2d2840526a4004685580093e23c401d28a8040e0fa080ad9e80113b584401d7fb880006d10807bf242007fb0c403763520067e9a004512e600869c3401345ef8024abe110041e2201043ad42024ce58017cc8c002d438800936d94080beb500103d5200237322e2b2826211f1b1714100e0a060500
              else
                if Nat.ble 402 page then
                  if Nat.ble 403 page then
                    0x143d2c202315d00144f2008088d14004558101000b3d8086225700494f5c800e1808008b8d508076ec0004c423010127aa8403d7fd80276c6a080b679a0112a56008192c10801f16c002fded82017d02800af5210044ac15004616a6008bbd400800b0a0204155d004730b01005904c04275f38013ddd9002464b01005b880012cd61002248dc080b6646011397b0202089008040693004512dc008dc22c40363f508060a89002e3d540053c12020264af8027f35d002fc7aa101ea03c201df348017d76f10096df620061b2c01056120404f986004d6c380051a11c082001f020393ce0043b35312e28211e1a181312100d09050400
                  else
                    0xff17a101e24b0012b4320013c6280026c970040d0a302011a6c8010444e008b506e0093cbe8009f3f5840374a108048b3400416114013838690010efe0800c678005dedc80139f7880152b96001123cc005b84cc202e3ba8804424500453d3400826ef00104d6c0806faa9020929381006bcd401023fe0020400f080bc0520411b4a4009393688017a3f40026db2201f21041032c588011ffb310008356011ef6cc00968370021c3d300259906004761e0008380a04070bcb080a67ce00884598010929f04071616004babac100ff784201633000228aa0002e004208157834801e88800432ce60023c342e2b272422211c1713100d09040100
                else
                  if Nat.ble 401 page then
                    0x7a93c002e3e16201354280084e600016e7f5100cedca1013937040166288102c2f1080141a68018ced4202a5d684042029020b9d580055e864021497680478ff1002778f6008acea4021016d0020c22b100b6a3080027dcc00bca528805f481200ba888200e43800090806802116ff0089f24c004900e820074998026e03e400daa504015f348200daae0020a5d7010e5276201b3318011229ba0010b0f00418010101b6730202482b0105b5130806f06c0089a08001088cf040045cd002e76b410141bd020198c02007fbb5100d77d400963fe4202c7968021bdb500239352f2c292924221c19140f0d0d080500
                  else
                    0xdc46a011a04f8202a9030403d7b91008f36c008341041001cbd802511b5020247d0005b175c402cb088804ea3d0105cd280107f574200d6d380225fc0080e18b8005187b00118149801208c5002e19ec0041f4a5003997d84056f73100e33ae005c224008245ed80474643040bdce00056c05800996330012e1ee0022e178021a4e242033df1802353d4002169da2002218020009948407ed8b100f85fc200a4558200097780173c41080e3de20091c5f40097d3682011bc510064f3e0047f2d42003f518207c043400f1f3e00599794009c63f804387f0002383431312f29282422201d17110d080500
          else
            if Nat.ble 392 page then
              if Nat.ble 396 page then
                if Nat.ble 398 page then
                  if Nat.ble 399 page then
                    0x1800ac20232e400114dbb10025b5e009972b4012a9149002682100838808400607f40206b918807baf91005d1aa2003ca54403ac2e002471ae00886bd201090718203088f0025911a0048741e010e97cc00bda4f80446f8708080d0c100f69dc0112ee400219ff5008f0b740099d4f82020c130402aeb5002213b0101f6ce80133a4400152211004938d0201028e002332278015c7450048bc841015dad0023b3cc80255df308090b7a0411bd100132d27a00239c5001d7982005320b0012319c0012d9f00081d21c0095e3702023d1080125ff000448740011a80540118a74820208bc0023b37312f2e2a26201b1613120e0c070300
                  else
                    0x63b18080a6d64004f192c0134df8001616c20807a11a004a7684023550d00147cd21008f9921000e7a800bfb598406cff604027710021814180128b5a800baf4b004e8b7400595f3c00ac7f88404c9e9004b34b8100fc4b402111308046af51004b4e34008d86542014fe800123a87002bc2da01116ba44038e9402064065010bd9b22014f6ac021abbf84024b4210035160009da0e0201b1e408027aff020e8b98200b5fac02146858013e94600243d80101b06dc0131657840452b51002626e005e21d0021ac020403029408035322e2a2724201d18160f0c0907030300
                else
                  if Nat.ble 397 page then
                    0x39ea10016585c00888c5a010d3e18009173202006dfa00293c86004df6880100ea10807312f00270ab6100af7b8202c02d0805012610073d0e20091430200d60a88001fff002cb29600506c7800bd6770806ded0002e1c3c101bd121002c05f0104198e080544ba0109772401068778400467a002b333400875b7d0009e4d84010f900801d3b4201e33b008373670046a2b1008bdc94004ef6c0021243c0802108900219dd610180d58400fc808011e902002261cc011bd0fc4015e3f0201711d100b5bcc200ec2f4008bd56880003d7100ff288009d65d000b94608206dd98080d3e222015419802097008080fc040040eb740099f234403de0300248477080904680107f7e0080cc10802035f608046403d3a3432302a28231b171410070600
                  else
                    0x3fdd9001693d9004a6d2a004be289003c1d98015e976008a75280114322801159fe00108886002f4a62005bd2d400a227c080735b00087e63a100ad998800bdcd8407d0a9080f7e0c008abda80110e3e802676b8008980e4010d1d3c0238183008662c21005d5c20085b48c0117a0700157d7508088866004d8f5c4034fb608034b3b0804aa2e005d78b40226a82000bf74800260bca1005a15801048f4820010b0002fbaac009a0d202022a050804113e0027537a00528e500824c53002456e01005abf20406825c400bc1ea00105b400236322c2925211e1a191613110c0a090700
              else
                if Nat.ble 394 page then
                  if Nat.ble 395 page then
                    0x2932d8043eee30027318a101b6f4440347b28406674600888764100d73a40099bf8800a2280004b07340112db8420231360802f2a80082daba1004e0e0008dfe288072b550085b8d2100001e400b10b68024c8d9100170440041924c013bbde88067de0008215ae004f5b8c011ab11801180d600421fc4004bdf7402015bc1002750c002f3e20009abcb800b1a890405e1de00439490201f504840191308042c25e0044662c005d79b840302398014f1ab0082e2e2b241e1d1c1a16130f0d0c08070300
                  else
                    0x6b6970046a532100b051000b2af78405f58700294ef41011e334081ba5b0023224310027478101f061c013bbe18404600b0801da84201b605000a4ef3840406f510079fd8004c92d42010ded80408ee3100fc5f4005c63b0013025f004566e900480db80055ad6c40253c1040435be0806c7742002b2f02036b6702048902004666b2008b39a802120101006e3ba100a63901010143c2039b4a001337751005d30e0088f688200f7e58402d8700404d182040635580088d5b804767a310078198008e1ae001194d38402db35080f268e10054fd400bca2c040693c8100393633332f2b26241f1a15120d09040200
                else
                  if Nat.ble 393 page then
                    0x3417e001536120015199a005de230203b02c0406c4c10049942c010dffd42002c88004416930026b9ee0084870820004b180167eca0108d8ea200b4f14008c5190047640c002c5ad0801275dc01125e184079626004a7eba00529d600108de180465021002b1d561012cf0c2017f9d88027e380089d1d0008a11a9000deb20045fd77020bcb2a20089114200d5d10025806f004a6b3c00931bd00115d151007e5d7008bd07c0413b208012739900137caa0406e7b60089477802111720011a5f0004d495c011c56d82031c660025c861010a8a442011e024010f8348401a2ec0043a3733312d2a2925211d1c191511080700
                  else
                    0x31c3b00813986201ee5380826b70040491890085ee2c100a3e2c020ce640404a9500041ac00004005ec013d5710205692b008e451010131b000225edc040382380086c792201fcc34083ec3580253c270808cb64010eb7bc023f1ab0084fe660049a5c2200e0998023d2ef840416e7100702d24011237c200b6448021590b4002586a1001fa300132bda802294d4004cbe100052505d000b4e3801030e3004efd0a009595a80094871004143500081fe682002a7a50003b9200175504020e189401188e842030f9a010394d808049a760105602800bb909002536a10809e040008ae964020eba8080036734003d3c3b3532302d2b26221f1a18140d0600
            else
              if Nat.ble 388 page then
                if Nat.ble 390 page then
                  if Nat.ble 391 page then
                    0x1a0b7020283550804615f400465582007fe98022e2e10023369a008f95aa00979688012909504014efb1001e7f80114eed0012949d0803ff710807789c004724c8400bdc90400f3460025326000893fb0010e0ae801745da00261f081011cacc400b43d0021230e080e960e40014a341035d0180455b430808a030200ca3404002b8e880449940107e584010f78d4200b3230020b2a0080feaf61013a2302020f910041ae3f0027f27c00480c4420016f180421efa0043b616011fc205002fa5704075ad2002566001007f428200d304001158400023732302b24211f1c1a15100e0c09070500
                  else
                    0x3be15801711b2004d8b5e1013e420011347f80125a0900239aa0004529e0020970a0046e19b004669600082c420403dfdc80449eb90204b1be2002523c022586480246250040414c2011742fc202710b0402850604011aee2000fcc0203a78d0046198a080a1b960803a1e4023afc6001736fb002d9f6e004fdfc020353b680118d140029c3a6200d4918011842b0107e3df200f6a740056f9e8012756000243fa90804c33601073a78203d51880172ed6002dd01c005b2b58006c2f000150b51002a0f5a010cb97c022b8b8080247d40044785601120b30103609d80459422002b17982012c3140823b10001412400040617c0819a98800a496e20034f37020267c600419610013202000429ffd100463d3a36332e2a2624211a120f0e070200
                else
                  if Nat.ble 389 page then
                    0x176978012966b00404e1c009c87f0022cb600013e8950020d60a008824c0010c76b10005c7802005b5008005620011759f0807d985004deb3a011870c8202dc830404a88410079faa008bd39c011550104001e0000201cfc4002fee80132f5f880444c92004a5ca011bdc3400a6d960012750f0042bf9c100425804019e440016a109080bbffa004d5a6800953e388067660002c1dfc040eb8fc01092168014500d00240aea201470dc021f59300434e31100592ca009f4f44403b3d08803e02a040322f2b26251b1a1712110d090705030100
                  else
                    0xdff80041862ac80251d68403f17200475934004b13fc008386b82075e3c00243e5e00823bcc00bc9c184076e630205fe2e010ab9210035158001207420802a298101e5868012e88980254d000804199c0099ee4800a642c0014a9e90028b42a00894f700414bc71004af85008787be00278240010d1af80409411002351b60059b5d400aa3c800145108004f5bf0101a9c20041e4f18043c42210052dd00046a980083314604035009004e2640009798e002048118801b52800430292622201f1b1615100f0c0604040100
              else
                if Nat.ble 386 page then
                  if Nat.ble 387 page then
                    0x1eb66440384a40024ed7310052f380108cc80009fc2f840140ea008f2036004abb902013e2c0020d5700080006400920cdc01225a284023dda0012a39e01030e74083885c040539f21008e31a00891adc010bb1f8020a22d100bacc8005240300082b85840756a31009fe0e10049d9000b8fb98014e3af008585fa0048459c40012f88407eb460808c27e008a00b40106fa2080391b8004108b2021eeb981036b098041bcd10027b53e008f6a5c4031dc58022d42d0809a970004febb420141c200225e12200332e2c272727221c1916110d0b08060400
                  else
                    0x3cacc840702d0008af05e010d5bdc0118b100046dfd40205926c0048d9a8200d6750807eed2004f3eea011b3c98009614e008276382001af5a00580fd820149f581027b761003f1f60090bf38201459d8011a1b8002e8532011aeaf0402d5d90406dc9d002991e800470c34080cdd20010bc38100dc806009b2be000a98a790023d9c00238862010559e9003876d0045608b008301b801014e6040022aa80275697010b0a2c005c7c2c00b4b3d801794710045adb000855518400817e0407ce50002d96c6005993810017d3d00417ab000236312d2723201d1812110d0c0b09080500
                else
                  if Nat.ble 385 page then
                    0x14eee44023c850804b2a30022d85e100587c80104811001453290082e300009fa12800b82df0042bdec0021e8b6101b8b2400b691f001667de008c059c010b9ef8010f63e00812669004cf1b2008abbb0009283220021b1d0021e6dc201948ac401904b004402282005f3b2004b07284006f3e8047148a0048e21a0049d440203d74900167e05080cb0dc1017f90000aa7e88804f5950028da26100cd3440097c6c0020ee9708019862011dd580403aafc8026e6420082a93a00938d080116cec0012a46c0020cab0041d199c20320d50014cfd20044a84e2007e9e000869838800cf8b1003b3935332f2823211d1a170f0b0a080700
                  else
                    0x51bb4100dc6cc009295b402166e90400886600874904009238dc0112be780209a0c001b935420135190042639a82026a5a0047fcc6020a32cc0103ad4001400bd0045973400489ded000eb8a804112af1001db22101caa7000ab91f0024c22000288b02010ad2d4020b577002694360025f36a009e5c60202cf328200d90d080cfea401150aec013deb680169141100ced92008f11b8020e6668800c600080f39be005338e400a27c5804571ad00494242014c413c100b2f408002c9d00431302c2b2824211b1513100e0808050500
    else
      if Nat.ble 320 page then
        if Nat.ble 352 page then
          if Nat.ble 368 page then
            if Nat.ble 376 page then
              if Nat.ble 380 page then
                if Nat.ble 382 page then
                  if Nat.ble 383 page then
                    0x1f32401339c500465e17002aeab20114b264082588900448f29004852fe004b7898401449a801165d110093c541011468801223b28010241e100c95ee100ee364021a87c801263ce00426d72201e682c401201300174703400df7ba021a724410143d78022432900814f52021d934800a9e1808046a311008b37e008526100080b0e04067579080c054a041119f0011c142840065bd004e1666201a26d8021e3a60040e68e080f46b2201464b4008311e0406d36608067a02041bde5c0134b420015e82f002adb7001041d0c203aab98803f6da08053f14201f051c1035c5d8013697b00413d40004209c0043a467801042c10023f3e3534302b29231d1814110f0a070200
                  else
                    0x3e206801692ac0026b64c200c1ea82034618001613071003806c02183e900128c87a00016ec100e7020200c49e04005a8e01065b9900463dba01118d20100ba5b80478330008d18f0080a988c20351ab8011ead80043bdf82018a0d420280a184041da2100772a6100899b4080c97b001548ce00262bc000567f400205760801692b100889e56011fb83400a8d668013ed8008021fd82002530801329f6840232bf00444556004610b002312008024fe2a0022e2a2724211f1d1a17110f0d0b06060200
                else
                  if Nat.ble 381 page then
                    0x7cbf1080e4d4408154c5c0122fe00802733404045fd4009e0ff8083398900146ab30021365c00810118203cf62801719b20049a9500103eea80217c058401cca3002328c601009db0403567d0015bf6000880752004c848400810508206e293004b37f0010ba0b40110d378401d9f308033f3e005c43900235f98800e953f002c205c004cf79c0209cfa002329d71004e0580056344c011e96a8807bbf2010d7b181011d2002011453004745a5002d00f6005493e0401af6a8011c52c00201c9a201a2fd801275b184042c1b0047fba2004f5bb8040fd1b20000257010a237a00477c80010bdaf0200612d0083d3734322f2e2d2a251f191715110b0400
                  else
                    0x24f7e101dcd3800bb26e04070c1c008ba5e0201a6988011853d0011be9010032704004492b80102a098016529d0801ff18201d6878403a5968805a468002693da0044ae98403edde00178369008a8cac0106aab8400c1f482015f85002291b6011de3d4022c1488024c1f5100efc6a201891c8102bafe00140e12080250ee00821bf02001a9c801485bd0808700a0103ce5c400018e804602ff002abfc201077b9c020a08d80179864004a3e5e008edd38008d8ed8021cf61040fa5aa0058d050009cb088011d66900238088201a3130012ef3f8013be54004383733312d2b261f1c1512110d09080300
              else
                if Nat.ble 378 page then
                  if Nat.ble 379 page then
                    0x31f0d0025e84220044454023c77b8044613d004395ca10043c4040327db00176b71100d8d581018c854021a0ef00424a3b002fa1f000550710402780f0022a7160041a246005cad3840332010206079c0106a7ec200cf06000b2425080528660807af940105dec800b4bf80024f2ce0409a9e00810d210201e2b00402afc9004fd0960215bcf800a3e7f804394330102895e0802263800bb86580167c4a1008b2600081922420393058403056a008004fe008526708008e558020776f020312e2a29241f1a1a171613100f0a060300
                  else
                    0x794fb004b28342009f13c008337c8027ee200208edb00050fe882021f0f80242c82002fe2e8041dda20202c7b3200655d5008ab610008e18dc009df0c9001d934008eb9da005c22a820261200017f2d1100f26ea009df388201b3a000211d5100480dc60046db64008c9ac04038f8500254bea008608c50004eaf2005633400879bb2010ca670202f65300248d04008510280405ddb800a2e930402cdbd0022fbbe0401a6d0008bfc188010c7b08005d12201b0d9c00a9d1400153041002312d282522201d1815110e0a0a06050300
                else
                  if Nat.ble 377 page then
                    0x7cb17008ae72640132e40201f6af8012384e0022d0f2005db1844035b6f00233c7f0024741a0043092800b6850804125ca002e5d0410127f5c008144a0805f774001bda46009632bc4026d4b04030c870084048820036218008314400167c320804591401052134081778a0016c7ed0809c772008bdd0c008efcc00200785008df95c0084bbac009441484030e32100401b20042279c00b54818024e0ee004119a8100cca54401343b00110b0e080f6e682010e49c00882cb8017a8bf008d9fae004a440c40337178102c128100352f2a28251d1a191412110e0b08050200
                  else
                    0xfacf22005dda820012da0016145a004b47ae0043282c40013e10047fcba002ac89e0052d5fc200f4010041abab01007e220096dc65002bbf98014eaaf04067126010457ac400837d0806576a008b60560107f03401035c000168f5200283a6c0081f7d4023570a0015d4c7002a53c4004d181c401082200219fb1008bfe780055b5a4081e0fc8013b3d7080c98c81012483c04241bf804394400049c8e420103c8c009093c8402063d00824eb6008433ac043ab9c8022b5694000e23e011b86c000b545504056b5c040a8f680096d0fc022c8b980455221004396b8200036d800a20518083ff711006d3b0101ef9d8402f7ce00147bdb040660fa004c881c009888b00130d85004e27682019e7080226c8e8401c6e80084845413b35312e2824201a17130e0b0400
            else
              if Nat.ble 372 page then
                if Nat.ble 374 page then
                  if Nat.ble 375 page then
                    0x5e7d3008470bc00531b84011e3790026e948002ca40a0056d81080173978407a8df080f26141019390c00af51900454a3a00234bd02019ac18402ffc48802187e002114f2100f6990013e4a98047919e004ce8ea2019575020280b30024532f00275f020044f2f0203765f802553c30024951e005e8698203bb7500157bf200841ab8100458184038da180166eec10024c42200a0be8200f68d840564cf0809c61a200c30d84011f7b0801ad0000246bfa4004e4f400b32870206552d00287f28100c68542012996002158101003533312f2d2723221a17120f0d08060500
                  else
                    0x7d6d2008db87440189ba0011b273004ee7d8009c4969002f2c00404de390047ec5e004f1068040322200864cfc100165b6005a1b20012b5a28044a7b00047bb0a0086ba38010cb6010014d0e002da9fc10137154021eb9804016fa0100105761012d2ac011d88b00122b2a0201374e011d3a9c20271d204036a18004e59a00416a774401cec188008625004c39f6004b9d940093d5700159624080a5ee61011c3144022b4e0202cad20021a044005c1344008986a80112cfd00478cb600815bc002201c88407c952004c1b7c0051c348011815180103dec00405ed0081d09c802380d2001519fd0026d53280060ee4008a49d88006a0f002403c3835332c2723201c1913100e0d0700
                else
                  if Nat.ble 373 page then
                    0x1cf4bc0138db384038b79080a26b6040cbaac013db468042c3040042bb1e00408b5000be5570042435c100a78ce005315c0202411784047a1e002afdea00496e2002348cd0801ce89002414f010077b84400a58200877bc0002dde540057be1000abe220025566c004a2de4005111842016ccb820179be100148dc80067bd8010b1cf810082bb004fc6c020198d00012e1dd8802690610086d7a010fe4a401186dd0027970f040f2416401bb95c20237ca80238165002302000043f71040029d4004686e6004a712201105f184015ae38042572702011e3a1012290c2021973804772cf00288f5200861b6c010773d080090400023f3c3a3634302e2c291f1c18150d070500
                  else
                    0x16981400920ad90007a030028b6ea100c56fc01133060021006f0021a3fa005f8af004277ae080099f20209b8c8010d3fcc01133960080dd76004deb16101e086840260058406431d00876062020ba97c013e0c680477f07080ecbfc80016c34083b2150022c44301037cd020024cd820026e68086bc160026a1e4080ae8e000a24e980104f45002dd48e101124cc009d43c8402b8d6002247c60080cf0c00b77280405cc76008ad4260051cb748026d650800f0492001b50a005503100229a9d80109889040fda8c4015c1dc8025d4c004315fc00237342f2c282725221e1916140e0a070400
              else
                if Nat.ble 370 page then
                  if Nat.ble 371 page then
                    0x1f8eb40131dca8025610b080a3e30101340a000a2b320203496d08049902004e1aa80106bad8017a22a002d61d40114aca0402757d8020f3774001459c081015100083d808027d854002e89ea0098f1f4008cc0a801060b5004040760097e2680089bc1a007e8c0100d21382015eff000ab3a380138b0b400320ac0055b7b402168168022d33a008fa5e6005d3394200fa9200117097004e73f8004f3204800f9b88040a35d004fc646011a1bd401283110801a066002819ba004b6f1820167ca0081b67e0082c1c82002e924080374a8016671b008b74be009c6e2c022754480238b220023b33312b2923211b191814100c05040300
                  else
                    0x2d62c801319970804a57810068b9001320f60803e648010e6558009c99c400b662e0024a4380021d4d40090a680021a6a58402c23100422238200183f40132fb2820655f0080970b2008a8e70008a5390405d950100cae081017694c201375a8801551908028906005ad4782033ad40405367e080ee96e00538f0401226e90013e42b0046296a011206bc01348468024397d00251ab2201636e00223cc08407a0dd002e8b7a0085aec4202b7528802ce8f004700a20106e034008c5a90040614300432302e2c27221d1c17140f0e0b09060400
                else
                  if Nat.ble 369 page then
                    0x6478c00214172081f6de4403da7d002584a9004809f810020b440080e990805f910100ac54e0094cf384026ec88014079508075c70100d1d3002090bf8010cd361006f050011a3bbc203400c08048bb5002640e6010da768400d60a8806f5b1008de3f0081841a8021ba51801370030022734e0056dc00202c0cf840036cc0021581810102458009fb03802305430800e3600052630400a45f300112b0400222344101e5cc82028dd402048b5e1006b5d2100ae9bc021340a0406af4c00299d86008a55480093b06002269780012fb5a0054659020187b80400d65508094da2008c7698100c61288001d950023d3b352c2b2725201f1c1b17130d070400
                  else
                    0x2fecb0080b7880080940c00b3fd308021e6e004182700041894c00be38180166ad7008c35b4080e84f80119d8880421e84002dac980103c5980081f730010179308069eec200b95380091d91880046a100404e9c00976be8012acba8804ac92080719fe0080b9b400ac7701003b0781003c4a60081918c102a9b500139e0e00845322010334404004e488407f4b5008cfaaa0110e6b40216ea70015e00a0801a43600822d30043d4d0802710a40041e114041d0b7400a194f00234a29080586a20107641c080e3c9001641b7002a7a84008622e440057f88010197a0083936322d2c28231e1b1a1815110e0b0500
          else
            if Nat.ble 360 page then
              if Nat.ble 364 page then
                if Nat.ble 366 page then
                  if Nat.ble 367 page then
                    0x3c06480268a5f100ce4940051d49c4019ab420028f37100eaf262010dc200096e908040c1fc08094b9c0089c4100090ff30400cff3080177341000ccd4023f4068204721f0085d930004976dc4008042804614b8004c2236005105b90007a6c000fa78b008e9b481013472401225b800218d930022c82020027f100137be40403b25600248892400fac40201f0ee0013421b1001db52011aa318403510b8025c7770023949c100156f440362a8801481d7004625620400d5ac103e9bf8026d47f004cc1400818096840055508086b800002c466800576ce400a1d988023fbc300449e3200861b884005c8188079196080c06de0096633c009b35580124dff080423c38322d2a29221f1b1612120d050000
                  else
                    0x3a433880313f400859bae005ed270403805c8024107210059da4200945641010e468040f58540018c88009e8bc00123e8e0403be98040d23b010195e6001206d2a003ba62100570e00105833c00b46028015d107008dfc0800446eb800b4b638044e3b3004303ca10134ec001220fb8801404c100668d20119b4e0011e1c000117ff508007d0e011d1374403113a80444d1000486624008dfc540419a9d8010d999100ec80c10133bb0011fb718802d3a1004ed410009bc47000b2eff00151a1308087480800f2cb8020abda0017f28c200eb10620184ee8402ced40013568600256dee1009e860010e53d00210c560803e3b3331302a282623201f1b1411100900
                else
                  if Nat.ble 365 page then
                    0xa7ac601034f6000be29b1003b5ec004494500083e564020722c0016face080bb2f6004557482005f7080122a5b0023a42610069d5c080a42d8010b53600262c2a0045ae24013c89f0404b58600246b34801f9bc04038de6040453af00226ea00059d53c201fdaf8403d0d40805fdf400411a2800b7c118044e6ad0406aca820081c78023c9278015f0b1080787b401198f54012c44c0021f4bc080dbfd61014439c101a893a00344570022873c010aa24c011188380141162100302e2925201e1b171212110e0b08030100
                  else
                    0xeb106200a59880213807002197d50022488a0042646801210d60401e3460042182c2019a7e0012df390045518b00894d14100e7254010ac9a040730ed080da29e401aabc0012932e00134bea0023e6ce009f6de800a26520403ff6910055ef4008a2c6c202a6f588037afb02061198004730ac10057fa0047a403080a4414004d978c009d8c8a0038256008d2dfe0085e49400889708026f9d9200bb65c01130d10012502280136f410046548601097b1c2036496802459ee002277be0081bb4400af07e8014b33e00476a56100cb93c02308350015556900286626080d972c041074088002d88004579c8020a43f0008fbed82017910400403a37312b2622211e1c19120e0a040400
              else
                if Nat.ble 362 page then
                  if Nat.ble 363 page then
                    0x7d081080c70bc00988f3c012fc058204779c1004ed382006a89040085c68800f6a400209b9c101794d90022a21801434250803ccc6011d54c4102f80e84056802002a5e40008ca69002119858401a866100014a60053a744008e5fb880055910020a87e010c8e7802161d5100287980041ef94041da5bc01109238403e7860025e50e0107ab840102a3b0807b296001b188e1010f27c20022cc8047b16d004e51f8201bd12840392d388067af9004ac134008f0550009d9a39003ad9c0021bf88200298b4083e9b8801444c100277bd2008d8c500118b8a808004280023a580101e362c203897b0024839508049fba009e95b80229fd98043e03700271dac200c737d0015e200011de5b00845403b372f2b2725211d1a120c0b070300
                  else
                    0xc698210118fcc021a47480113360002f7eb62015a8a002256af004393e81005b666100b66940090d660040a307040e3840041a2320012b8318044a83102045096200602442003eb6840654fa040b49aa04112ab4010e94e0046bec7080af82c005f5ea4009abbd8040bc37100fbeee008bcf4c083deeb00437bab08031e7a0083bacc02036408800083b004b6dd6200f586c401aeaa8101d34a0043815e005a26b440338448085553f0049edac0053099c011b65384036014004602e4100abbcc20144b1880537aa002860ec0045c944012b8f600215405002acfa400885fcc400f74a080042fc0803c393830292523201e1e18130909060400
                else
                  if Nat.ble 361 page then
                    0x15b67820219fd8013ee440023d9f0005c5c6c00b71de820069b80041e816011fdff4403330880261703100a553c01103b180215df30800fef3004783f800920c3c011910580111f7d004fdcf6021638c802232f604015c3400422f9a040ca6642005485804775970804abf602064404023e2bb00146d510806a498020c6810023d93a0202dadc0803d29a005b4e4402204ca8401e0010043af0000419174005713e0406fd1c008c3012005022b401117888022ad1f0802f2b2827201f1c171515120e0b06050100
                  else
                    0x168f58102937204040c4200272bec100cb570400dd310207df7f100ee3b00094096440151200042a14e002c02fa2014edf0009328f0023a79b10052896005f3ae02030f818011ae8e00288d18008e0c180209be1810109d9080028dc08149bd404054cc0015aa56010b27ce0051a484200e0550021a56c008262482004679c0222b5d8407eb34004e998a00556f34023ede000166614002a2d4e100f7329003a60104061910002191d6041e53ac203c3958806da8810087f84040b6af420157070407479c080c462a004f2a14009016c0801a05d100e6eda0057a5040216c9d20027bb00083b35302d2b2823211d1a1916120f090400
            else
              if Nat.ble 356 page then
                if Nat.ble 358 page then
                  if Nat.ble 359 page then
                    0x72b9c100a2390008d449500113f008076e57100798c2080eda500239cbd8804c0e400491e8800936d6c2013ffc840252910808c69c0044d0c0010635788071183002c852e10128f1020152ca8012337e100e6a1c801bd0f04031d5d0403129e00230b220059600840293348404e6af04096d3402120908041ccb58804f2650209802c008c1a1402148228041ae780021b55001102de4401b10780215e3d00823f6a201f149800ba406080708051009b3ae0111e40000895bc0046878308091434004c1ec800b82788013be4600800b08005ecef82030c9f0025edba100a705802140e5c201084300211c450103d39393633302d28231d1713120d0a0700
                  else
                    0x1dc8f0013b18a8806867a002cd17801113e8c010c8aa0015619c0023699a010ea98c02135848010ef66002d8bf6009aea642032e3008059cab400990a6201f6cc8023e960801561c9002a5bd00091133802209790041b5630081d75a00436d1c40055d384016ef70022aa00401379b80082b9480158e39080705ee01060330023b7a38405b6000105138c011fc71c203e7fb8807516e100e41ba010fec0c20112030012aa10002c577a00589ae8022d0460012293e00232fca201773380225e7800448c521006a268800905b9000cec4801007dc0803736312f2c27261d1b1916130d0c070300
                else
                  if Nat.ble 357 page then
                    0xcabe40110bb68011f27e040182c9002173d4009e4f6c009220d00177345002ebae410117928211be1200134358002ec67a201be51c0100bce801669060046fd4a200b16040811eb180222fe80803769c101b696c0234f7f840473df010869de100fc8fc011807b0012bce30042761a005e97d8013493e0024403c0043ff101004a1f4403f9c50013467d002483bc0045af1c200977b004182870802e3ce101762080823ba00041ed630081a32a005483842013c3c00424c7500409066011c596480388d980269dc2002bf064010453e4022fd62804558e6100ab17a1014092c401cd2f801286a90023c3735302f2d271f1a1a15130f0e0b0600
                  else
                    0x76a96100895a4203f8a608054f030049a5582012792c011df5a0042c37600211154101d203001261858404bfb300473a441000c00020263838011fc040021b88c008094c020238aa801381c8002db3be0057a088011539100420acb004a12420111d5b0008e27508018dbb004d7038201a0c000119bc000864f4b002621ac005990a0012993a080301f10803e65e201d2d4800878fb00155ab201028272626251f1a1614100c090703010100
              else
                if Nat.ble 354 page then
                  if Nat.ble 355 page then
                    0xf6ad02018cf24200413804054dc1100a586400486f34403c5f50016f0e7100d66b4004ed1b80099f3f0022d0be004360640048669401038988103d3ec20024ec8005e26dc0138a908802a7c8100fe29c009d361c0135b1884068a2a0046637e08047e9c40033c08080221e004e131c801ac804008e7660406acf2004a68282011dfb420235d28014360a00212c0c005d6d2001248460011daf308032b06101a05d8012ff6c00241aac0017ca260089922c403eb488027146b100b1d30010d9cc8011561000101a9b002e1eac010864e440214f984021a56002383534322d2b2927241c19130f0a040200
                  else
                    0xcac2c0216b9cc202997e0402718810043f420084ccc40087be98010dbd4020f76a0005ba364009fb9b0203a9a7004c8576004ffb2c081b1fc00416f1008003a68009cd50000b85e08016de03080cbf2e00557f102023f9f8024451e080372b0101818f00122eab0023e59e002a9766010d583c0096fad80424918002111a8005dae8000b9a0d80170acb080756481005bf0c203ce2d8017270e00298636008b379c008f4578011866f0021c3661002e0dc022b4810023297f002666900209e74400b23c01005f57b1002cfe80083089400b50250025b5e3004aace21014e670022634580407348002ed0560059de84202361800238919080cc7380816d9f4202a68d0042a1e8008531a0004962c000892810040a4720044845403c372f2c2c27221a1816120c0800
                else
                  if Nat.ble 353 page then
                    0x1ba8b801350b184029f810048888600894998203706f040629600109c7d2008e801c0092bbb04055a64004fa6fa010c07144014d930202819900229ee40050c258008330700201024002f09080219c66c00abb0e804074b5100c15f61007a1a4040f34c0206e4a7100d72dc0087e0740405bf30400579d080cea3c0057c66c021ff8a0406acf3004c422e01131bb400a3ff188078b2d004dbe920056e484021b6ce00127484002e544e008ffa01001c0ff020233f10023cd0c00989908012943e8014803d0048b4122006e459000d675880018170203734322d2c2724201d1815110f0c070300
                  else
                    0x7edba004bbe828009ce74010ded320007b4d002e9156011c3c482031ec580145c6f00449a440047d85c020a1f68040d287100ac5a60053c8e80126b910084a47c00256b4e2007270000b79e3008572d5002a583e008b700c200cedd88011bfe080f3e48101de6600427ce600235f0e0022b64c0104a3e02035278004361591006a274004bb7e440172c88045718f002a842610137280080f136001159fc10017768201f1138012bb7b04055cc20089a152009c40b00231658004610141006d810009ad3cc04322e10045fee400888534010c2d68009257780223b070801283c00592df000824dd8405fa570045179200564cfc081186f0021ee5f0021bacc00808044023c0808026798c40043794005ae1b800a9c6e8017f3f6002aec940054c85040133e7040130610104d48403a342e29231f1b13110f0a070500
        else
          if Nat.ble 336 page then
            if Nat.ble 344 page then
              if Nat.ble 348 page then
                if Nat.ble 350 page then
                  if Nat.ble 351 page then
                    0x2e21080ec94e801a0d6001298b48803214a0208ec8a0091c1dc40369748406587501096a9a01090ba040330550014d8800808dfdc005caa48021216b8401a4cf0109d11a0084f9900085c42840797b1080d2cc40099cddc202bf85080378360802aaa220035424203c68b00262699080811ea101c65882033d5b8044cf0c0804efc61006b5e8010ad1a8801e1cb00413be601023b3c4022ed8002147d0100ed3921009e128020a99f02015017200cd27000921b1c01215ea80424052004f23be1019c6e8101e44500173fc0080e5bd81016c37c101f1e2a001b185002393834322e2b28251e1b1512100c080500
                  else
                    0x1b12d8009a88e0042729c008dab84041ac378010296aa007b8dd08098d3c2007c41000b767c08050e0d0046ef762012c680200de4208002221008ef56a101125644020e710401e378004e9cbe00595f7d001ee48040220bb00240cd8200790bc2000b640405701e080a58de004d065c013683e0016d03c0049bd2a00438e5820063780026d98a020ba828004b2da8010ea9e8401579204015942401e0e84040776b8046ce610089d42c200a1b59000bb598021f95d0042f2c292623201d1c15120f0d0706050100
                else
                  if Nat.ble 349 page then
                    0xa5ebe00531568401a84d8022ffaf0802d6b820017e48013598a0014f24a0045319a0107a07801339f2880626f7100bcef61012b644201acbb002353e6002fef78005fbd1c401718200117f191000f7682019c98001123ac0021ad1b08018e7a011765a800aaf1100249f3e0028568a200e087c0113ce78400d165004099601012f008402d153a000b109020096e00053ae1420227e782025d170024b360010710b4020a1ee8057e051002c33542012a50c2019b8e80219ca3004bd80a011461d8010b00200114a88002f3016005cd9b801359e600160ee00088f8e4100f3a84041ccc180231403020f2962201c68900235c1e0803147d00852286004452300206c6f88079f41010a3d6e10136a08203bd1c20071b8a002b0bda0047ffe8008b4c280101eb50024c4645423c37332b2a27211c1810090600
                  else
                    0xba12601083484010b13a8016ede8100c2b8c010d7c24008f5d6001747eb002d9ebe0113d4340135a3b8027b0df004e73aa400f4f040093dda8807c051020354b2020f4e38021a0cb8020408b400ce5380099afa80096ae088024b780044c8ce201840a400abb4480431d5a0402c8d82001442400bc9320803f8d3002c270e201817380092c3a8024f0f8010753480049a318403f6f20020804300207188801f85a000bccda804512cb0808b3ce40114be4009ef110802ff10010302d292625211f1c181712100d0a0a0700
              else
                if Nat.ble 346 page then
                  if Nat.ble 347 page then
                    0x3e3c781072a90080346fc1005c44c020144d8805d00b00451c52011cee282035e26004556792009e08a009182d4201d78580410f5d002c57be004b934801116b4040754dd080da2c800557888011dd35804382280020438e004d72e82005c8980278a3f004ec52c0819a7ec00a984b0024707b00278048004eed1408350b608046eb3004fd394011eeb14403ab3a8044fec60041ef9210182a442028d230044f5a9100104e4009b2af8402cafa880488c010080972008b66f8009b4d40013424d0020f50e011b0d68202401b840334d30043e6c610174c5420386d78013d3ff008574fc009cc168009405b804023ff0023e3937302d27251e1c17130e0b07060300
                  else
                    0xd101200553a79002a6fe8014733510066974008cd0f0013c6020023de7c1003d75a00408d20201872e8046bb6f0808314c0090625c0136e6a80464618004a3d52041d43900228cac8403d433100c0d00008e5708011a8578046d782002d195c10158148200c8328086e00a40096e240049b2f000912748401dfc800882356020d5850010e0530101aa73100d90ca10193a4c021b3d60103456c0083c4e60046d6f0010e02f8107bc24100d6018101f745800b5ced8805a7090089d72e004495f440117c80010d65b002342e2a292623201e1d1914100a09070200
                else
                  if Nat.ble 345 page then
                    0x7c0c9080929700090d140401b32e00220daf002f90fe0801e4cc0125b718014159e0025037e101a9edc202d9480011fa520801d99c041c1b4000a8cf8840462d3100692e8400425d840374940044eac7002264a60041493c4035fa48013de1500236164401fc71800be9e2a0070b54100b6a8c00542a98401dfb900131cd4100590cc200a81bc083ea0804062e214006dbec008c65480092fc508052a6c080c79a6040acb4c2008541001700df004aacd4008fbd90201b2a481005ad0080a85a600912044010a6738080497f00435302e2b2726221e1b1a120d0c09040300
                  else
                    0xd388c8024f7308008b9d008a8270004db44420142cd0011e6a21003a5b0100f2ca4801cb4c8021b6e5004c051a0056e494011d430801575b7002a07d80050349400be2388044bb160024d54010083a804002fbc00100eee004f7910041d658d00281b70014e72b002192f6009c5264011a2c00022f25310043628101d4b7c1021ee30012b63c400bcc220112f088402589380149f5d002668b2008bd09802041918026263e080376822014b24c20135868027916b002e5d9a1013ec64012b65e8043bc030103332302b2825221f1c1713100907050200
            else
              if Nat.ble 340 page then
                if Nat.ble 342 page then
                  if Nat.ble 343 page then
                    0x3d0ce8407134e008d1424005592202023b5d040430b600876c48010a32d400b7d92200665650046d97200411d6c400cbff0025f7600029231a0050e5b0401d50f040159da008a78ec0053076c4018b0100230bc6008264922011a57c0111fbc8401797c002268860043e334203d265801615b801081cd400883ae0400746f80109444020ca67a20146e70400a5f608074e82080e40760815936c20190b4080284490023051a009fc668022c00608033e150404663600881cbc4009938801798f20808ba1a004c5c3400951e9004372b9008641fa008832b400bea708026e0e30109348210024ae40402ffe802530c10807c7fc009f3ab42039e290204b7d41001d1681000306002385fb8016d1dc080d9264009a471000af992801339c50024a423e3d38332e28251f1915120d0b0600
                  else
                    0x76810008d2628010836500164597080317be0093b8c400b471108032f8e080efaec0095f6d4021b0a0a0032b77400265ce009c95d4203070e8013fd1c0045d1c4004b7fb0008d0cb040195b200428e9810142cd0010d86b8400f7280401710220008db420305fa8803ecab00271e32004e23a8011954282004ebd010c153420100f440119d63040273280808c960080f340c011caa78012afe000828b440042cd002032ae30047c2d9100afbf2081ed654005d1148041f038008c580401125fd84018b05801144d200434312f2e2c27231f1a14100a0907070400
                else
                  if Nat.ble 341 page then
                    0x962980051b0c4022119c808697ae00291da8009226e4022f6ca8023ef01004f9b6c005e0be8011d87b8401b49a004021a801003bd0023cd178046842b0809d5f6010e22f420180d180218d50100e7bd8004be0d440147010042533f002ccb10011825bc00a04c80041a1540043048e01032e4c00bf98e80166636004a223400911d444002e2308065a92002a1bb8005d636400b9f9180266807008080c400805904103c4a40013f2a10045897a005d4a54012b6f380131cca004ddfca0056ce04012b7e4a0030b481002e4742004f4380203f5100106f78004f3d58004ec1d08012df68025a5c0080a6ea0011260ec40128a580410dd4100947c000866514020987884007c1700244413e3c36302c26211f1a17140c090400
                  else
                    0xf07c40059b7f0202ea1a8012f4f60804d1980045ccec200558c8014c044100262e00040cc480100bf30106cc4d00484f00008b5ff42034f2f0011c75b0083422620026db0010401081002d84004e24062019af08401fbec8011d09e004d88d2200f5b948005eb108076a90008c311840167f882012e748011e8204008857c010e3970009c315080301e9080fd5e6011a922c401e4cc0014ef9900869bc800498ddc0083eb10407730c080c5b7c20168af8202b1ba8023bdcd0025381e005fbd28083d01b801768b40029e81e1012bf1c00919a281022f80080382d80083a818020448a08079145002cf0de0058b00c021b78f001357cd00240393935322c2825201c191514130f0500
              else
                if Nat.ble 338 page then
                  if Nat.ble 339 page then
                    0x2cee90024c93c0105113801269ea002307c4002bf7b200414764403f5190401ad9d008cc5ae0095fd502021f558043fe2c00423a26005d926440348f100451120004de844010b4591000ebe60080d199004d3432010d84a801115ff0040dd42001bfb382004a918023d6dd00175563020bca3200967628009a78380132ac3004f90dc009b9320013249f080116f4080da60c00913fb0201c2cb80229b1708052fc01005b9e804059ba8027e85b00463a46004923a8010ce8c10064589080ab4220053618c00a3a20880225de0801bbea0083421400849fd804008190023939363432302c2b2824201e18140d0900
                  else
                    0xb2c082034edf80452ffe004a3b9602094ce4010c1db0022576b1000ef42801dde84201aed584027abd004e68d2101965282021a978016d9d8100a386a10136dd02018f940402f63810047c8c00486a941008f520020d19a080c1518200a305801011210406d490008c58c400893d74203c6978017716d10054b52009b42b440319f50014460b00854b6a00977cf002287b60204792b100770ec100c4cf4008cdd488018a43008e9294009839d0200e3fd040077f3002b55d0100df268203f5b00046f3e7004add6a20123f7880077ba040754310023736312f2c2c29201d1a17130c08060100
                else
                  if Nat.ble 337 page then
                    0x29f3800428e3f0024ba12009cfd18042a51c04043d6a0807297e0083ee902036d688405970e2009d5560051ff4c0123d22001205dd1000ba080057b80800a924f04066a8f10096d3680115cd00119f9f0012d02e0047b14e0088f5dc02019520066f4c300286b12010b0ba42013c4c801607d91009c6c0100359d0402704d80433a42100656a2201f60f42034362804666ec080b2da08015559001254e20020bff7400ea7ea0118b918201702d01028f6500222c660103747c0829ce70014b9a10808b53c008663c8403369c800e6499002680aa0087a59401084078020af70080ba9c8200c043c400b54d00101355002794d6004e39ac2009e2600211825100423f3a33312e2c2925221f18120e080400
                  else
                    0x3ba9888012f720208d9f4004291d4403f5b90027379f080bd3360052906c021b2e40801eaaf004ef040011cb0080124f960014975400448f6e005e37b040392a700155ee30047f4022000fbd800b52e38044bbec00278834004b6434200ee0d840566e340081b6000870df800bdd7c040702f300824caa0090be78009f7d90022b36c00209e42101d299c403ea6782047f95004850ea200f3bc8403f55408078cda100d51922019a9900220a5f8083e067002131dc0040762c043976f801583710402ef1e008a00044008ead80453a1b0043634322c27221d1a191713120e06030100
          else
            if Nat.ble 328 page then
              if Nat.ble 332 page then
                if Nat.ble 334 page then
                  if Nat.ble 335 page then
                    0xb73e80054a6684004dd301005d2f020c952a009033f4009f26c0402f5371004f266011b1404020e41880410cfa08003cb0009f5c7c0122120a002e06510059a1e0089f544020b1e80807d8020029f51020130a7c0083f038800c6d5400fc8b010184640802ea2388059e321008616e0090bf1c011e57c80426c29002419ca010292fc022c27e080478de100e614c02112b0801213570022ecb900824b12009bdf1c042eb080402d1bb0044ae1a010754380139be7802290690803f12e005cb35c00b7f20802311df10054450101dbd400235c8908045ae3080774e4009380bc201892e8022ac674003c38332f2e2925241a18130f0e0b070300
                  else
                    0x6ee951009f66a10130ac4203f40f0016c9fb0049e7f0100fda744017e388011d15b0022e454100368b002031df80201a2f08047648201df19400b2188001623f3080be7fc80126e8c200e40b8011728c008bfaf80094577c0095bd100129f3540030e1600849990013aa4aa00725a4100dd07c009a2174202c9c1880109bb1001966400989f50009354484020ffd00223a6400927eac0122859002338d7002066f0201ecb54013566a80464252004c7e8820035b6400bbcd50045e222008a3b9e080143c00826df7004211a10022b2f2005ceb1c009c42700416ca9008e6d880099e96800a26cf80125fe82003d3a31302f2d28221b1b17130e0a070400
                else
                  if Nat.ble 333 page then
                    0x1aad94012d9a2004347bb0085a54e100abce0403bae9880370d5008295740801ebf40823732800c66f800459a2e801bb740009320d001767e6002854a2100732a0400bec3802358ed040633d4009fdfd001115ed0407fe5a0026b5e8009a282800bae7100244a900806d5d22017e7a040279dd08047df300471130100da16c00b7af7040266c1002491861006ed78400ad160027d8c5002d961400558e1800a0d018102f9520807c046800e29fc20347ca80156996080a733c20016cc8013fbe300475ae7100b8c864011d3f0009de71804333a810037322e2b292523211f1e1b16110c0a0600
                  else
                    0x732e700221afc201e8ab000aa6a780127bbd0021a2ca005bbaac40316fb04042475008e844a2016ffd820287c5001127b900821f72004084fc401ff3d08023ff3002f995c005d6d4c20399c904069990080fd9980054cdb8008f3862001e23e0041e21c008b13380089a378406737a002f8e30201bf1000426ad50012d479080066f2200b7b2c0129d1100149243080504f402082db4400bd9c801085de004a99080091fc340117c330012f5291002d2b27241e1c18131111100b0a04040200
              else
                if Nat.ble 330 page then
                  if Nat.ble 331 page then
                    0x9098a0043ba1800b26630022b37100230a34005c14a000b089f8015d84740097116100cd9dc40177d50406d45f100d9ea81019a9b400b00cf0027a1060022b242101c9ba0013414904056a00002926100109de88008f7460800ac89100de312201108180098a9c8402c9ba002568a8040167d000beadc80176a07080daf4c008e596000915c8004757c01008cf7002095bac040f5d70045e0c00044b8b20044c41c022296b0041d5810042509820013a2c00ae2f38407cf4d004b879a0101fd44803c97e04077a6a002eb108200ed5b420117d88406a116002d09ea100f5300020860b8800ded80043c3a37312d2b24221e1915120e0d0a0500
                  else
                    0x6691400294fa8100e44a040183d28402000c0042d6980040a55c2024aa1002423b5010d75de041a827c00af7f804045bce0045a902101a035c402cfaa04042d67002800f800478ffc083975508070d83004c466c00458a3c200d6a88020d981008be6ee20092ae8200441880106dfc4000acc6101d01dc00a79028013354b002037e4101c824000b621d880515100808e8a2201d6cb4402e9980043620b080647ae010a256800bd2db880793fa1006f586009925c400b1d0780259ecd0048c85e00395c2800aff7d8403e1c1002694540044810040002fa0046fcba0029d2380089c5e00239b758806dcb9004a531e0114671002153fb8801ffd7004413a38332e2a28231f1f1b16130f090600
                else
                  if Nat.ble 329 page then
                    0x126c2420003b08016a96c008524240107c75040084aa0016f555200c53560053ec2410209918202f0520802c242801ab890201bd8900423614040323f00045eef02023fc08024338a00476d2a0108a2844031f4c80871e180209e27e00431ed42004cb40805d7ea080b94f20412c4544018b3d00263d6a0807c084010f75542017b6d80225560080dc2fa040b858d0007041802608f8080b4a7c2017e42c2006ba98040706a004e1c80101c2eb0023725e802379df0026c258010732a000b627000225b600801f930021c49b04010ad804010bf20083735312b262221201d1914110f0c060300
                  else
                    0xc56800088b508008396320000137080a0496200dd24c200e64b001744e8002740b600555070202a60f00123feb00444c941007a36c008d8848800fb7e0020959a20004e68403720d0085adc8004258e6005e1f88203bed20806c085002b33ec2014b964012333600425ee800434544101c87ac20325a3840526f60106832a201f718d0028e5788021485002308c800869b14020bdd9840216850041d804101682700087674804500860807b5248004862401368f30104f7510029297600918dbc20017688047f661080f6d0c01171c1c00bf64d0047834c100e91f2011beba420092fb8020b4f40803c3835332a271f1b17171513110e090600
            else
              if Nat.ble 324 page then
                if Nat.ble 326 page then
                  if Nat.ble 327 page then
                    0x39435002474040040f966011db26400a136c8405ea1f00889bb8020f1fb8010d7178010ddd5004e08c8010e3024200ddb60021b52e00224d4020184380402c32280152fef0806ff08080c0fa4008b9fd80157223004a8bde0114626c08109e18801f5ce02039bd40045d07c00a87f58800a7f80020bafa201b325c04138268020da34080f9340201be444400801e020701b1008262b410033f900102c4780176cfc080823b6100875e80113a54804444d600471a8c002d9fd00096dec0040c7d6002322f2d28231d1613100f0d0d0d09060500
                  else
                    0xa68cc1008f3d801280510083a79c1004c34e0108793c403c9518402c8f90802e070101b02b82034cdd0024c36500877486100a7a11000e48d040748281005e386100154640831342002685c9002976b20092e5a0021ea080803a961002fb632009cf85c022b2190014093f1006dc162008ebb0202d9640104d7870048e4c8010e95dc022cff4880182631001cb6820031170403401008063f9b004bb3140115fa380222c948803b9f4002ec200004c74e44008b170010ce03002c7d1a200f71b8403434900450c100805613e10062e70010b6bf840087ae0023836322f29262524201a1a16120c080600
                else
                  if Nat.ble 325 page then
                    0x1e08ec023bab28025c5c610021fa80051153080214f90403b7ef0044f7a2010679c4008ca160046ee200045c0a8008913641010dee0806593f400a2c0e0053f8802018b780047e40a004f87e4009b96e80132c970015d117010946da009e97dc0130fd00045cb8300402a7e101e5648013b25b040299b000874a70008785a4200b159840049e4004027900206ca20008c5de00477579008aa25a101098f4401eeaf802263a10082b108201f457c0132574001484da00280644100ce2bc0114cc704014de80041644a021fc07c00a690a04045f9b0027a53010046fe4203b5990026fe51004caf380058e1f80419cf68020babb0203f3b35312e2d272723201d1b19130b0600
                  else
                    0x6ee211000e5f010167638010e31800208c2e002d175e201800a44028c2702042dd90107fbd61001499800957dd8011ad1208022f0c2013cc4401246e380129e4c00224df2101eed7c201f0720027ebec0046a1b2011ca6680131d8480138ad208033ebe005f461800ab41a8012e24e0801dc1800427ff040398078046c555008c3dba008528b8203db9b8020935b0024b50e00478e24040d079a004a96800894d54002ab61401320860405ac610804ddc20081cc8000b701d880673a4002ccf82004f33b8041d0e380810df50083533302a2723211f1b1612100d0a090600
              else
                if Nat.ble 322 page then
                  if Nat.ble 323 page then
                    0x194080401ca180047b4360087e5b8200ea4f0023aac88025ed1410093f461004cb700089836004519110046ccb28018a590401d28284010fa9002d481e0098d50401313540015307100485994011db9d02014ce58017ed8d002f8160021c549800b12b50802a4f11002d2f800907a4840193d4804221a7004502162008c4a8020d8b5002198c8004e3ae80055880c0226dd400103298100f6130011e2b38012b3db0801a69a080231ea100351040124c5308035bbe0082f2d2b2a2523201b1913100c0a08080200
                  else
                    0x2b5dc080962d01012a30c2016b340400d0220020f87e005a2a28011e9ad00220f9a00216dc008150e200213a98004251570800c736011b3518012a0e40047d13f002d8cfa00569738202b9db80145917080618d6004c0208023ce56001550db040c5536008c0ea40236fd680266e5c004c160c004ce800008349a801040a5002a2e701006912c01248d40407f4680809fb9e2010d650009e8fd0008d410080f0748201a52480825c7e8083d7a70047390a200bc3902004db9004225d8080296901009ce6c013bfac80851f420028961c800faf000090d2b04015cec0023938332f2b2922201e1816151009070600
                else
                  if Nat.ble 321 page then
                    0x50bc804035de400b5fb20403b80c004e44d00095eb0000abaa184046aca00273d4c010a36ec4039963001707cc008c0c1c10144640401f7870017e20e002a17b001091f7020121c58805d5cf00449ea2005e80c800b7e6e00431aaf10015d482001bc40403cc240203e38408000d9a011f92dc00b556500465c9000241400009ad40800b55b4040670af002898860049beb801322a5802195400802043c101f5178012d04682054a030027560c1003c5184005c9c08029801002302e2c2624211d1b1b1b16130f0a070100
                  else
                    0x13b048401e3a3002320c4008a25fe010d15340089e0b88004d6e080f99de004f0fd0203f4b80017362800488fe2101254d80097ade04079bf4004edca40111761401113428801cc82002366ee1003e20801062030010177b002ee21a009d337820148058805c97a0808223402023ab820007f50806275508032e0a4016332c01293f08404d4b40207e58e04023d80013bb2f8011169308000e9880140af0200829d8080dc9900213708009f3ecc20373648406c7430026c56e2000cc48022c48480150db90024ed4c005241e0009682b8011caa61003734302e2b29201d191712100f0b060300
      else
        if Nat.ble 288 page then
          if Nat.ble 304 page then
            if Nat.ble 312 page then
              if Nat.ble 316 page then
                if Nat.ble 318 page then
                  if Nat.ble 319 page then
                    0xa8c240042310000ae27380110e62008e1896201b41a802180938402cd21080357142002b818203baa70406a1d30029cb8e004c9fb0020f726840063c0080cb6cc0097c7d4402d23b0013cc750805cb4c08156dd401253c80046f34b08097402005296ac0101c4508023b7e004b79ae00871684023c76184078e71100c416401129c34802391d80128576100ded5a00524e5c00938bb804054ac00207d120419d82d001a4c90402f52f0084835e101cc6e840212900013ff3e008f9dda101e12cc00b581c8804b54c00249d3a009eb14800a11b0840361ea0044e46a0100e99c00ab027900509130023c3a38322c272521201e18130f0c070200
                  else
                    0x7b9c1002f3eb8009c5bf42038353800e0493002b6ae6004f9948011c5330800d419100f9b0a201585f8008b33108007e5f002f0618201c7ddc00ae3b20402d609400344a80095f438010acfe880090c90048c9a0004b0134401c7de8406794c0808275c400081ac00a275a9003e9060084b0a810016a58023af4184061427080a93dc00541854402804e8800d23d08016496201eb53c00ae9db88037dcf0046c9c62012863000965840012893d00242bc50003023020003272007f576008b2938100a1a00009264788020f700043f29c009bc29c00b3559001578790087aa8e010871e800be2ac020668be4003d128010547e40108f4b80103950008414138342f2c2a2926221b17110d0b0600
                else
                  if Nat.ble 317 page then
                    0xe2008005a2d90401c8d08040d12a00207938201de14002200808201cf2c1001bb3e10170f40202a2d40010e229004920a2004c99b801164c40010f1610086c91c100c14b8100bb1f880647b30047a07c011dc77c4027d318044a86e0044335400883b04040b7d6810531f81007a0c4020e20f420135530401df950041be7601184bc0010442601047cb010056c84009cf51c10246a98023605e040419460086d9dc0095277080079780800bfe4101a2c880825b0f8404ae6b4004c0d8004fbd04401c601040367fa0048dc28010257fc00814e700101b2308038332f2c2825231d1a1715130e0b070400
                  else
                    0x7da8e002e5682801ba7c88016b13001204fe002d487c01197c14401ecad0043d2aa4006cd180047aef00088b7d2007c98a0027eb0e100a71fc0109de200469093100731b2010a2468009401e04004850002b13c8008a1798203d956801361661003ded020073af4013998008042cc500279aca00866c9800883638020a5d20800f49c0418d37c0130623004599850029f716100e7dc0201466001025634002f758a101ec5790034feb8025aaba0804365e1007338c403e4470104c55b1007ca481008f21c010b2a88807b0f0004f1526005dc770013998c0020307400839342d2a29292724221e171610100a0500
              else
                if Nat.ble 314 page then
                  if Nat.ble 315 page then
                    0x4facc0043a56210049a6000bbbf180466f22002cbfc20113529c009ffe804052ad50026637a00877ad000b539f0806339c00248d840085df9c400a4e18400758c008ddbd61010fb08021a44c00404d9d004ccf82100f3e900219b2c20048259004805ea0046e71400a0740080228d80022caf010055b2440198460020ae84002ef7640049aff00135b48001272270083b51c201ef1bc00bde278804def6008944362011e4f8401f03a08039b530104bd5610066ab0012b26984034eca100312e2926201c1c191612100e0d0b050200
                  else
                    0x24ba9001026d1008f9926009b861c0136c068044bc5e00271f1c010c9004008d1d0802105df004e85260215f934200ed0a8400598e01008e3a0410da34041c32d80131f6108030df00085c694200b2f60010d20f0800643e100038e4012a9f70804a249002736a4100cb8e410093290807f35b0088be6c004e6368023ec538025da60100b1daa1015eac0400f9fe080733f0100daabe00552400401d8b0001364370026c7b004043671003dd41900730b7100dc1fe0059b024402429a0802f541080c584604179b8840288348011667b100d7e360419a3c8202ca470402fef2002544c210194780012d30c002368620082922200913428009d0e2004179b5004f31e80055aa40021e61d8013b452004710f2009bb1ad003bc210045536a0044a48403b322d2a251e18140f0b08030200
                else
                  if Nat.ble 313 page then
                    0xf55760055b0e80095d9600472af2008c85902013aed80225d3f001439f200480de0100666402036e7e0802da9c0023922800425f94402dc6b8404c9cb0027faa400862e644036cc4010407ff0023646e0044739800bfd5d04057899080909d2008e32f40094b41804782a3004ed97a004d50a0203bca88016e0e1100432d20104629c40041a3840011b1002781da004aaaac010aa808027a1c2008b764e004961040209a89880005e9080b06ae10101eec0816cb00407577800899e300104f8e8200297c80102cc3004e942c020fd7782015927002276570803d7ac201d6e6c4038eeb00268492080532242007b09c200729e040016a4002d51260059b12c203152600152c0604044413e3a36322e2926201d1815100b0400
                  else
                    0x4f38e2004cb1802368970405ef08002768a2100d4ba0100f34500466d1f080a70420054dd30008f6b3004128961002977010009aa0009215a080218f9002fd60e101bbf0c201fbb080137cbe0803ee70005b918c012df8c004573dc0028e81e010d636c4015c2908021e0610003a320053826000923390024b7000807c378004a8888400826ba0043f9e04085de4200a76ec02044b38407100a00266b1400838114010bfa80805f9c3010b961c00941d9400a155a00433abc010e9b80200da51c011a8220040df7a0203433322d282624241f1715110d0a090400
            else
              if Nat.ble 308 page then
                if Nat.ble 310 page then
                  if Nat.ble 311 page then
                    0x28b8e8400f18a002bbebc0054ac780127c5d88042d5b00207e82101f6c58011c62e0800fa87100f31640417040800a2ef8002340da0020a4a0201d852c011354c0020aaf50086eb66004d2fa4009875680203639080fbcf40092abf40222cd884042d5c1006e57e010db7d0010e2b1002615790049e74a00910ae400989a92000671e008f2e22101b90a004330628025fd6f00435dd0009cce5400b66b4002437b40085d16800876b6401377190017ac6600853b300053e3b8201b96b8013381804045496081ed12000ae8ae8800a1df08036342f2c292727242019140f0a09070300
                  else
                    0x268190022ce15080eb256005c72a000a99d00024d77f0083db3810046cec020661f840788c8002d3f6601165a98201ffdf90068fd1002ac0d20116f008022a33a84051602002fb1b8100ff0b4011ac7508073311100b62f0004c99e8201d86b80206363100ddd4601114f540115a85880132dd1001855c1012b7c84020bcc880407e71006e6e2010be75420003cb8044c24200244871001c60a401386af88006a84004cc10210056794010583e00201451002e77b4101c38e0021b07b0040d8d80023230292523201e1d1a18130d0b08040400
                else
                  if Nat.ble 309 page then
                    0x3609608051e3808088970008e7e1c009141608002e3e080eac6400565c0c201ffd58403d17a0809ccf2008f5c44009c7df00408cd80048eb38010652700084d4f0027f81f008d436c010c724c40087f0040101ee004da716100577c0013652684058363200098d4005fa488403598b00166466100a2f28010b99980096a0e00124b75010c8ae0200fc1e4009b2aa8800908c002d715601190c10011b7ba88018bc2400822e6008e68b400875b204008ab0002038d2201ff25c023649980269d68080b442a0093da1400b86f80044cdbc0049408e008423c800882cd040001230023a373534302c2924221f1814100b060500
                  else
                    0x7173b0087d96c200b128900023d588068cdb00246d1000444c604033f5b00137cc40026b6f000865bd804230bc8023fe7a08022d6c101d372c023589f8044a7a4002854981006c61c1008f4500160ad7080b44c000880f58008bb11820580bf004a652a00900f480111a080401f84802036e8c009da64c00b83be84053a55400516a6201b76884026fbf88040c9000275ff61015035c0124acf0803aff70023962a009d5b1c00b7e42802343930804dc8001033d7c00b96828046e9d8100bb7dc0097576c0424adf80233b63008d2a66201d738401324aa0045df36008e07f802125749000ce81804119740023d3936322f2925241f1b17130e08070400
              else
                if Nat.ble 306 page then
                  if Nat.ble 307 page then
                    0x7e390200f42d40096f9f80124c8a0400981b0080d5720081455000a898b0803b280020585c810129550200fb768015e542004a8a98040c8f284028a5b8043c8fc0402acd2008314b42031f610024dc360804aa4c0102075801116080806b2220019425e0086efb4202dac60406514f0088473a101d7f58012e97c8044dbfb00472d8c20075b81000c23a0401a799002d6e96011260f04023daf080123f0004152ac0038cddc202135680207f32004f2a6a011e0f70020932608005e1b080dfd0e0098c4c0012a37e8043602102054db680055a58400660b00100c4a10039322f2d2a2622211e1d1b15140f0c0800
                  else
                    0xd9ffe80143d0402236c9002351fa100a6bd4004e1c28201c3460802c9530040ecf2201b57cc01154f3a0056dfe10092b7a1006a74c008c35a0046a93f004e2da00083323400b03ec800c814a0025b456101f5a2801358038043417f0084423c004bdfbc008fee98407bed5004badf2100958e40103a2f00238f34004d0acc020c1e5820119a9880114c4008ec1000115a6100423ad90403bacf00243a3e0042245440396a5880299e01000c772011eb544009b7b78012f493100f6468021607602002ff00400563500234302b292524221f1b191514100a070400
                else
                  if Nat.ble 305 page then
                    0xee2e400576f50102acc80804b85e1007ed4e0089cb14013e00b80179b31040bc5e4200cfb71000bc1f2000c11c0800f6240101dfb8203801d004585f0100243e20042438002270eb0802889b002360e0200584d8080075e8106f4e4080bc2280093bf9c00bee0d8406c31a008d78f0004458080086a42810693be008d1d0c0115ed88402a0c08024449a004d36f02010bf48008b03480179ab7100e9b00201bb994008189c801533390028f3480051096840169cd0012dc020025198410082fbc04376978025197e08087d200090ccc4201b4cb80226cb802011458005ed0fc013714a8016624c020b2c3a00913ff420273460043f3ce00265e68200b69cc400871000407057080e16e82019593408221f28400965a00248423a36312e2924211d1916140f0a0400
                  else
                    0xacaee00525428021a9628021105c002bffee0056fc7400accc70043529a0804e21c200670400233cdd0013f00e0029e7fa01133d9c401fcf9880249d008010e8c0094ca1c0127ba9801490250045acce0043fb7000834c000133bef10021b0e2014f478020e10c80213c23004e4fac040dd874201988c00427d36100f2ef400559ed8011704c0047e222080d9648101a75ec022c2d980212fed0803991e10186944401b7b80010dd0b008c1ffe00962a20201e02c80208860004302c2a26241f1e191714100e0d08070400
          else
            if Nat.ble 296 page then
              if Nat.ble 300 page then
                if Nat.ble 302 page then
                  if Nat.ble 303 page then
                    0x188d84022c8528023aef5002734c8010bd624020fe368010a727002f63b00047846c40228e00402b8e90045541400989aa40125eec080470f00408a8020024cd910007b2880273936200094de0055c4280137081840644890202a40c1000b0c4403b5e10016fbf7002bea060054d70c401ffaa80233a4e004089b22014256c4018cdb8010dbb0002764d6100abfec01318d00404e6a008019370101f0824022e9d70015a22d002a1f6e0052c708009e2d3008286d60084bf9e0200c83402318980403bc4300801878201b255000994e08022dd3e010f279c005d1438202d4960025092c04084982008ed138401c754810200560023f3836332d2b2a26201f1c1a170e0b0800
                  else
                    0xaf7f00084ab980464e4020059c54011ee2ac2030bad00423ca1001f90fc005f02740137fd4880551ee1009784c004393b400b6ee88024e9131009c7620050f034011a5d10045bf03008b7540021873a04009ff200410792002eef6e020524d8010907d00166aff020bff10005695d0201cf088042f8780083bc3e101f81f0022ce6280822994008442864000ca24403fe13801756b1002e82c804182d18202fcb884057e75002226bc009afe940827b3208038a2300248b560085aaec4039008002360730040f13e020dee30200b7fc08015e22002373533302a252322201d17120b06040300
                else
                  if Nat.ble 301 page then
                    0x989bc4012469801115d308000aab0025788420048e40203af6c00172ba000254338100c0c50403a8f8040747bd008873940098584c0130a03a003ea8808075c44010e7d180083635002724a90028ee98005f3d7c80354858024bbaa10057f2e0085ed4400a8f6080248c891004c82a2000a798022e488880390a7002077de101fc1d04026469802338d50023a3c010062e2c01060998027200e0044b92a0044945400a315980235b540802c282623221f1917120e0b0b0805020100
                  else
                    0x473f4003a2b684019af4840147e1080f28ea009247a400a08fd0012f5aa0085b0fc004a6af0200186c080700fe002c19c20111ea3000861ea000b1fe5002c0d6a0057088c01257290012cc8f0801efa6800332dc0401a0e00151e2c0084b184201a678c00a6c8680140c3b0801d9ea2002b9a402048a98015508d004982f0005079780093d55080766ef0029b74c10021ea00201945080676a40027f0b2100e688820272258084a045080afd1a1013765c201579c88008f99002d4d7e0119cbcc00a05580081b5ef0803433302925241d1b15110f0d0a08080400
              else
                if Nat.ble 298 page then
                  if Nat.ble 299 page then
                    0xd72bc00911a98400f27b080181f4009d75880091acd0800e2ac00842dfa00479d1c020ca0680469d0c0046d62c0084e338010747984077dac002d388a200e3894011c3fa040482d00047d73010002cc42030a63080511bb0046945c005e76c000ad1108042bcf110074a9e100422ec010605280205826008b849a00515d24201fe830042043600235cd20080c1d8007fbf4004280f10044283600423184083ca7b84075383080f597a011b69cc00aeeb2802166390022f2b2b2825211d1a171514100a0a060400
                  else
                    0x3dc4700165e42008a66ae1011b65800bbc7b002215da10053762010d4cf001070db0026b73908090e2a004b9414011711e80174ce6004bcab6010efb58023d3c80027a102002e15a00095c4500098a010807777d00272888004e377c100cee4002166ed100e7568101474c002237160805f389004a0f8800509dac01203ef00135915008e12f2005ba7e8023066c004515c70808466e1003bb54020a23b00274d05100aba120055139401213820047f365002d10ba1019257008319fa8404898d008058c20098b77c8030cac8025a00b1009217a200fba980091ee380110aba0043a363433312d2a2725201d1812110d0700
                else
                  if Nat.ble 297 page then
                    0xc2cb21017d46c00a79af0104520c0201874c009543d420155dd0407480e100cf8500218dd040124c5c80215a0f002e4500201b898400a6e85804170af0082b4861002af9804391828027e144080ecb8c401d17d801336288404b1110807d3ca008ed235000d5778200c57900862662800ba2842008b9d8406d08d008c2e4e011e4a3800bad3c880666ee080b8c5410146a0000aa7c9001346090021c676004691ac012d47a8404107b0046289a0108ccb4400607e0107934300287e9e02046f24400836680428bbb080342f2e2d282221181513130e0b0a050100
                  else
                    0x1cd16400b62d1040649d5200971940092a4c0009f64c80424a80080fc8be0056f5d42008d76808682d010047a3c00886344400288c080727ee008e28fe009a99dc012bf9b84057d6c008a2cba10120b742001e3f8406472e00276120009c8774201d0248402fba30025a17820086ec420078e60020b1b2100f0ad2011861a8010243b8027bbd8002462ae2000295840258e8010495c3080f50f20090ed18009cc390102fee61000cabc00574e44011e5738012cce700126a2c1000f1e800bfaa104065e62002bd8710012a56002110760800ffcb1008dbc0201a38e0011d6af0802398e080ee99c005a520401342488022d4a91003f3835312a2927201d1a18130e08070400
            else
              if Nat.ble 292 page then
                if Nat.ble 294 page then
                  if Nat.ble 295 page then
                    0x72918008aeac00045f5a0043ebc3840373d9010df0be10151bb8020fb668100931b0080b866008c6770080b39900805be1002fddee101b65ec0227fbe00113dc0100c0150004f4a74020d476801186f9002c021c2013b43c013dfb180813689400f334610175f244022b44801707ae080d142a0098a784021a0811007a2b3004c0bfe20167c1c00a2460001394ec08043002009d405c02353d9900482c5002569b60109d710401285208021398004fd22a0811e960021a7ca90034b9200231312e2c272424201c1a1815110d0b0400
                  else
                    0x1160f8023d3ec02078ed9100cac740218c5e4012ff5a8013eaeb0046654201037ba44001e5a804738a4020cdd2a008f3dd8011a0791003055d00833a620042e448043fb2900240b501000fd2c00589bd00416f4780222dee0081daa02001eebc02038608026debc001b329c008a9f84400499e04076a16004cfa261018da1900272070803ee6a08007c26005f2b1420354b98404f134002707d8010cf70000916398040dfe0002e0cd020123f3400b9c3e80102bf0008e8208002617b80125bd90043ff770013872e00419b20081d2ab8021021200437362e2d26231d1d1b19130c0a08060200
                else
                  if Nat.ble 293 page then
                    0xea3c0005a1b34012ae6b0042e317200e853e0117ff38022e0a70404383100262fb2101c4fc8012abfd82023db400240a30005eb0782027fa7802376bc00868c54008c3cf00095f088020019f080d56ac00989f08009732c04029563020456b20047c0a801251aa0012b39d0045655a008577a820308b800221b0d00824a60004d37a40207b16840430dd01083f74004e4e74401a0820800210a002e1496801a280c011183480146d6d0024663e2003210840035910017ffef004f53aa00929f1c0115d7180275da9008ad518004c35a80089557001470fa0023e44a100042a8202584080440cce0025c7fe1007f1bc020dc9108003318008403c37332c26221f1d181514110d090600
                  else
                    0x301028014ac760024f3a000493d3c020f1168047a0c9080b780c0050fd0c011a1f80010cac800200306011b2cd8202bdd58014a34b0805852c004389fc0428446801445db400466d4401fd450010fdf38047c34e080f7ea8008105d4013a8f8080521a510038d6000420dbc2001c080027c727002d68ee0097baa0012dc4d00274f04001c203810167fa84026b2988042e7a100458da100203d020010c180872eb30043d106201a1c88012550f804033ae080f68d82010cdc80104455880602e50088eee0004e192c20061200022b1ba10036312b2b2623211e19150d0b0805030100
              else
                if Nat.ble 290 page then
                  if Nat.ble 291 page then
                    0x7c47c200f6d0e201b7ff400a43190011eaf2008a7a240813c1f8021236c0022406f1003be6e0805b088201a7de8102ea590022bdea0043634c01214db82004c7e08076fe01004f22c2029cfc8047a683004c6a02101864b000a0b66802168ac080bab4e008c3b2001094e30020e6e6004f428a0098fb6c102ac3d801215e7008cd3c00036e87c0099dfe8022934b080412cc00848f18083522a00465fa8008b600c01048b0000810ff80177244004cd53e0098f5fc01287628013d4c2080f306a0057fbe000a4f07080462d0008854061005559002287fda003ec530087a5b2020ee0b002042b88406dbd3100cf6322016763c0126f70080244c6100413c3632302e2d2824201d1a15100a0500
                  else
                    0x3ee7180141a0b0405c82c100addf8402d42d00129d0b100f0b801019f4cc201b0010407ff57100fbbf4201af32420307798803f82b0086c3664006dd9001050f508029e1c00203d66041dd13000b9c9e8026fa5e100e0d768002b7a4012130a0103b7dc0804947a0208d4a40111807000e588a004a4020400e60e8201218301078f85002dd28a021639a001296f38402fbfa10036dae00465b30403a5d40014759c080d4d08009462940099aaf0801a1b7002f83a6009a4a54102dc760402a15a004400640082e0104027a3f004392f4002614ee101a9738021d82a810195310023a39363431292724221d1912100c060300
                else
                  if Nat.ble 289 page then
                    0x3fc880016ebc2080807a600900b38400b04d8023ad3b0204659a00830978403a01f80114be7080cf5462019ddb004209d80025e7a8004b7ad401090c4001048270025b5ef002aa68c20131918011880e80401834080e94c4101253ec0087d75802507340808172a004d13800117a5d040782a420079c68010f05bc40166b4804469d0002768de100b8d580215cea00223cf5002d6d8e2017b808201efd788024fe9200e5f7e005662c00084d7a002787970022e29282624211d1d1815110d0804040100
                  else
                    0xe4fbc0112651c011b2dd8807a82600461bd8008bd59420137f702056cf1002454ae009e267c042441d00147c5500273c9a200948c000b35b588061f53080b6376101e58d4202c94d840330650013d3c21000552800ba6940086d64b002c9084005fc1bc023470e804604010409b4d40052102c00a34bb8043be8540048fd60804ebe400837b18010179d040eb1f0005890f0009fa47001068ad0807ccc2008da814010c119200588f210011ca801052af8012d9dc100528090048fc16801c3f6c023409004061277080585161007cd440088ad80800257b004383531302f2a27221f14100d0b0a080700
        else
          if Nat.ble 272 page then
            if Nat.ble 280 page then
              if Nat.ble 284 page then
                if Nat.ble 286 page then
                  if Nat.ble 287 page then
                    0x3c4e5802454220045cca6100507990028767801452d2100e860e101a9bb420279cd90018027100e0b0a010a5bec0111a0904016805080f8a68041b6cf4021a8fb0401991800815dc8200112a401346f9040414540026e7a0004b71400094ef60010e3fd004ed3b6101d105d00222e30044cce0080724140108f580203328180250dda40094f08008d40f8020210b0025bfb9008a24ba01015910403f47c82075d4c02059c1a0046a4280828a8500247e230808d2e42002b46c20019ba0047e54a100f4e6a009bc1b8042ebe100443d520025a6080087c0c400bfdc9040561620029b344100e098820191de8011a99d0043017c005a9848012d66b00441c2d00264416100a3204010f19b804024e70104642403c38322c292623211e1a150e0700
                  else
                    0xfc2ca005ca41400b026b8801b8da008267720083092c203ab2580259729008689b408058e1c020fe8b004691022009ddac2012ceac0122b4d8404285e0046cbe8200932644030bb38014b6dd008b6e348016ab4008246868022fc2908045c8e20087d58403be06008700e800423544005ae51c402c13404000a0800257bd2008a3f88400db4b004012c300898062100eb2fc011b9aaa002de48080576fa1009eee402130690010eb0b002175dc009e4610023364e0015e998002a6ec2010e64c8021b8628013400901052dde008101c8201c58e004307eb0804c6bc00511a70401ed7d040268e6100a3a2420124634013e4c800277193008af1ae100eeccc200d11a080168f0002443e3a3932302a272420170e0b08070600
                else
                  if Nat.ble 285 page then
                    0xbcee21005eb30400247d80203ce6100a14a4200916e0008ddcf90004112080db6980119d4742010ded8021eb6d002b2eee008fff981006919040735310028cd04100d6f68202f845880533e1002965201007837800adc3c840537e7010a31840050c448402c523004527d40088a23800476908008ec2e0011a9220022df4a005c23bc021135c8801a9a60022b2e80083a51c402e4140023b19e0083f9100403918440054b70206bf380028daac08033060010647a8404670d080629a0008bf9bc040ac8f010072bc1000b80a004009f8200a14208008977004e46a4400da23801199a1801125371003c3834302d2c2a26221b16110f0d060400
                  else
                    0x199b80016953f008b929020150964080c4b90200d74e100e028404140a4c401f5338023604300467f50100127c4083b30204053b780045555e0046724c00be2ab802621c2002ef5fe010c640420235a101031528080c7bca009216884012ffc88078b9f100c181a008937d40106f5080877cfc1009eb74009283240116d6380217a73020b22dc010dba15001836c002312520804cc64004316380130a6c0043c396020585bc20073cb440016f308000e6a0042e2d28221e1c1a1815110e0c0906050500
              else
                if Nat.ble 282 page then
                  if Nat.ble 283 page then
                    0x1e86782026a9200279e47002ee79a0054b9300128f720024dcba00422936005283500214a398011ef1c00496ada101f5154013954e8016ef9b0026f09a10023ba4083893c804552260047e1d80049654c0205477000cdb860088ffe60110ee08011fc86880290e910018ba40080f858203912a8806b9f20088668a011c8e5800aeab88013984308068bfe2004222801321d70403ad5e1003a5a8101aba504014b2b002639f800494e8a0110afd4400044f002461ff0024b32200408108401eb9681038e7f0088bf780090b5cc021066a0401cb8d00804fa0011a0e0c012e43b001347c00043b3933302f2a251e1b1613110d0a080300
                  else
                    0x3204680260a090802919c0204908840076f60400149f100c3b54200c3d9020301bc8401b2bd1001ed4a1016b17c0213fdb0010a0f600203c900819705c401bbb082010f1d008c56741013d49c00a77ee04032a520025fcee10081f4800bd16100241a8f00849502040487b0403e39284073301100b0f4a00541cd02017c2200265a060406024a0105edbc020a77b002724e80408940a010731d0008d3c100455bfa002f74fc041d3cac203a00800264cd704088cce200e6108200d11a08062584004bfe4c0054cd3400a54830801a2261009c998002b4018010c46b88071f5f080a5336200b56980094fbd880062500203e3836332f2c26221d1915140d0b080500
                else
                  if Nat.ble 281 page then
                    0x3555c80256a6b1006f0f4008705d0200b88b00403ba0100d6d8a400fd5d0021f7e10100ef4d400f179a01192970082cec080452a9e0207df7a200c5464401323b0403599f10056e900100a8f80236fd6001657e508049e6a0203ddf0013fbc51007b58e00495d2a101eb6b8013d3738800e09c100d129e101662c8011ee3c0801ed1e002fcfec081d82e4402d18300448902002580c800489a10010f34f8800cc0a0040a0380800ddc400a3b78880255c610021fe82001001800b94260027a6661006f766201ce74400aa55c00120b1008036302c25221e1b181817140a0605030000
                  else
                    0x19f38400acc628045a726004a059810072350010b28b8406cb251006f2a4008c24b000801678045ea25080bbeda009084e40087e5e80173d9f0049d2ae20026a88201b89e00120b7c0023c888009e45f0023b20e0027632c00491fe8101073cc201c2650802c65300415de4201f38c0403abe58026c3af0028a048080f6b6801102320016fd55004dd116101a992401345650805ed351009d438004a0c7c4037a2804032f18008524e6020f6684010ea0900465aad008743ca0105277002316fe0021514a00433312d2d2925221f17110b0a0705050200
            else
              if Nat.ble 276 page then
                if Nat.ble 278 page then
                  if Nat.ble 279 page then
                    0x1cf6e0022dd828014ff3800446fdc0046b4c80132df4801407ba1007f1922003054401034b7801534b510091024009a1efc201eb900013c7010026d9d40055d04c00a74b58800c6b2100eb3ba009a37144032bd700863ebe080b561c008ab750010362a0046354b0042210a00828da440041ac04001e15004027924007693c400bd48004394fe100424c6201cfd282032e670042f0df0803721801023ac00082e6d8023b3d50802b52a009cfa8800ac02b8045475800851438005ba9b4400ef368401220c02033302e292723201f1913110f0f09070300
                  else
                    0x391cd8014b1750805faec1007b3bc00896be002069f8002f253e0418cffc011a9220200cd60080e6404200f7a484011f99810179ba0042b36c00404248012fb69840424221004e2620045c57402340708046055e1008a80c100808d401025018806b31e002b30f4005c45a0403ebc520031ae800855b70005d840c009205a840258e10043f7f20101aa10012746800220639200cf64c20114b94010164280242fde002748d000443b280206fa480107a28080eae5e20057d802028b3704019efc080322c2c28221e19171613110e0c09040200
                else
                  if Nat.ble 277 page then
                    0x1e10940123b140023a0444006e4980047126c1033812804031191000f17400553acc202933d00138b1400468f32009b1068022c09880235cfb0023fde41002800000bcb4f0016a463010ccfa2004ea304200536a8406cf49080c62b80093ec8401160b700414cd5004ec33a00521c3802168b2a0021353100bf794100ebb2420111da001372e0008691b2004a1108203c81200275f660808b0ec008edd18008c93e80176a9200298552005d142c2028d500043fa5e1005c2f0011ef0c800b23c600462d9d1005bfc40043813c023741388019c770023732302f2b2726211c1815120d0b070200
                  else
                    0xf8c04009d951440334e080263bcb002aabda0098e6f8012d7470403f1d900441356200683a0010607f00267ec6002d5b2800522c5400b74100405b4ae2004f6920086a62c023bf5080225b0c040ded5e0414eca100293390014e99d002898802002038810104621001f41a002b9dd0401571f420197da802083ac002abd6c0082aaec0234b61004607480087adf4201e6f688033ec38805908600220c520040a09c00ab79a0024ed1b10092172200e778c00821e180103bdf00205f6000553bec40101080101aff3004342f292827262422201a1814120f0a0300
              else
                if Nat.ble 274 page then
                  if Nat.ble 275 page then
                    0x518f5080856e6040ddf4800a82558024c2d100223ba2021c07e0203330380249a8920076874008c4cc02002f7a01074a1e002e8d940119eaf0008b21e8020f2b40100b7540119b0602030f2c008549c31006bf46008ab7740094f160042966b0801dbea011b9b582025c888802f85e008e0928010d955840063b40040b00440013cc8081d8c9820259f38023f3e00805bebe008a6cdc010be2481005391004b922020114f0002222850013b3c7080655b6100afc9400908fd8080aeaa002dc798200b5b5c021064e88060a83080919a8201fb034403cb31880709910029fc9040074a40008333e00273b440088c51e008dc2b802108b28020337500441413e3b352f2d27241f1e18100d0b0500
                  else
                    0x16251804141c704012681080d9eae0048cccc4039e7c840722410206d49a40025bd004377550084bcef0023304401110590201fb6004012744004ee5d4401694440066d0e0080b3790041553c101e24b400bb0f28405b4d80088fa600041cb980221f360040bf6d008e899a005d572000b74a88403de2b00278d5610031dbc00a56f880134f2d10004b7a005447f42026dfe8804b9c30049175c20086218020dc6e84068f13080c13100401df7800806d1804005e2002feace0058d3ec401de5d840384240406f394200ce4c80216c3f0041a5c90083734322e2b28231e1c1b16130d08060500
                else
                  if Nat.ble 273 page then
                    0x3339b00163a02080a3f6000545b1c4021f93801185f70020b27c004c54281014d5a00417911400ed69a101601702023b898401f128002242c8100483d8023224e802271130024bac80042a8d400bc4488046e11d1009e3ba100b301c00bc0bb0017568e040d31a004167d00400cc4108069b2400259fec0094ff980134d6e0025a90510090c74100fd64800bc4b600170767080abb8c2013752002212d180474d24002e7982021735a8802e6740012f2c7004edc4c101803b040093f104047a280025651610062be0080856500204984008fdab2081e5a8400afdea001596960808b350004fa30c021117380217af21004e798005f3de4203d4f70405b713002423b38322e2a2523221e1914110c040300
                  else
                    0x10f22c401cea680238718004adec40052a230008eb0b0041b2ec0081a8a6101b2410022bc10880540d30801ba2e20033ad4013d78e8046f40a08073cd60048a770020cec30011450f002063ca02134568200f5a20011c021040f144400984b700125209802311f50202adaa011b8bdc0226aea900496e30025a00020098474043fe000805e50e002aa106010be8c04014e538026ae90004a2b4a2018745800a683f8024c1d610039af800814fc4012b8fd0404f3212005a160101c559040263f8802476bf008f0cf000937434201e867001367401000a1e8081308600218b058022af4900896c88008f1ff802087918800a8140203f3c3734322b28231e1917120f0c070400
          else
            if Nat.ble 264 page then
              if Nat.ble 268 page then
                if Nat.ble 270 page then
                  if Nat.ble 271 page then
                    0xe92244018906c012e240804469c4004fe7fc1003d7742006d460406323b0027b442011b3170202d44f8020479908008ce4011a406800b363c880588e0080a27d4010f380c101dc548402e062100cc64c0097e614202564b80131f590021692e101e3774023b4878405ad1908078af2100d8b7c40122c38107cc4b08062ae40089bd840082f2480221d72004afe0a0052e010020fc4f80412e550041f962201722b40124bf4080329f0004322ee200ed8e8008f9378807ba4e008f06a0101c37e001366800401fa25010c2790004f9bac011d9610011d7152000386a009de65402372da804283bc080e3a3020172dc420192d58010825a080403c3937332c27211d1c1713110c070400
                  else
                    0x7d78c0808e74e0086dcf0008b6078401234a0020af2420049de840028f804074195080a4768040905d4010895784076db0010d794e0039d94000a38a5080716de002cac440056eadc081f58f0013bec6008663b80108cc14400716f008625320044b60c1007d7c0200950c08007efc080b72540105e0b4403e9410803ad85002ecf06201ae030009c2558402f14e0087292c008374c040385628405cab60045bce208197a28803787a080566400087b996800bd5dd0011b3888015059100e420c201c732820375ff80265d040808f37e1007effc400395c0016f972100c49f20092e9e00220bae0403b83d0803d3735312d2c25201e1c181613120c0500
                else
                  if Nat.ble 269 page then
                    0x68b3e00282a5001104a9c201a4350026bd3a080cad380046ad74203be6204072ab1002a6992004f5b10005e5d40042f35c008c9546201776dc4028fac8014e4e400297340200b5cbc008ce74002184b2080b133401116c58022208908047554004585d4008a5450008e78f801198a21000c472009c566440361b501060dbc01055196101dd1e840341f28042922e0804177c009f0bd8082667aa00728d7080a4a60201081f8010f47280209aed08066bde009ee54002179120012baa0008dc8740819d6fc202c6879002e7ec0042887800876094200b788802207921003935322c24211b1713110f0c0b08030100
                  else
                    0xa9adc0092dc84009b0830017e539020aa3221008e9f0009183e80218723004fe3ba005377f02026a7e8012df160020b1b2005fbad0022d5280025450b080838a00109428402030530047baac002cf120101643cc40040630207ccf50029890a1012bb00100eb1c008137bb200c6f0e00540e4c0132b8a0804ed5102083df21008a01000741e680460a8c008789fe004d5190023cfb98026a1c0080629e42009caec00a594484041cad0084c7a82005881401351ab0403f5bd002d58d0009709944022d24802352af002d32de010dcef0011660100126aaa100f3042101928d0021c02e8021a9340043c39342f2925201e1a1612120e0c080400
              else
                if Nat.ble 266 page then
                  if Nat.ble 267 page then
                    0xa7b3200940f3c202279d0023097d0045ab9a0084842c00aa4ab0022aa9e0804592c00487e5800929a20803f854080275f40804a34020349460403b61208048d26011a0fd0021f27d010336df008ffdfa009706c80801ae58017948008075a68400ce1b020056be8406d5340208449c008b2c040210f8788020607040da99a1008b6f4013457a8045cce40042c40e2006f4ac202e9fe002450730048417e004dddb040182f30040372d00475b980045ccfc0209f518201276c100302a2625221f1c1915100e0e0b0a050400
                  else
                    0xe45661014ff180222ca5810379fd0026a550008d445c008431100471b00002cb87e010b5ba48010f2e002137dc002124a0009ce19840221070022c48d10011320100142080208f058026878d0044b06020003d5c201009700406123002c87fe004ff43020003488017eece080b9aae101a8ae800ae3bc0023e981010f67c6009c490020334958043e4650204cc9620010be004012738017df20002f50f2008f16c4020fce60047d249002f61ba005ab1dc01229d400221e77100c1bfa004b4e980094ba880205922002057c0011b0dac0131bac84049849080832761012fbf04017f998021b4830043c352f2a292624211f1c15110c07030200
                else
                  if Nat.ble 265 page then
                    0x138aac01228ff040453740045dd22008a8228203ed9482069d4c040aa87e00484274010f285801105cb100f71d0005a0a14202e3fa0042b1d20020beec201f2fbc08367bf0444f6330029ca90101148fc021ebc98103d29108057ec0004a624402064790047a5ec008a73d0011315080120d57004255da008f8fe620187b2c20279d88023b63a1005c7fc00428b0801828890806ba640805e484100468cc013cf778015f24b080f6f7e2008e3ac403d0d280461f900048fd74200f20c0083376b801667df100c82822010c400009d3658020d567002c55600097e150022416a00136142004f79c6401cdeb840391140046374310051f160048dc00020af178400330800843413e38332926241d1a1816120f0c0800
                  else
                    0xbc98c200f2768011545b802116e60021bf6a101d7f84202e1500025882a100ae7c0008e064c02081780010717300477408101e0b842022dbd0016b784004d581620088b0400bd1ab00470d2c0803c50410071d44013e0038014939f100780c4010795dc01382208016349300475fa6100583b4203d4e580170242100cf39e0114e5d8402720e880181ff10013a3810197d0c40320510024509100255d6640088fe40093d6488016c9d00493a5c200e3290041451d0021637d0020e97400973dc402213590082b0a0080342f28272522201e1a160f0e0a08030300
            else
              if Nat.ble 260 page then
                if Nat.ble 262 page then
                  if Nat.ble 263 page then
                    0xe0d0c020357f0023a4360023fb15008e7034101bacf00234a17001256e0002454560101ce60023cdb7880496db008ffdde009f854c4022958802399f11004d9e800838cc000b2ca60043a747004ff1ac009d17b800b5335880578d1004826a6008ab2b8020faf500101c59208a58b01012d07c2019097802056fc080061c0101962cc00870dc020099dc004cbf361017fb0c00a9fcd0020ca15002f4a34201065ac10115c000416dea1000a9fa101f293c013d8630017ab8c008b752c8008f9d4012d4d180256f8f0087e7cc040b92a880120110011e25f080eb9a200994000012ab7000139a520023c3a3832302a2928201b18140f0f0a0400
                  else
                    0x1ff894023ccee00164b8b00469ab000464290013eb1090077973100626bc004651940204d6f0407a5a9400c7c7c00519f54012024704016e57008d1346011827e4012afe78402fe4c10042c34101d40c420184e7801682ac008972b8008774a0080481d84000a57100c718a0037ed64011a10e0102878c004407700044ae80403ebe2801581eb080adc7a2003f514043563480266fa900493eda200920100129f270044e5820809aed6010f44400214a1d0016747c00486488008cc1a84021bfe002385d51006ff08100cceec201195480238424080500482004ef2c0082b7e004042d1002e4b1e005b9db10015e6f0801be030803f3a35302b2928241e1a16110e09040400
                else
                  if Nat.ble 261 page then
                    0xf8fa8101a811c4021c2c802303b8002df916009a96d4022ff348025b3eb00424e3a040ed5240133eae0403b8d8080a7b780085c6c4022259084073626008c49ea0090c250020e47e0010a3c02005a18a0080307400b44d280144e57002794cc01011ed800a951f8084b1d601041fde0042ee6c1022a69001444741003fbb000975e0002225e48012b95b0085663c100a5e3801067940045494b00887550200c00cc20136e60101fe26100169b8021416fc011f5a90023e7f9100302c27262422211c1a1612100f09070300
                  else
                    0x4a200008077b0017b60c080aefc4004a1f300089e5300260606008bb92220147d10013be3b2006442e00878e76200d978c401690a0010ed5110011a92201d991c0223b1780231471080bce92101117b9001e5230041342f1000fdfc005d862000b981e040587ef0204792800475a18012238b08000c13080f0e380056e26c011d7150040740d002693d61017883c01248be001622040805de7000896394203d9be8807c06504097d620091bd882033ca68021357f1002f2d29261f1c1712100c0b090605020200
              else
                if Nat.ble 258 page then
                  if Nat.ble 259 page then
                    0x5394c00284f4e004d4e1c2002917840763a4400d7f8a005a7038403f60c80160b9a0402ff7610119128011342c84073ec1004b85da01145b5c2021c8980832121004642240081185c40274998023102c008d794e009523ac02245868202301e080c2eac200cf8840119d628801877a00210f2e005eb91c023833a80115138008b48ee004f7f94021b51e08020b450803d70620143d94020647ca0002834080d147000882a4400a41e40042588a0022d2926232121201a18140f0c0707040200
                  else
                    0x300238022bc88010c5572005763ac402761f000c02570805ac5e0119739c201293004020eb8080dcab000995e3d002a6de8803b161002c05440097ec7c2036c3c0023ac050802ee8a100139b8043c2228013c59500838e860043625810387038025f835200b725c20149f500124995002342a00043ca061014cf24200044d801054e2080960aa009fe440006ef23801555cd0046293600467674403929b001317640084b1360058281d0025d0200104fa2002f7238010ea56420176250400c8d7004eb9062016efa04025bd10040b37d08036342f2c2826221e171514130e0b080400
                else
                  if Nat.ble 257 page then
                    0x525860408aebc100ce5fc021104a080637980029cf2e100d37584012ad28017a150002e6e0420192574009ff77080711d1100ce18000553fd4201071200148663004619cc010ab320200e0bc0023215b080fdec0011814300111d058011779b0022943400404fe001074a08206f541008b67601002ec88200533e0013c0fe100625740045b44c400109b8404e9dc00819ca601172ed00203dfe00157b8001029272524211d191514120e0d0905030100
                  else
                    0x397e0804608d7004a07ee101000bc0217fd980226b4d008bbbe808092b10200644c00254e9f4005ab98100ac46c00b3f1e08066aa01008776c200f60c000abd5f8024742d080037520117050c021c9690012c59900820264201e13580227e71880173620022bd8c010369fc0236c82804527d5004591f6100a48c4400914b0010a14e0080ee1e009ab5a8011e3180802dc861002be5a2003d21801006ed0027004c004d9dc4005644644020c490011e8da004295aa0040c4c802349bc0013f969100eeb2c1016ac08012b9cd8014a4f4008e660a101ac9e800b51d201045c04008c1026081187642022d3604038318080959400112929400a1e880020f3f2002d68f41007c988008d121880087fa10046403d3a36332f2a231d1614100c080400
  else
    if Nat.ble 128 page then
      if Nat.ble 192 page then
        if Nat.ble 224 page then
          if Nat.ble 240 page then
            if Nat.ble 248 page then
              if Nat.ble 252 page then
                if Nat.ble 254 page then
                  if Nat.ble 255 page then
                    0x162f9c01281e62003c4a20805f67a10047cc44008a3d0042fb780803209c101cdba402189db04060c260808805c008d8eb820112ef000dcf8500469e5e010e083000945820021cfbb002f5a3a401e9264012b68c8011c002004ff7f000970838802973d84049e15002500fe01062910010741180207a77004f71c4005d61dc0127ab1880305360040905600508604013e9e320046a22002070760116a664082cd208011713f00403f3800982ecc201726e8202401f0040ef1a005d1c1c013a37380166fa7002a50742018c80c402d30410046a1b00237312f2f2d292724201813120f0b070300
                  else
                    0xf4b1c0050b0a400b46350802185d002388f2011b309400923fd008247eb01016598101fd9a8023629084063fec00498c5e2019b8c440168eb8807879c008ecda0011b8dc000aeba68804b06f008624be008b69780087afea0065efa1007606c0089ef3c013ecdb8013bd78008ec5ee008016c802398be8014bc740028ca380106a2c00230a880015fd6d0049dca40110b0dc00bafac8046fbbc002d083e0418a9c0012c9370024fc74080364742006aeb804341050021a333100111d4201c2dcc402e64a08058bf60046a0ee004c8e34011201b04017bcb100295320056b13010210098013aa6d0043c3a37332f2d2522201e1a16100e0b0300
                else
                  if Nat.ble 253 page then
                    0x3ee000017b9fb0025aada101b192400b535c0045d6350029f4fa02116c14008b75304012e3500222916009906b400a0e980013ed9b01071578200de798020e9088026cb14080acf76008e7f840119f85804334550025fc90040204bc041ddb08012dfda020e33060092fb0900131dc001410080087502c004b1b7c400c4708400d7c4080079c420007d842019d90804277990047207c100d91e440142250401f025100f7216021e29e0022870d0023b51108074924100c562c4010ebc0017e978100e2f720110563c20038d104068915080a690e00856ba0200658188003dd40025563c005fe0e8202456a0800140e1003e3b38332d2624211d1a18140d09040300
                  else
                    0x154fd8011ef268400a1b6400fdd6e011c06800137f060017100b004c489c200eb56c008f2490014efe61008d9da004fb92420076be8017bb80008c6e8e0807aaa8103b60000472f45002c6bf60117dd7c4027d209003b14c004b0f68004f91500113103802173b6002a62041012dc380223f030047fadd0027c3d2200a21880090fff040192e500420bf60098f71c021ce8d00219cfb080fc23a201d99b800b79cd0012f9480081b9bc2016384c021f467820575d80807fb2c10082fb8200f2db8045ecbe00460e54004ac8840111a18002166130083734312d292624201c191413100b090500
              else
                if Nat.ble 250 page then
                  if Nat.ble 251 page then
                    0x23fc308025a040041d0a80081f3500201cc70081bc85002056c60092e524023b0730023e26a0027201c200bd9880207f148020c8640083504e00428ae8403cd5800166ff50806a9d4100c6ff0080bbd420022e3e0021c8c4201f3adc01265040012a143020c1af80113ed000122ca9a00318e61001f10a040224c800be7e48043af9d0023bad0200350e008204ad802399f5100580ba1003ac6c2025781802499171002a2a2523221c1a151513100a0906040200
                  else
                    0x643ac080a29a800944fd02022ada80461b100048871a004bda600410ce98046f28500293a9c011126b00120a3ba003b19708064d22004aab68010acb200404d66008390b220091a004009b9d000904af080b6036021c0dac00b3d57002663d60040f8b8201ff7882035c4a840780960106554c010412140403ede0804f825100f2274009181cc011b09580203566002f34642017c530011428880213c21002da240005977740815e85008124580042d2927251c1b19181713110d0c08040200
                else
                  if Nat.ble 249 page then
                    0x228c380431b35004de8a00043cb11003af4000246acb08086384100e4f8800924ff0206251100493c6408103ba0403cce08405ff310083dab0200a5c6840082cc8016f6f51009af38010cb7d0200b7710014143810067e481004f13c00bd20600150c5d008687b6004a10f02000d65801754e8080f3a7c0810e674040a07680164eab1009cbb44011fa08201538f8401b3bc080e76e801174bd800a753f8803f83810079d480101760c0230a250405ea04400a6eba009215204022b788803b55b00462d52005bb7340121af600437c8e0802c9180080af9800ade420014b6671003a3836312e2b2925221d1c19140e070200
                  else
                    0x3fa581005b99e0209d01c200a8ef0047e69e0029a91a0092b97c2000144001707d6004872be008284040130f920015f4580026ecf200973a30401867480158efe002ae9ce011ca6e000a09620014005e1003dccc1016d208008893e8026070e010a7c3210124bbc013910d0201d3320021546e011d931800a8eb700418fac080fdffa005c3220012339684032a5800257b5e01062360400b19a80179bf41009c91e0808750801040418800250e004e8cb41019f21c00a77080024692f200312d292623211f1b191613100b09040200
            else
              if Nat.ble 244 page then
                if Nat.ble 246 page then
                  if Nat.ble 247 page then
                    0x7e146020f710000955e1c0085e190010912b002b0e58009244980221f25004311a9002f1df0004704c82003e2100267c77004ac03e008d4638009a36388012a6f010dc72a040c9dfc008f4980010d1e7002a649420115a8c009b8a60402bc9b100f050a1006e7b820160420020f21b004f4456008d5cdc2009afa0027a6a7002f2d16201d477400b08f98014ce26040c9e6200565b450015ddc00102196020bb00400523bf0010db3400271b5d080da9540098db79002d6de00146e28002312c282521201c181614110e0c08050200
                  else
                    0xe9f4a005b06084034be28803714b2005491c0101141840013798027a22e0028a5c6004b62282011b2d80101e76002977760112ad080810a1c8011b08808019a04005cbd802036010040682320029b9b4004aed18022dcb0004596300047331c004e132c400e50284011b83040cafce04035e30023a2802005ed361000e482009f1ea90009cb98086b4540028febe10111a9002185088014bddb20056f2e200a6ed0023c3cb00273e17040e3f02101013a0101e68e8040df6500809534101185a0043ea9d8017b2810049ea16040339d4203bb908803132d08038312c2723221c1a1715110e0807060200
                else
                  if Nat.ble 245 page then
                    0x1f6ac8020e3bd004fb638005d85600227804801315f81004be0410182250102f0c2004518ab100a1546800cac2c203a2590026ecf5004d955c0057c2ec00ae52e8805101a0809c2f0101fc4000097d658801a2740020cef88000f87440085f38400b818004cabc42018f768009d3bb001166d0002ce0c4005217c8021308f0016a68940042498201f821800b8b54840605160087055c009868f8202df8704058cf8002e22e810170688202732b0044ac6440073c08101b0968021f7348406ea6e100d582a011544a000aa239020216ac0022fb12004542640236181880698ca00884e4c020034a8023583a80161ae5004bfedc041178e4008aadb0800411540042403b362f2a2824211f1b1813110a0600
                  else
                    0x83d84008ad888020e94d0201c814005d02c400b74b0040472e208053cdc004a69e42039b2504027cf8080104fc005df40400b79bb84036fc20803e3540046970c2004da58025febb0049216a100fc584201b5178022c366010421f4005aeaa02034dac8405a7c508095840040928bc010890484067c27004b1056100d8e88009a90c00233d724002baca00832200103d9140806ef980046f4ca200d12244037feb8404ca5510081fb8004c07dc009790c840093312000a000801fceac403d4dd840696c30080d9aa1014b4f4081fb38001379d3002232261018418000a94c880132b711003b37322f2c29231d161615120b07070300
              else
                if Nat.ble 242 page then
                  if Nat.ble 243 page then
                    0xa51200051821800a14a08011bd710802410a101bb3e40134aa21002d87d080d7b52005a4e5001315f70021fcea0043030a100803d0400d18d04005adf08046dc4201a42e800912c900463bfd100c2bc600527bf8009a3ba880323fa002b70620036a6e4202ac5210010c2f00241dda00482d90022864f00420d590027d496005cea58009c3e100238446002c35ca008640ac0235cf58802f4590802823201b1b181715100c0a080704020200
                  else
                    0xe4680041a2c7840278278804e15e1007e312800d81ec401752f820193bc0801b6d8005db2e000b42d204056395002af1b00086a8d4012493ea0046cb000489cfa004f1f500107db7010001fc080c8d86008d493c008f9a08400675a100e8b4e01171e2880093490807b2b60043cfe20118637c01009218400baad008e9e42101a96b400aabca00437370080fb402101b89044036b430046c9110803d3601001ec210023f910803f7fc0087e626008b8c4c201283a840615c5100af1882015ccd880259e38010c8f0100342b282622201c191717171514100a0500
                else
                  if Nat.ble 241 page then
                    0x1030600417ce60807d562080cabac00565a600235a1f8405eb2b004795ba100efa100812b950040a8fe100eaa64100ce7890006d6e00868b0d002cd7c2008e55fc0213116002183b800829ef4101befe800b5d748012ab4e1005374c1009c80020034b08017ab1b008949b0401063d4200a2ff004568c30029cb6610084aac400381c001019f6080ef21e10178fbc202033f0043cf80008722f6010ac114010861e8027d1b6002e5bbc041962bc00af95d8021a2e81002ed440042224800a8e5f0403066f0045634c100777f40128d9000137d8b100373534322e2c29231d1a1a19140d060200
                  else
                    0xb6a3e00800344009099980403f18008969f8004dc9b4202f4298043d365400645e41004561402378a98024eb8108082cfc004f26240114aad8041ffbc010292160413e89401261a6040733b604092c720081b7f500382358406748b008ba04c00949e3c010178f8026fc1d004c08c6021718d00096bf084011d46008bba4020064914403f50a0806a7bb0028fc482010e498201ea0e804308660022297e101de1040234d7b8042239e1002c2b2a282826221b19161615110c0a0300
          else
            if Nat.ble 232 page then
              if Nat.ble 236 page then
                if Nat.ble 238 page then
                  if Nat.ble 239 page then
                    0x4b18e008895680205ffd0207f7091009c4ca2009b5344001cc604074fab004e6be8101789642028e998404f56000292e26201e812c021af678017193e002bba4c00907d6c00965518107a15e00254fdc00407154401bd910012d7e6100faefe010b1c7410083eb08002d82008ecc24201ce2b002322b1808452e32007b8b40047e008010597a90008c9c100fe3548013224820255f580219f5d0081a964009d39e800abc4e8017fefd004b110a100ebb9010170b22001b813100fc7a0011f8454403a0ce8013bd911006a98010040ca001015d08201951f020daffc100f29d801182bc004095240803c3935352f2d292624201813110c050400
                  else
                    0xdf33e0058377801225688023e306100238000083356c00aa17e0014cf980205c00a101ede582036197801698ce004bbb2600942e2c011dc1c8023b1bd100521b200442c1040352db00272c6e040b658a10119d642023b718800cd19010112a600821364203a19d820456a500461140100788d80085d8a08007d1c004e44b6200d6c24200311e001622b60027e84210076fd8102d8090014f89d0028a2ac00461a600138e518804e09a1008ef1a010e23580214dc3a002631f0803ae3a2006d98900137f90013b4e3002342e2b26252221201e1a14110e0a020100
                else
                  if Nat.ble 237 page then
                    0x2b08a008558250084cb80101097d4201f69f9003dd612004f6202003521c0803b548017934c004cce9a00562c5c00bd4c7080738b8080722b2201ded1020326870023d80f0027ada02006b9542021f920043888b004f977c00570be0010a6b98400c0d4080d5ffc00584e14401c0f18401913500200ce6011b4e4c802d20800244c7c100edd76004c29380111f7684016a33100738741007fa34012454e8401443d00400cf0041549940126c780013825810054a780054ae3c00a06b10011875e080322f2926231e1c18131310100c0a070300
                  else
                    0xd417020173689001d2998012aae208050e680098317c00aa8c18400db3f0800d7d0021f0d644031abd04034cd010027a860084bd680807a1b0010be430080a594010fc029001f05008036d660045c4980400eaa4203d4ad80467191080ab3b400926108401c7200801745a0029949e4010de8400879ac8010b74b0800e9d6101bd410020a1fe8105eb2310077b3c0059ab6400af170840584ab10019fa4200c75100091379840348f7002569f40103153c0202b8c0015e30c0044cbce00509b54400a58184014736002342f2d2b231e1813110f0d0b0907050300
              else
                if Nat.ble 234 page then
                  if Nat.ble 235 page then
                    0x3cc5d08073d5d100ab62a0203f730013e2c08804b7b80807c6fe100c2d8001078610406a2db00290d920091beac009cdf30010dab220009cae00592a2c00a5efa8010804d002ab63a0082652800ba3e78405375408071308100167c802159b6802265f50023efb680138cf8009c4e3004229260042e9de009a84442029b52002400c710066be0008735284005fd18087e3c1080d771a008820042008ee68204eb96008517de0107eec8401c8400807b492080c131c0051e15820126e7810197fa080e4fe4100e9f3c200990f80254da00403634322d2724221e1b17110d0a09040100
                  else
                    0x185b740217cd008029dc208044e0408055518013ca4800150c49004658cc005f127801055a880808cba00450d001007489000b49ba801275e2002cf8280111e6e8200c6df00212e0d002046b00044e120401ccdf801170110021f16a201cdf20400b97e8017b44d0026feee040c41c80097685801263d51004594e2015929c022aa878013a90710034fac005eff5000ad20a0024e7c60029b3e8002b9eb840044830017287b004cc8c40046e6582025b8d00138a8e08019454004360702003239a006993300487bfc008f6efc009ce0080121cf900237322f2c2a2823221f1d17130d0a070500
                else
                  if Nat.ble 233 page then
                    0xca22c0058eb10401ff180013558e0025357e2008a9c8008de2c0801486900206cec0080290c0232dd7001525b501075e0c100d3cf820007a70407ce99200f3d72005dc3b808355f280847dab0808e4a6010ecf580098bbc0041e47f10003b8000983e58021f8628400e95c080064420057c488021ccee84035aba002397fc02030e2000856a70104a66a0407ac8a1006ae3c008ba758010b9710806c122010b8900011134408018a980042a06a005fb7cc02337ef00228fec04022f16005fa36c021160500815eed080279f0009c216c2035eb780169e900027b1cc10051740081ba1080236bdd1009d6d000926fbc20080340014538c010866ca100d9c0c2016e9680205d0c004f48b6041ce0f80120d2780204bc7080483e392f2c2b25201b1715130e0c090400
                  else
                    0x3b5700804b4e00028da421011370c01179888801ddc3004a4632009191bc021e18780432c760023ab6c100f2c9c02182de080293d31001fdce005f88f0203bbb90043a1c408069cdc005b10dc012bafe0085483800204c001015dbc000a890990036a890026bb3c200adb2c4031ddd80159f46004a967c00827de420028be0047620a08077baa101253bc00a499c002231610041e636201d1aac40264d78013f12202079902008b96082012a1d040237d40043bf641017f7e500184c40402ad7d0020693c0056fae8012d26c0044cb971005dc1801121d748013394801229990203a342f2b2a27231e1917130c0b07070300
            else
              if Nat.ble 228 page then
                if Nat.ble 230 page then
                  if Nat.ble 231 page then
                    0x1cc2cc20340e1840646a3008915ce041c57c440304b7040287040044af6c0407da60023928e0015abef0049b1060080833400bea6c8022dcf108050b8001089ba8400b61780211323008f92d02018ff742004dbb8807e962100b9494401446d82023fd98103eccb0023dcf200879de0004d01f88008b6d080e4afe003a091800a84a78404526000874940200710c0012920d00146a730027acac101239cc40174950401c520080d5d1a101a0bc4012d3908045231f100a30ea0115c1a420281c80013622300459460100a62780214bbf802579ee08003dfc101e2a6c0131ee100162628040a99d80094ce3040243ed8402f6c208039eb60043c4b840357840040450f100433f3a36302d241e1c1b1815130d0b0200
                  else
                    0x2fb6e8804f07410089126004b254c011417f88050ed508089b10009100e020110ff8021d6d50020430a009f6560402ce19801531eb00474880009f9700022c756802389c200252a8820061a0c200c25508005e7b100e698e011784888023406802429e3080662460047b038010f1f500108e3700209c14011fa738012394804043f6d002194e0101945f4202c74688073b5c002dc31c1011fa30202e7b18400e9ef080f3b72010acd98203f018804744500089d6d000450f48013a55588053726004706ce200c35b80807e3388041a4408050e0840001d35003980d04051f9d0083e89400451c0400ab0060804bb300023e39332f281f1f1b191614120e09060200
                else
                  if Nat.ble 229 page then
                    0x4ad3440062960008f1c3004556851009806e004ac368008605104077f98010bc6a40415ccc42012bd280222fe90201e3c8005ca95c10291c99005180e020697c2011cf08800a37c780246e430404e89c0088eac800a62f7802466e90024503c01016278013e22f00172e45008ae780100702f8013434f8804dded002527a400865264402e83c8014764400435b1a0042d5cc00b257c0010e0b91001aae6011c877020385d58204c75f08032abc101a82f4010b87190005abb08003f84005d9f0440229a20406cdfe008b2b3a01161e3c00a7bea0404cd950086c49e004985f0400e5bc840186e40023c3a39352f2b26221e1a16130f0b0b0900
                  else
                    0x2e444040376a10046d3c8200a8d5c008f108840104af00203cca010f868400bb362002619d3080eeb7e801cc7d4400fa658806d7fb008d1048040b080c020956a808117320080ff780100c054203082000454f400048bf101009a6c8010eff602059a380088135e101ec5502038e208401d7e2100a18420112d2990023a5e0403cc3a008d204c2015bc54402b569840494d300271b38004cf9e8201266d001131581001e7ce101f082400a85bf801411dd0809d730010e0600008f9f68020376300432312b2b2a28251e1d1917141008070400
              else
                if Nat.ble 226 page then
                  if Nat.ble 227 page then
                    0x6c8d9008d62ae0087e98420373ca84062cd80026274a0103b9042015ce504066f3f00266e54200c430800be61300168f741009d27000914948021da4f00234a870801aa3a80021b4c022e4928044d7f20803723a101e8a3402156e384028277001139b6009e5dc00234f47801517260029f6140043625c2005d0d0026eb211004dd6e00867a98023085a8804dd06080733e8040ab7a84009e17820564b90025b98400534f0880257c58044816a0025843a0407971c40019cd00170b3d004b8f420415980040232790023b4a204076700008eb88c0103b8c8045da950107d1fe0088662c400423a00100d4b0083d3a3635322a27231d1a1513120d050000
                  else
                    0x1e0934013b45300403db0008dcc8e0057780c100e13d8021812b00407fe4201ab7d40132a311005354400873578010a3d5840065ab040028fa002abc7c040edf700112b9188000831002d66900098d1a4402b33900151aac00871f0020081df8012c1a80014e0340027a9da0406f888020bfca0044048b1002dc120084a49840056218406b847004c33c6008b666804128a7010003bf0808aafa004b8460008fa1c002434c80047548a00866eb40096dbe00847083004712740049573802031bf2000292e0089807c01127248402438980239c6d400500c0201fce8820272410802ea030023b38332c2825221d191411100e0d080300
                else
                  if Nat.ble 225 page then
                    0x73612041e0fb84036af3002642d5080b3f1a080cf2d4201245e84000670002ffc26011efc7800aa6d28083cfeb004527bc100f6a48403483880146957080336c6201865d000a856f8047f9fd002abc60200c6f141013a590081dd8b080e978c2019c5e4202ea05001511090801c4560040c3cc0101cd381000aac004fe012200487b800847fa02005564100d8f60101517a4008ee4704014c64080b3d2e00556f68201f0030043a9320806a3fe00874e5c012c5b80801dca8008302f2b2823221f1d1812100c0807020200
                  else
                    0x64c6e00842f08011c574420368cf8024667e0022ede4005cd644022c1e480154f72400a8ad410106b10400ced2801051ec002f11ce004e3608401082080204ead00298bca004a84742013b5f8011be1308034a9200263d91003b36f8044a64c00480f16008fc1ac02010c9804782b5004ddbce005ade3c008dd0104073d0d002d5d96009237c0401e6e008056ca30089b1d8040ec234008e1c70010b99b002029bc0083b7a4403c70b08068db00807669c00883ffd00357fc00168e63020435ec005f359800be16100138c4600267558009e3e90201b36504013b570103937332c28221d1b1917150f0e0a070300
        else
          if Nat.ble 208 page then
            if Nat.ble 216 page then
              if Nat.ble 220 page then
                if Nat.ble 222 page then
                  if Nat.ble 223 page then
                    0x90b72009844b40096a4b9002699c0048839200887180008e9fc001164e20809e1962005232c200006e0025f9a8100ff55c021c8d94013ad86001370ea0024fd160092117420214a88021e17d0083ad320806a85c023fe78080367eb080239ba101de88c2021e7b002323c0080248b2011f7d6400a8b3f804715311005a7002009d404203be930406d27104059cb6010457c001054e78807b6eb0083d73e005e19f402220eb1001bd0a0802c2b29282421201e1b16130f0d0a050300
                  else
                    0x1c788400b6cad810638d70040e800005cd8e40132e328015ef95002894ee10065508400941f0046a0b60088e05e100f3c64011e499840222dd004ea3c0011c96080238ca384065305080bd90e100495e400bc78d001148430402419840029b3000814d284077f97008a43620212c8b100250ea0013921b1001bdb800907a9c201f3bc0403a4a800448c4a008f06a04018ae900210029001163ee01191f4c402423b80116f29002e5a8c005196742013c3e84026a73004301a601013aec042675d88047b110086d01e10045cac00bb3fba00639ee1002834e0203a6d0203890c080485c8004676ce1006492c008176f0025e0fe0023f3b35302a2523201f1b17140e0a060100
                else
                  if Nat.ble 221 page then
                    0x1589f0009562b0012a0b400252fc800817b542020b6608038a204003cb40010277b84004a4180165890004b908e0115e29804195838801d5a200801d40009ea18c400fc8a8010b0db10088c9001056d784031c59001206f70802adbe008dfec020017038402aadb080190082015435c010eee98804ac7d00262ed81005670c008565a801563e2020a9ca0010f5f1c01189a9a0001104080ead04101a9e50202abc200154a6e00881ae610135a58801aa4a0011df2c1006fff20107e424012f46ba0043582200332e292923201e1b191715110c07040200
                  else
                    0xeb6f4201954d000a473380430e840802163e10120fb0011aaf380231a550045f904004aba6002322be8045dc48002302280081abac01018170016b6e2080308660083abe800861c580806f13080f89c20059acb000a13a5a001d30c0021bdd6008324ac0105c2380158cdf2006f6c600830a3400a9f5004008a8c1000c902010087dc013431808066170002b8102005452440208029a005376400816c86100e00c4011de8b8025330a0807c3f2080e6a3c20180f20045e85b0028f518100e1e7c009b65788058d3e0027145e80079f6c1005299001037d20043837332e29241d1c1a16110f0e0d090500
              else
                if Nat.ble 218 page then
                  if Nat.ble 219 page then
                    0x7f708100b98fa2016930c021aea108018fb5004079d2200a1fac009381984065972002c69d80052a4d820241470406e1700084cbca8000fff4200169d8405757b08054be40118a1a4402c8478041afb40040798c0040ec84403de1a801521500809085e005183280113908801243bb080336b62004302c012b14c8040059d100cfac21014006820046730027a8e31006a49e00866558020cba28047c8ee100d384e10061db02009e11840779e0100226600054f48c401fa7200229527008312b2925211f1a17161612100d09050300
                  else
                    0x2a1460023f3570024c2520041a00c00809518015c7d40047ca8a101ab40c203853b04069eb0002c223a2014aad8400b81e8027dedc004aa08e0052891d0024bd90010a11500201718101415ec02229cb0017b30c0804df760206e6ac203a53380874d900024b12a101c29c42027abe080271ac00210df8201dc7b00139c29002481d02007e850008e2e54400b4f60046a96a0807d38e0049727c2002d140400d1e10100b57c0088afb0008e887804091e5020f08840044646c020049e84078e9b100deb68011a8ea8012df7f0012ab2710036312f2e2923211e1d1b17110d0b080500
                else
                  if Nat.ble 217 page then
                    0x5c19e0022eb7600457d7c008489d0010584a100ec290011150dd001baa200429b91002504ee010276f42035ab4a0069fd9080cd08e01163570005a2488200af57100f4e02005bc228020eb11040187e91001fa162002fb0800ac6e200148ea004068c520080f8dc023c6760406cbe20809564610117200203c27b80115e28002aefb42002fb4c010f38f0046bc44004b9b42008f3f780100bfe0807405d004dbc722013caa4401eb63002255330801ec34005fc4fc00bee8f0807cc07002c95a22013a6404039b13040707611009adba1003d4ec20235778402fecc002557f00046b4250007d6500400a540023d3832322c26221e1c1a19150f0a080600
                  else
                    0xda97400821760012ba2580101e1300262bce201f1964402a7120804bd900024df502004e03801076300020dedd0047a636004b56e0008a3b08400f0940080f50c0410cd9c011d8278025cb7e008ab968004cda6800956db00221d3c0803d79608071a7c00bff91002643ba100f6d020098422c202f60a0023c61808067f5020174128008704a04004d16001e18060052b830008f9600024c8ec002b909e011c6c3c40202c900434f97100614ba005bf5a8020d7e804073789002a2b1c101024c8020ee0f002097f61003432302f2823211a1813100d0c0b070500
            else
              if Nat.ble 212 page then
                if Nat.ble 214 page then
                  if Nat.ble 215 page then
                    0x3ea2500452b0108097372008e7f3c401c88a0403880f002239d020179830010cc8100149d5f0027cb70801e9bec00bb4ea040305f800258b7c100a1968008606208079137080fb5c4100ea81c20148d00405e4f300288268400f4620203fb1d04045bf3010782920081b6f8010239310003b26004c602c010eccf80228bf80021140b004e7cc800947b6020211960400c903080ec46e02180998202ecaf00858ccf0047f6da009f8fc0012b0e50012710a0802e2725231e1d1c191612100e0c0a080300
                  else
                    0xf3bfe100a92000209440040109bb020e83e810192d9c00aecc60405adae0806cbc8004a7d78008b08b0400b46a008f7454009381f44020b79040344180043a4320403952c0106b478407fabc001d5ac2200e43c040130b2002019db002c3cc00090e2900239fb21005a76e0040cfcc201db07c009f685802766a40029ab32010f03f84011ed8002039d9002f62c0101439580117edf0206dfbf002c89d42017a5f04019eb58403307604061ea820003f35002752c0011d42c100db3740049f81c20103d8001403a5008343028211c1a171510100f0d0604040100
                else
                  if Nat.ble 213 page then
                    0x8cdf00108dab80111b43004effa0100c0d3c2001a2f8017a3b8008e2dfa02191fa0011cdfc040382370020961e009e96d00135ce802068798004b40e21012b96c0418f49002102061003d04e10120de8401d86b88001193040dceb810117fec201e1b380123181002e1606011a8fe0402e6ae040594cd100539f62001d79420395650805376d0047c62600460194023f8140045f8f80102c0240042cde4103c4dc8015064a1009330e010bad7001164748021794f080ad2ba80153328009baca80120c050042a7ae004413002039ee880272429200dd5b4008b837c401599590026ef70044b92c008878c8020f579801000050103f3c393737332c2b2828241e1a16100a00
                  else
                    0xec4c4011ca74802035710023130c0804cbb22005e028008b8fc880084f5004f488a005df44400b52fd00163e490809343a200bceb4400aadb04048e4c008d52500098f4a000b17f58020d235080a926c0113bcc4008b02600147aaf0028d908004abc01000351908067c7a08049e8e01014644401e18f040174a2004d30fe200b4abc010f81d8011148c0041e2b40102d66c102737a80427b92008296a8011b0414203190f8403b4d30101588a2001e6084039d810804e2ab080963a402096020200aa188105d572002ab7022014d09c20259520800986c04038353030292824211d1c1a18120f0a0500
              else
                if Nat.ble 210 page then
                  if Nat.ble 211 page then
                    0x164b8c402b10b8402f9bd100578a00089f8fc00a68f9801492b90027ec2c010a7dfc403d3d402079d78080dde34005e8b9c013606f80255760080a31da011321e4008d9c700174e6a080daa721016ab6c0098652804054ed04086f0a2006997420368728406cab3008956b0200a1de000bd76084013e091009a4d61012eef8401077e80103567080f5bac10167e740128e7c0040fdcf002c052a1017fdcc012bbc70405686e008bdccc1002571800a2eef80226b950043b448101f3a64203739c802321a81005bfea004ade680211abb8401610808037322e2b25201e1c1a1814100f0c0a0700
                  else
                    0xbb7ca005625200421e46080429fe0043c51c0101ac04403e6418024609908083568004044e800a72bc001185a10040f2e60053b9482024b6704044a3f200eb9ec1019b44c00b1f168017693408096c3e009172e8009ada98801f9110080caf2021bf9dc200d037801198af004a01f80045d72c1007bea2000713e010cd7fe0106f9c001131800801ebc2004ad8f8100eeaf4201880180409e1700401d14041f4bdc00baac08406f30f04032622005ae41c012ac23040160f3002e913000463a100105ec7040724aa008c53ac200fb36c009837d8011c7ae00238322e2b28251f1c181614120f0b080500
                else
                  if Nat.ble 209 page then
                    0x15eca40228bef80242a9d008281960097c658009c5548041c4b8002e87f2101be8202034dfd80230cb40083cbe6100fef0c4019c9400162bb9080c285820167268021b2be0021ecde0041bab80051116810165288104a96c0047caa610139ce8200a15a84068cb81001ff400050c06800a0668001241dd08031f1a00436b2c020400f040286b60804c7c8008219a02004000002055bc080098fc201e0a9c01236ed08025ff400445c400080af8c0094ade84015280100eeae201167f14202affe08043d59002477dc101934c8082d3388803aa450805ff4a0807e910803ed4980276104002ae6e610061934008a6ef880098b60043f3b3833312b292725231d1712100b0600
                  else
                    0xa1340201340c88011e14008e7664011cada8102833a84037fb410023af6005c84680122dd802039703008c7fba0059e8a840236818102b208004479021014cca020177e1004248e80022b28a100564a400be905080382ef008ce8881018e1d0008e3920042a766002089cc009bd3400134431880626d31006c362040c328c0096acb00106e12002038a6100ed2900119ee7a00328d6004e62a0005c27384018d8e00225c0b2002b2823201f1d1c1b1b1a1614110f070400
          else
            if Nat.ble 200 page then
              if Nat.ble 204 page then
                if Nat.ble 206 page then
                  if Nat.ble 207 page then
                    0x70e3e0048798c0050471c2018e538011117100212f4e200ad88410356918045e956100a95ac2015cf3804294760044eef610082fd80047c094020ccf980210197080e1fbc005b12ac082d3ec04048ba40047719c201fd3f00095d2280124e9e00827c34005e4c68202ac332002bd0e004119cc201bc274082f6f984033c11008f70a00098e1d4011d568804195e8004c51b000970748012462c0802211d0023da0201031aa0023348f84045c72002706e4008af4a8041493f040211820021ba8200465a740106d1c00203bc2080f9aac0117e82800905c70401593300227c0810048684008906b04008cb21003d373633312f2c2725231f1c18120b0800
                  else
                    0x7d304020a44a8201113440215d7c8047e1a9080c27d8040ba198021013b84014a16004244362001e6900100796002028e60022b3b6200258d0202e0d88014ad650807252a201738c400a7a88002253ce00417ce40117cc40008d219801164d2008fe9ce101e68580239f6200253ba508081bfa0089fe440238c3b88035e0b0025ea9420092ca00135beb002621860809bdda004bf34c0117e7f8042487a40002ebe0812ba700123e2808024ea9008aa90601006e44013aee000174c96200b7c5c10166e048015a1188011ea510035312e29282623221f1c16120e0b080600
                else
                  if Nat.ble 205 page then
                    0x1393c8011e8ed8010abdb002f0568009bddd88033bc580206df8002018a8201ea2a8013a2ac8804203b0800f720004190cc010214f0407cf30040ad43400533b9401182140401f5940040a46e0044ca34201a3848022984f1004502c101b5c54203511d0016310a002b939001097248008597b1005f557008651a0004b9880400378a0106026a100b58520054265040227c4004243f8080fcc9a201a9e9800af5f608007854002f364c2014777c40222d88043f4dd008623c81005f580020203c04046ace1008538a1004c9ec013341184041dea10037342f2f2923221f191514100c09050200
                  else
                    0x2ec838012b8020044dca8101e90d000b59d480134aab0804df58005d5368401c155804250f440042a14010851b801387518081e1ea004764ca009e9e9000bc7ed0010fbd8008ca36e100f5624203c1b7804242d8080a215801121e9420208c404071087008ac5d2005447ac0115afc8041136700212174009094840088f9d0010717b002e56aa005bc2bc00b0aa3808487c600830d760042a36000835560407eb8d100d20dc0092f3f4401b05c801257130022b646004556580084d5b8404982608092bc400431f5c0126f068011fec804036332f2a28272422201d1a17140d050200
              else
                if Nat.ble 202 page then
                  if Nat.ble 203 page then
                    0x141a4002f847a0418fe24012fe8b8206df6b10034d1a00569494020d8310040b07500480fe600488774100aa540017b0ab100c8cd6101390ac00bca5f040689df40090cc601182dbc402fe3f0804d26908076656010a9c94008f6bf001176680089ba2410107994009477c8027802c0802a862100491a4022d5840044517f0042b54a009eb87002363368013e8c80087006c009aa1980129feb10041e380082dcf2011fb6940214f0c80414ab80802d2c292724211f1e1b1514110e0b070300
                  else
                    0xfeec40118d17000bf94500266426002c6d2c1015f74c40129758027fdae100f5f08004740c8008d57f80475cc3004df492201970900122fac0012cf9308028018201e3dd000832c200173e01008571280106f9fc01064e800273b0d1007119a0087395c400b97e802441f1080666860102250840266290013e5b700869b96011aa68c20139db8401e61101033ede011372100081cbb0807cf00002dc44600599ff8011bab3a000433a08096b0600441c2c2035970a00646b5100a66ea1013d3c4101e4b50043be1a2002ca54100457b82003dc701006a42002f0268005b7f940094a5e840136f00083c3a3531302b2925211e1b1715100e0400
                else
                  if Nat.ble 201 page then
                    0x57cd20808e7e40047514c008c8880010d823004d7fa80050e9fc011d40c00110d53040df2a8201586c50010ae79000dfa3080109fa0116e709001c09780265190002afc2e00955e3400a2b4700128e720204718c011b466c00a6d9d002264980402ecd001147d8401106fd8805fe21002a14920106adf8013ea5780434dfc00228caa10118d40020fee8002175ee0802de6a00828c38013dc3300170be7400de4ac009b8c4c00b5ab40205c94a00452edc00968210202b64800439e260046eebc005cb2e0012d917001576ce0089c570100712802005c04820492cc0028c5a2008b05804010ff78101938a0083d3938342f2d2c2723211e1b160f0b0500
                  else
                    0x3d958004509f30804b1a82011c874401f30800136cf200459954041b3abc4023ba18010a99f002d82a000517778800b70c040043ab100fb4b4005c679c08072080015fd50008929d0010a13d880380af0011ac5300822c180095c0ac04156180012a6c8004fc1bc008822544004c3e20071092004dc154800f00102012a7484022259008f84ac10191b30402a33d0044981808004a54011c004820285f3004492e610073804008c7c9c20103e2840199ba00232166008101a4402931e080510e500261de02007a5380108394002726e900867a8e100ba2d0400e1cb80403bd71003a373331302c292623201d1816130a0500
            else
              if Nat.ble 196 page then
                if Nat.ble 198 page then
                  if Nat.ble 199 page then
                    0x10681c0239eb288070967002d36a401128a3d0012c6784012a440802505c005d359c0117b868016a374100a0648010feab0021b2db04022095008ebe22005240f4201c00d80174501004cac840050c7d00097b798801a6f4100abbb6004f7b18022e0cc0405b3fd01020d16008317f800afc59800b78b6008409441006d62c023ad2a0403d1f108077e16010e7ed40219f938020b0a900208edc009cefe800a47e38022bb31002b4b70005256cc02232378801f13f08038dd8200521740103fb980206f8b008ead5000544795001e62e8023c2b700837362f2d282520201e1a16110f0c040200
                  else
                    0x5a26d080505e2201da098023591488066afd0808df800110c3680208576804021d3008fb0d220153e98011aecf880604ba002753a21016395c020b0308010bbfc008108f8009e114c0238544804695be002b205a0051a80c02171bf8801488600402f500094927440133c8100221cb0202f074101de2a8402468f8803490b08039ffe100641680041c9e80178eac100ed8c60112f88c0219f3608011f37002e857e005cd6c8203fdde08075081008a21ec0092dcf404249820401ffca008b412e10154390102968ca00296c30082e790201eb021003bd1a8026905500411b86101c1d1000a8027200257261003d3b343232312f2b231f1914120c070300
                else
                  if Nat.ble 197 page then
                    0x3b1130803d3e91003ea842000d854013d11580173ace002c521c1016c9942029b3d0012203402026b240091a80820345028404bca508035c0602068100403af3404075612002a1eac2011ba3c00964bb0011a06a0041bbd4008a484840142f08041dd1c080c39b0101457dc200506a8047bad8040e9e9200495bd010069bc00427c91004278a6041f98380238f6804040f410087409e200b2c7420201af0023cd780023be5001042c2d000645380408aec080f4dbe005ac64c40105328401fd9e00226ba0101b9db000b5c7200466cbc00477e64008a28a420056e988067f8e008bd30400576c7440269ec8081805a00801e140059683000a53648800b4f6080423e3736322b2825211f1a140f09030100
                  else
                    0x7fe28008cfcba100647700800fbc0017e779004d66fe009005dc2015b9a00104de3010f5f72101a5b5400a3ec700147a2d10467f9a010b0e60010573c880088e4002089ce0054f4a80423e408024225f040cf592009094840091ea10027d93c002dde2400863604008bc0000471e6c002c79ca201483d04001efb002003fd001b0c520053beb8021714088012935100f4d320047ef1c008a17b00106dd31000642c100bc5a40214d2e8800df8b40055c3c1008a600008546b001679fb0027cdde01040d4840005850015f281008b2dfe00537dd001211aa8020dff00028b07e01096a6c0081f4e8802d729001c999c010faad408183b8802088aa002413d382f2c2925201c1714110d08050400
              else
                if Nat.ble 194 page then
                  if Nat.ble 195 page then
                    0x1efb4c008c6c98016dbe3002c975e011707e800aa31180248e390048bf8e005033fc02126c180422d6440028c0c0217739000a3bc60044093000434fa20118c5a0202643c8047a57d080d2ad40057218420279740081da1700211a5c010c074c04127410045fa89100323bc009f492800b36130803cc611003c53200855650008702c80267c7c002a792a0092b1b0022285b0044073100254aa00090c8e4040eebc80115cb90402aeba004c27901001be7001045c600281c08008acff0200a1880046349e004c627201141298020ab410401389000237352e2b27251f1d1b17150f0b09080500
                  else
                    0x1a3e28012f9cc0015c27400270746201df67000b945f840085f200802ce0201eb9a002310320024a886100427641006d4fc4006ada0406e8c30808d24600491d8c203e49d0402bfbe008379a0400472bc013aa450805f16700258f320103e758011b86e88025f700806dbce200abaf000875fb10069d7e080b1e4c00449850013bd8b0026a138080c93660047d76100098ac88005c56002d2b40009366008009fcc8016dd32004cdcda008e9e280217ef400178f870028b306005effc0011cea020033abb002087401014017d0018e8a001064b500437332f2926221e1c191615100d09070300
                else
                  if Nat.ble 193 page then
                    0x1df688009d6868012444d00242108201bcaa0401864e820606610209dd28200b7aec00844f88020174e008d6934021aa30c00b2eb004014cf80801205e009f896c013b0a80804cc2008007a620058da8c012807e00117e01008c63ae008ecfc8021cfaa004548ee008762be00876c9c010b1a50800e1cc008a199610091ccc202c7d08801ce18008dfdac005a2874201b70280230fdb1004da1000487f4c080827180139462100e2e040058969420308708025a92c004b2652005261e020202c1840728361006295c00878d10103a88d0016027108088ef8100e8c7402067fd00206d4e0083b3735302c2b2724211c1a181110090600
                  else
                    0x1e3870403a45a8017090b040c4a0840183ed800afc66002186a41001ce38005fc0fc0124bfd8807f1a8002e054000574330022ace1801491150026790010093500041f5c1040272c4002bb05c008feba040097f9000e93b608098be201114330021eca204019c8f004e8cd200536f9c400e7af0401c6230809e59a201197d0021d1458022d5150804ceae040362e400a34358401ba021001a778011c5a100138adf80148aee0021970a005c0da400acf0900451db50047c9ec200c764c0095fe00041b34b1000c956010f638c401cb33040383e2080464fc201d752c0136c50804626ae1009faa810095354083cf2204057849020302e6009a15dc009e92308002cb3004433b3932302d28241e1b170f0f0b060300
      else
        if Nat.ble 160 page then
          if Nat.ble 176 page then
            if Nat.ble 184 page then
              if Nat.ble 188 page then
                if Nat.ble 190 page then
                  if Nat.ble 191 page then
                    0x4672e0027cb24200d050c00941408400f8be00239e6600981608009d52280430e4c100cf2dc0057a4880128f428403213710040e5c100550e004392bf0015d7f4008ad91e080a1148010c285880477be0020c588040139c000ba5560046c38d0804e96e2007a0cc00b4bd200254c680809e704004a779c2032cab0044b9a70043a1b21000badc0094a6700425d21008055040412e3f00225729a0020e574001abc01005b314009c64d8012eff8002c7f560094d2640226d34801193d70022e9840102aab0010fc208101487f08035302f2c2a26211e1a16120f0b0a080200
                  else
                    0x1a6d108028b9540031c6c201cdbac00a114e04003dc2100057fa0047c3c4008f02f84000659002eadc00117b1e4202994d00141f5e0022e57c1018458801243960802c5ba0084b850011a737c402051f002308df080c97bc00581340022d5498023f978002138a810009d8800abaa900202ac1004c315a200aac28008233600100038008f1bbe0081cd900105f6d0022247d00426231f1c181713100a0808080604020100
                else
                  if Nat.ble 189 page then
                    0x244c58041da9b0021f1bc011ca4ac00b8b340403a2250085acc20082b9a040369068024f1170089d9d2008c3918009201f840050ad080d4c42100e67cc0205bf7002794520805c03a0048e46c0102b2ca005f1f010073d08004c6698080b9c0840798eb080c26640055c6004006ac600154fe60045b4c800817d640235bfe0406b4f50206357a10099ed840117a5a001dc37080e4b7e010fd35c401ecad0022dfb40203538800582fe0022ce928803bc68002dff98201390d800b64ce8045d4ce040ba4221004219c203a0128400b5d600404ab20047eae0008caa18800ab560023a37322c2925211d1a140f0d0c0a060300
                  else
                    0x79ba9004d9d5c801a39e400b422f8015e98940020368201424a80200fec0046d6ec004a7f02040fffe00100e3d0405fba2002afe5420159b9c022462f0043d9360807616e101fa9a800914c08011c779100daa660093519001038898027fa66004c5044201447d4201e0d48802e8be08030b6a00431d4c01040f68807310000261766021539a010234128104653d0085a4ca0088a520013a71904061e1a008885fa200cf63c00896ae8010c01f020b55e0200f2534009d6d38042573c008ebec8009aaca800b44800021dd8d100392d61006c46c0835a1600149725004288ce01025bd4402934c1004c1280043a27e2006a45c4001a098023c879100413b39352f2c2c29211f1a14100a060100
              else
                if Nat.ble 186 page then
                  if Nat.ble 187 page then
                    0x1e8bd0402eb27008f88d001156de000a29848022ce5d002522ea0046b6c8013c04b00453dce002d262610116a30200bde98017e9fb002ac6f6004d210808088a088003fd100205cf20090838000ad03f00154a4f080634fe0055160c022481300146d2d08029d0400494bdc00905468010cf6b00479f84100a92f000911e58801daaa02036d82200690f42014f0f8801caa00082f9141005c7202037baa01044cbc00152c4c011a246020201c1040050fa002f7906005ac53c02226758040984508032302a2825251f1e1b17140e0b0a070400
                  else
                    0x19871400afd0e0404a41f008828aa080cc0f0203a5270014862d100755ca008ba7a8200d7f000109fa6004d0f460096d4a001241a50803ed581005332c800222dc012ea29801439d00806fcfc1008615802090948020ee08002e6e24010c6718200e5600401a617020223ca0043e59c0106f920040167c100ebc68200f34ec011f69c00237f57008293fa008fe1d0800b873080375ae00264586100c6188200b8558403bf0701031bdc0059fa80021fd2480129798100c50540113fa74102753280840712008332e2c28221c1714120f0e0d0907070400
                else
                  if Nat.ble 185 page then
                    0x167bbc010d31a800f611f010c2602401274c02021ffd8405d8840086f6d82003aa34402301e0023eac700272322004394940101d9108041966004782d2020fe2682010c8480174cad04087edc004b5690010f4f20021919e0800399c201e3338011bd400043266000278696020ed4d42027cdb0013b0f508034f120041cc6420368a8080614a5004affb01013a610008f1940202a13f004d00f80055e1f0021ffce080774dd008d76922019dfb0082e71f0015b71d08086e9600891374043a52600477b7008033312d2a2523211b1816120d0c09020100
                  else
                    0x56e22100a79221013dfc44006b7408006082002024740059315c00ad32c80247dbf0081f70c005fa784401afd98406ceed10076b6e004ab1b040301300807e9da08077ebe00821f08202b77800244b280800671e0098991c1028f748044637200877d1e10075e5c008518a880458d608058d941008fb18400a8ef0010c920004076b40052a0a4201eb448403c7bb0086cfa200487f30021eed400437bde0081fd5610013b4020204118042ea0600255a3600478765000d1e5010453030405a42c200225d8402cecb0023eede002699ae1001859c022f74a8105cb730048dfb6100ec590010cc710041126c0801d646005951c82024844802168d7200413b373532312e2b251f1a16110e0a0300
            else
              if Nat.ble 180 page then
                if Nat.ble 182 page then
                  if Nat.ble 183 page then
                    0x3f1dc801542690027a2ae0043477c200202180200992002e37a80110311000981fc8011ff110803b956101fc694402777280143bc20084bd0e200e2a4c01029ad8206866a004218da00429b90120fb158017b233200c2f420088cda4013b87a84056def0802ab840098e0c8012f5e500472c95080a899c1008cccc0095c9380119c4d1001b48c00537068400cd0c80101768080fe02c005a9d080133b63010570ae004e307010100a6400969ee8011b7f41002f0080098efa400ab0b700127e90004322f2c2723211e1d1a1715120f0c080300
                  else
                    0x3b00a804649f70020c1240053476c022444c801196ea020326920055ee8800815da88078db6004aab5c004e8b982012bf788076a41004e086e00560cc0202b738001540df400847f880100a80010d578001026e5002a78440053e2bc00a1cc50201be9200225bbc0097b0504015d168802b5f7002217ee0100f26c023fd1280248b650087d35e081b6ba42034acf004700cb100b6ca0100eee40203dd6100148da80047c722011c6504009c2170010966708087d340086c0540209cdd80219b2e0088e962008e437c40161d904075932002d7be800486424020b484880156f60803a3733312d241f1a1715120f0c09080500
                else
                  if Nat.ble 181 page then
                    0x3823c40117c20023ce8c002244e0101c48a400b5e4980147e270044d3bc004024e4021f0ab8802f5e200853bb60082bccc0802630004034ae100cf996009c0fb000b3dd78404404b004387580405bc28008b1e78800b58200211e12009f78dc00b9745002285530800a6f42015229000a2f2d820362a9004695b60107ebc8200779300272bdc080aaf721006c84c022c44e808465550087b92a10099668100b83c040079b4004da8ea0116e990012426c00212e8b004bb54c0811e09c01201da00104a3c004333332312f2a262423201b17110e080400
                  else
                    0xdba180038d6b400a77b78804e07e100b99b42014cd788028c7e880135074000e7a0005d27a900316068025cd3f200568a82002ec70010544f880792d5020dc63000576fa0011b4db8802bbee0023917c00514778012cb121003615308031f3220043b7800a241a0804ac050020e4c4008cea60013e5f70803fdd808049676100834cc80025b1004366851000355210098b4800908f3001428cf4002b9760021ab100080d3e84038c3f008962800091c968009711984024fed080e8c6a2019638c08217610043656400234302b251f1e1a191716110f0d09080400
              else
                if Nat.ble 178 page then
                  if Nat.ble 179 page then
                    0x31b2e002562130048fe52004ba6640114550880184790080ce66005f057400b54d9880574ec0208e6e801025b980081cfe8027de7e002c102e0056d524012bfb608015c62100f048201105a54201319408013396002d6d420103e11000a58f48027dd39080d3e9a400f01c80103c820014a97c0045f4b0008b9bdc020e44b00137f2700418efc0082f7600132ccf801606c000265fa2080b18c8200318181074ac0100dfb44200abfec0206d5c001485bb00486992008e43e8800bccc80204576002fdad68002def040393b888035af710022a460116dc18008c24d0011361d0023a332d29282422211d1916110d08060300
                  else
                    0x7c6bb080f8ba0009ec2e4402883602037dc81005690400496cf8011887da00061ca0085e7120052ab80011f2178012f0100020f35e101c9d60102a0a400230cb700836dd00046baf42001f0d002629180802302200945374010fffb8401502e080b7ed20050a48c0100bc584079aae004dd0a640103e38020678104000081080a1e14100c7cf0020edfa0011de4700231ddc201551cc022865a0044153d0804ce441007ff5c010f5b20801502c0022d292624231f1c191714110e0c09070000
                else
                  if Nat.ble 177 page then
                    0x267fc0404807500436e64100aa6c800808638014aee91006e44a008c32980217634200415f5080485ec040502f8011c3208021b63f004956b2200fcf580095c9080474a6d0083f2040041217000b5c000025ff480083265000858f044037f6f801313df0086075610038588010231d0023697e2001b1660111d6ac400037ca007ff40080e1f26801400c4008683b00474b99008e8082101b8378011e7190013963b0085f8642003775800bd93300115c9a0082e2b292522201d1a1611110f0d0a090200
                  else
                    0x23f7b08001444080fb0300809c3ec40381b280259f360047dda820026c9c201746d8010860a0028c4c000422f70021ee8fa00745aa00892c2a008f4040200596d8400515e008c63c21016a484020b3df802136940280cef8201877f400abe9100200fca001d365c0118a2f800ad67c802557290089ba38800591941007b6408024fba00891a0a080fe3ec008564d80170d52002c836e00984fb800ab5e00802ce040204c47e10023768022da7484050c801009ff56100a80980101ae08027a558080f02460119294800a1bf0801185670043634322e2c2a29241f1c1514110f0a0500
          else
            if Nat.ble 168 page then
              if Nat.ble 172 page then
                if Nat.ble 174 page then
                  if Nat.ble 175 page then
                    0x136bec801af4b80130cb500836b96081faa10203c13180264f8608061a380045ff9c012ba6c040488580048bada10116ee0400cdaf80245f0c0044e4aa005ddd3000af0160021969a080c322a0083ff1c013cb6880154cbb0809a540002d06f80095640801579f50028ca5a00518de8009df9d040300c70042c2940080b92c00a01fb8046cfd4002c92d4200d036040179e080154df34003c536100d32a0008e5620020efaa0042b27221d1b18171611100a090503030200
                  else
                    0x6d784020cd4f2008e0158010d27c0015eae800477ecc01032650009cf8c8402f78f0803edac0047c8f80103cd280279ed100217ac60113cb088023b608406a0a200806418201d4f9d00397a680162f41040acdb8100c497020094dd8801a72b00426b2c011acd180130c9a8105633408083dd2200596d0400702e002593ef0020e382004879b0010b797004428ed002712c2008510e080090ce08009d1d08006fb00050937808078e888069c2000899808008cb9dc043ce4d88065709004b775e00561aa002149978041145610035312e292725231d1b1513110b09060300
                else
                  if Nat.ble 173 page then
                    0x3fa4a88037254080497d6101a233c40237a300421a64100f14a64013c3c40109b5d001341a900463148101e7760012d16700159a48080afb7a008ee33c401a62808022df400294424010999f00107b7984003da1100a684c00535814009fc9c8807d4f0020bc5ba2011019c400887a0800640e00821c080097074c012dca104057b0e080921b8801bc2f420321b30402a0c80043a98e1012ea5c20162b388012aaa0028ce4e0047100d003ca938015f0470802d89e2004486500380cf0014daa0002322f2c2927201c191714130f0b08060200
                  else
                    0x2a3f40084b8e420089b50017a3ec002c0a7a009c84080114ccd8405f125004ad10a01014134080cf4980103a75080d79201018c1d000acf0904026a780048bbc200491d9c00afed204013d47100e730001191d74202c42f8403bc1f0043ae06004623282005edd8015217a01035d38101681b420283b28044b55c0087ddfe011df8782038b9d0804e9220047d376004653ac2005493880473c6080437fc80019bd8401a848001155c60022c2927252220201c1a18110f0b05030200
              else
                if Nat.ble 170 page then
                  if Nat.ble 171 page then
                    0x34491040242c4021c343c082da9c84029c0600449b840040623c018014c0047604e400953e8010ec830021258f80220f350405ea9e200169c9002deb40203fd4208044b82010703282008f2e80141ba7002765c2100e1330401702c8020b437004f92ec201c0a5880358a788045a9b004174c0009eec54402964c801342f3002468bc101f993840211d6010186a4080140200218991c02229f7801239e800430ed600457834203b60b880497f6080e979e011ac1e8012dc890025337a4006282201077c841004d1000402930002ffe781003f0480237df30013fd6410071624100d46742011ee308012be30023d3b35302e2924201f1b17121008070600
                  else
                    0x2a2c10807b1dd080dcb5c201794e4011e11780419ab3002d16540098f320202fa7d0044efa10028b7fe011cdfc4203278480214d4600420158101fb68c01297e1001526b5008621f0100518a004381480405cd72008a2e020092a16c01087cb8047ebe0010a180e0085c8a0400947b801404d8008b9312005a8620402924e8802b3730801a63e200313b8203cd56008491550800710e2018839c02287b30203c52208029d38004090a001393768023ac9d0025b81e201fa2b800b7c5a0046b3b4400382320041cbf40082c1c0010021b0803635302f2b27221d191817120f0a070200
                else
                  if Nat.ble 169 page then
                    0x6d5362000d25e01010c042012de1001073a310010ce020009cd4013f995040562844008512e0111074000800a004072c3f0803d3a6101c9614009a4d500227d53002c9fd8400be6f8008eb5401010d4d08020e0a201ab4c4041dd6f00176b13004bf1922017ab782026bcf8044658210025b9020117974401e5e98012d50d00809f0e1018f1e8200e2ec80103428002ff5a4009a63a4401fdbe080357301004f24601037634021c3f800167374002a229a008c364c008dde300217c45004312e2c2a272523201b19130f0c06050300
                  else
                    0x36f4d8023f6dd080f40dc1018389d002b28980228437100f31da0037a998201beec8011106b002dc9e8008f1128203665b01059a98100773e8100d5a9020180d30801faff0012efe00102a70800a7ac60404993e10087308400a057800bb210802559be10071544008dcf80081a4b088020e0800259bd004095b5c008ecd8880107bd004dadc8009ab71c00a4e8b0024120a00863660200bd4f400bb6d08024cc190027ea8a020222b4041c1d3200348c30025264e0089e8d820061d380203e10004d47aa0810c8b8200cfd00041914b1002f118101d2f9c00a2cc700140d0800265d88008b09d800916000040f0880203e3c383434322a2826201e1c16120c0700
            else
              if Nat.ble 164 page then
                if Nat.ble 166 page then
                  if Nat.ble 167 page then
                    0x673f81007513400825f288073c76100cae9a100bcb18200919f20037b83008ec41c8018563c00aa68281037f4b080694c40409bea800b961a00469219004bad1a008c6ad40088c158020af890026d20c200d18c0403bb0184076c90002c772a0094a35c022547c802313bc080efb62011df3040236aa90806b1a2100777b020068fc400b05e080148bfb0804c8280042ba204004dd288046eb100889b520108b3a80809baa0016667600443e8400532bd4401ce6184028937008302d29292822221c1a1514120e09050300
                  else
                    0x3ec610021e58f010ea068101c037c01247d68012b7ac08001a3400541eb8202472a8023763d0026e010010a3d1c042d95184020eed20038e764006d6e00438ff10026a9d5080b888e1011dca00122cc300240140002497b01008cbf0013e52180231f111004952e005a8ee0402aac5804250d60080153e005c3ca008336eb84054b2d10011ea80101c604203420184043b932001757c004288484004a8c80163a2a002bf20a08155b5400a6f658013e01f10063efc1019d4d8102b4f98404e41d0085af5a008750e4803d3eb0406d5e00049adbc0413a3e40087ead80173d66100a180e010c6878401849b002221330203e3c37322e2623231f1a15140f0a070500
                else
                  if Nat.ble 165 page then
                    0xf04340053648400aad3700148e39004294c400423214013a4b7002438f21007b340008a87344013e5e0027c9a4100b4af808153194203b1692007d38408068c0210090c50400d6e882003855008fdca6101e8ab8403920c802464f11005e9f6008c0cb0080d6ff0023dee70086d05a101f5d84403b07d8026f0390803273020063234022202504043c180105eb32200a922401337068403cc900086fd4e01014318013f542801427dc00470a18005d61840221ff200232d550025f412020b9a6c008c41f200025bf00834322e292625201c1b1917120e0b0a0700
                  else
                    0xdae08021519f8041c9370041546a008fa99e005d249800a785888046473200f12621014be4c012604088025edb1005b7be2009837c008e6e9080188a10101ba100101e5bc012296300435d4900466ffc0106b8b001082a400877d9e010bd1441010d8c4200d6850047a43f080caecc0052b86000a3cd28041e4c900422eb220184728011c5b90010abbe0029e656004c1c9c040ecd1880184e00102a84c201a1f8800aef93802426c90087524e004e6400200ff3c08079e93008a81f0004b601001364c90014fcd2002453681000f51d003bd42010674d7080b7d4a4012139400a12bd080315b71004c1a800593f08022de478085915f002d8b32010f244c201a37780408657010f78a81019531c01236928023ae011004844403c36312d27241f1916120b080400
              else
                if Nat.ble 162 page then
                  if Nat.ble 163 page then
                    0x7a28a004ee3c4100bd41c008fc348401a0fc0040abc8401ca41400b82a4004535f70026edc82004bd3802088aa81003ab700246530005eaa2820381d600878b99008bfe560052ba1402208580013ae1d00462bce0406b3bc403c7b880461312004acdf01012906040152d6900250cf01042b7220063b24022d375810506ea080681b40049119020111c88015dc00004b0558080dcf28010fc080027796e010d327a010613b8202a8ca8082713800408e900085320801090070806d975100a69c2009477fc00a5b6f8204ed42080352f2827251e1613110d0b0a0705020100
                  else
                    0x277528083fb700206f098008a5aa020023ec00142d58004742d0004a679c0831af28021abcb080f82ea4001d00000b86380044694f0044e3ae1008416800879980016dcba0088baea02061c9000806678107549c080e8462005c23e0012600a0024654d0028c4a2101fe9d010356ec00218c4a2000a2300042fc54013a8c5801478a1002898860102a16c00b12160015913b0046a3a4008b45dc20023340043d5f210043ffe10082a1c020418a80101081080bce720055ee340122b150803cb710043b070008492ac0405ec70027d644002e96502015191840134e88021c2e5080eeaf8101a1eec2027fec8011a33a08016b9c00414f908038e9b08068266004a56de005444ec0220af788025d601004b35a2008dc7c008fa07002181a00024a4542403e39352f2b2a26211c15100a00
                else
                  if Nat.ble 161 page then
                    0x14715820220b30042dfb1080bd5360108fe5800a9a408044dd5700460a0a0048a118023c2e988077d78008517b60040fe98402a3ef80420a40004e02ac005107680104eb08040722c002ef9180819bd6c00aad938404640d100853082006d020400b96f0807ff2d0804dadc0101964c00804ec8042984c08018384005ead040130ef008033df5002315040084ca6d002d8a78204a0560088fe48008be784022bfad002437db0089face004eba8c021351780436833008afbf420110528400e94280213fea08033302e2a2624201915130e0a0a08050400
                  else
                    0x73cc908027d42009f9348402516c880325c8004619740059b69c00b32890022f9270020b6a80034d1e84022c198403362f0802e400201b7c29001e2308042caf208012bb6101e274440145de00471b850046031810089f5c203715a0026aedc0045da4e041d58c401302c99004ee1e002609440045fab4013971d8012aac90082f8ae10163b90009e44a0801a2340020a034010053f8203f10510079d88008d7174011206f402288a50043adf3100fc3d4011794f4012b266804334b310001776003e3f8820282f680436c0d0025559e004a5c6c020f81c0401c8c40023937332f2c2b2725221f1a17120e0c0700
        else
          if Nat.ble 144 page then
            if Nat.ble 152 page then
              if Nat.ble 156 page then
                if Nat.ble 158 page then
                  if Nat.ble 159 page then
                    0x4647d0804d2b010091ce4008d9fc001457b30028816a0101d02400800c98407713c0026899a201a4414200db900800e6fd080ac202010a20e8020ea498041286108023a20005442bc2027eef001335e9010ff088009bc5e80123b878403d577100bb112200d770800955a404011c48100f4638009c3300012106300236611004522f00406ba7820334f404047e7400459374201a6c70202edea080113e00041cd8c004232d8009c01604067e0a100c15c2200d1e980098a3b84022937080dbf0c004d1d70013a565802061ba080f5ddc101c7cd800b3f2f001080c80083935312f2c2724201c16130e0d08060400
                  else
                    0x3a0b00404fc78002934d81002fb08009671c002678f50048194a005dade00136b6c08056f4c00270b84004d13b40098e490042fefb4004314c005702ac00a2f6108020040004209a8101e32f8402f6f60015ce0c002caf300049baa401081ba8010e342008ef186101521bc005709c002217960049d594101e8da80138eb384047a4600455a84008a8b90008b8748047bff7020e53f401175fd000a9e858044e6c300486fae00894d3c0114c2c00259d630026e9420404d1f02002a1d0017aab5004f1d00100e6390021630488017bfe0043632312f2723201c191817110e0a090500
                else
                  if Nat.ble 157 page then
                    0x1d196c20258ea00234c9a0083210c0115aab0011c9be00403f98100f0f4c10174f2c402be038023034b100376581005b298012d375040417db002679660084e7b402058b3080398e50807fc56010fd77840115db0011c6bb0022ef36801d70c800aa77b80246c04002020fa20116b84401ad788802ae9e0024e40e2005e1040122fdb8010d86f080c8504004cf700021054e88020736002e858a041acf7000a495f0404297a00478e84008ae2a001158318047d7de080c393c200020640221b42004417ed08056616100a0a34200cde584001cd60083733302e2a25241f1b1614101009060000
                  else
                    0x1cb838009baf1a00328030085c8960084cda080015eb80459453100d031c009844ac201e54c801228b00042f90600426f58201bb088026fb36080cd95800994bb8009dbe60017b2970028f758004ff848009ed3f00101b340808e5a2100b28a040099358026dfa7008d6f7c1016d26c08271ad0402b52b200383840098d110012ed4980154bfd0806fb5c00968459000e4068807cb1920080a30020b5b1000ba9d90106cc4e008baaae0108405c010d3a58401a2890802f29282222211d1c1b1815120f0b090600
              else
                if Nat.ble 154 page then
                  if Nat.ble 155 page then
                    0x63ba70208eb2e011166e0021845984013b3f0041187a4000fd884036a100807dd58008d28ba0057c7c4400c6b61007df9b00266e30010bdaf0008ce540014a1c30028b1a40109aa5c0130f22801475000024f17e01064338400b7450014592f004482c00104f88801328b7040364a5002698be02030f1c4038e7a804291bd004501f0011c0cb800a6f778014193700423cfe1001aa702003ef300100d5c004aee5a20014bb400bb82c04065f77008afcc01010df640811d5b004042db008312a292825211e1916120f0a0807070600
                  else
                    0x3c00300842555010846e40809c0090000c6140079fde004ca0ba008b83b8011233c840041164004f3f61008bb29002e62084060d7110038b10004484a8013aa768015802610072998008276ac0231c1b8403d61d0045cee60044354c203283980261a140045d54e01074eec0106a4a8012e0361005a74c0090bf98023ce680105164a002117ec005a237000ab8b2840322390041fcbe004f121c2015b080405636f004ddbbe101608d00415ec18800de2e0022e292422211e1a16110f0e0b0705040100
                else
                  if Nat.ble 153 page then
                    0x1f0ff80132535002b73b220076f8c00ab98300855838002388b6200130b4013384d00161380010796ca00814204022fbf58804efcd0402e9dc0105c9040082059802442dc0044e3f22008efcc080b65e8400c3dc080013ee021d60f80121d0a8400d9210040f6ac009f234808282078014ec591007f1be200fbf44010b77b8100c07b00214cea201f213401311bf8805a1fb08038b54009aedd00829f3a8023c23700145b940080397001372e60043bb2d100611b202094f5c2010c860025c8bc008421be0405f0c820008248026aef3008cdc921014e5b8401dc680022072c004326fa009b55b000a13850011de300023e3c3a36322f2d2723201b17120d090300
                  else
                    0x2dca084019880008dff7800961adc02140480806920800298678008ad4501013ad800420de1004303160097dca402283748024598c008354fa004276e8023c43488047d7600484546100552d8020421e801728e8400c093a011501782013d45040510040809c79a0092092c201ff9100162b76080c28c00080644c083ffb3002775e9002e9820005c3964010f1340013137e002390e8010cc60c203ff5d0044c9d500870cf2004afe2402016850807ca7b008edd601013aba4009e0d700137ab31002616a1004bf50203d98d00429b2b100fa260100affcc100c14e004083260083a38352f2a25211d1a151313120d060400
            else
              if Nat.ble 148 page then
                if Nat.ble 150 page then
                  if Nat.ble 151 page then
                    0x7d7c7020ef896005ce9084032d5a08021958100f2004201d532020365e480435adb0025f04a0056b43c00878138046e134002beb86008e58f0021caa60042e5b5080ee4b802157d000127492804387e700463b9e20068f64013108c00260ec71008b00e004f1dc4009d45f04013f8a2001fa9e0038fa582022be11003c9dc080c9c422011d964201e72a802112eb080836b82009620c0430d5d8015a25f0087e9d4100a5ab82037ba5004422cc002dfdb020123c3c00a3a9e8023e4e800201c321019282c00b01ca0045f6b9080a92b6101464b40124cc18013a8e10047021a0805ef0c01184dd802035350043d3d3a3833312c261f1c181612100b0200
                  else
                    0x73b320207162a008cfb8c0217be30402055b002f536800985adc00a88440804464510043e60081e3938203a4fca0074849002d38b810174cb0010f3bb810120ba080215d0010085c801293c88081d6aa004dfbfc00370e380226a4e10044953100e137210115374202adb1804537980805fc4e0088f688013ae8f020521180028df1e100662c0100c72f0016f17d100d8f440218a2a0401186600268594004c7a58200fc7dc4015b01040209f5004401b01004b2ec01076c680206407004086d00057d5d0009deb78100818f002e6538008f65a4403b18e8804a430080fed0210143c50201a0a70013143b1003d38332a2824221e1915140b0806050400
                else
                  if Nat.ble 149 page then
                    0x82c3c1009b55c013e54c0021d845002d8986800ee030009c8b48401a43f100081a6200c1004010bc828800bcdc0401173a1001eb60203980d8806c615080d35360059a93404274f184026e620802024e2001a114023aded8405a813080a3d8c10058950012574c010404241000752a004f9938201487c04027d9f10000a76201c41882033b3e8405d3b81005623e0102b5c8202a8238027fedc400e7d0a101039d001151608014ce6108093530100f618c011e42608024312001302f2e2c2726221e1a16130f0a09050200
                  else
                    0x26c5b1007cbf200886798203ed268807597f002032421010a4bc02210de002114a90081b940005ff2c8401a7b388022aae004f7e50101024a4202042780478e9c004bedb201143ff40124b94810299d40080bca80100da2810207110043109d100cd71a0093b11400986960021d92b2000469a041e5c3c02395bd8107c966004ba758008ab1a8012dcf58013530b100502cc201655d00114d988020e964002ec1e82014f4f000a07909007c9a50806ddca00404714802baf58104591102031302e2b2724211a1813110e0b08050200
              else
                if Nat.ble 146 page then
                  if Nat.ble 147 page then
                    0x3887e8806f2d0004cff260051ef5c201e85a0011c49d0022d14c00418094010165900121b2101012bee005e5bc000a42718082f2f200803c7210141d1801124290012193a008227a6010276c8023eca28026b5a1008965481004ce2801210900804122f100568a402161174202b13d81052b7a002a3828100cac204012751840479101008c35a0102998c012fa6100257c1e1001adc4100250ac022a2bc00135b1d10000da0005fda4420295400024ea030083771e0058f9a42025aa680137bfc08015cf60050f758008320f00277691004eda1a081296c4021a63b00134aaa0081b0d6100a330c010ebbf8800223d0803e35332f2a26231d1d1a16130f0b090300
                  else
                    0x1c1fa401322ed0406042200427fcc101bb370043051c00244d9700433de810034e40008615a00162e9e00297a5810186ed44030644880437600027d1b00080c51c012bc2c04044ee40807d5e8800cf7a00219ed41007c7f100889db0008a170400b219c802407a508077216008bbf50010c2e30047c235080a9f20004e35a0021563c8026e5620806c17600864068020c79500468e7e002b7a2c1015381802125c100120c71008cee9c200efbb4201491d840252422003c0860085520c02041c40046c6dd002377cc004ea60c010566480403657008fa4c0101e7bf800aa196801080cd0803b3735312f2a25221d1915100d09070400
                else
                  if Nat.ble 145 page then
                    0x39ce80026b9bf080af62e101f51e4012e6af00223cb0001268b80059627c201ec3c0013705a200ee928101ad1b80133a9f8025e3fc080a03e6200aeed4009537c8010c288002ec596005b408001251f10022d4b10044d356010697688028c871003c00b0805288a010445b8200615c002591de08096e08008783884003ddd0027681a004e7c060097c6fc0085cb80801291b00424960010f0a18008764c04078b010027609400453448023a1482005b7cb0029896600915d8400a12611001d81b002131ea00554e64201b9f3802312de004f00102018eb48020b64004078055080b04f20095a5284029edf0804182e0203e3b37342c26211d19171512110b080500
                  else
                    0x3ae3200468acf008afd2a0817cea0010a5a704055613004a1f5c0412656c01377c70046dfdb0025ac7401034a90200533000109e17008ad10a01014d7800afc0b0804fc84002f45140050f000020397108034fc50023293c4004b98c02078da8400e36208012dde009dfcc0013c6108025ec2200893ac8021bd4080115d5d8085dde6100898ac020f28a820179d88011e7be10000ca80058b9f040175510012091e0022a272522221c1a1815100f0e0b09030200
          else
            if Nat.ble 136 page then
              if Nat.ble 140 page then
                if Nat.ble 142 page then
                  if Nat.ble 143 page then
                    0x76152010eaca60115f76c01283880024d4cd010a808210036a95003ec9b8025295e00873a661009a130203ffdb040282d81002680a2002f37c0200c21004697f0004cebb820047a2401084720100b89f00879d7e005b02e8402ebd100171c1708098068004b7d104009d9fa006cbe40088c1ea0107504020283978403d83f0103497e101fd76020266b90022431808019f68009f0e100091d8a0026643f100c265400527e34011f04f0013cf7d1005d840010a27b500059700010553b080b4f7800513c8800915e20041aa5600403d580040c2ec0135278002343940043934322e292423211d1a17131108030200
                  else
                    0x2f52a00278491100d4b0e00484b5c008570700158d6b40045858100526680107c9e0026a12c004d279e10147c54011fa838047d21a00849ae80046888820025350806740c0023fd9620045d848004bb1810073d21000d35c101af3f400aea2f0045308d0026443e00459acc40031dd8017f6fc200ebb4e0116cb4800b822808062a73008c2e7200512c9400a54ad100471da0048c914005d4e3c009b2220010a2f3002361361005998401031d780205636080d07a80091887880014f9804724d7002dd9d81010514c009716b1002479c00823a4820037904012da28080277330023a3935312d29231d1a161310100c090200
                else
                  if Nat.ble 141 page then
                    0x3b4b68026ebb0002cfeac0041e8cc0134b550047ea43100ec1640112bd600092f87880635e3008c09a8101c7f802032c738015f7b72007ba540813ac0804184c28401ea7e080101080100cd58009e5a18407f614008e2af680118de8020ff9c8021515d0042773a0092b51402240ec8083aee40806b308080534100213c6304017f9d008f7a282019eef82026d1d0803af37008aee8a0059464c042c6168022c4781002170e02157f50201417e8084c2a60106a90a010abd880114f0d004036a3100322e2d2927231e1d1712100c0b07050200
                  else
                    0xd9f4100c4b5410104e0401182199004f90d1006184a01045bc0400306180417d52004a41a60088d838020f7ea8023926620017302009ea1f801382a00806aa56008b85f4008a8eac0114edc0800401c002945480088672c013bf9100268202002bd616101356ac0139df68805a5b200262f9c0080d90000804660017b3580046efe4200c26042017f6d8012a4130081cede201eb60c00a153904079e9d002a6bc400936ba000a1c332003ec31100489ec00832d6c083bd64880743ff0048ff840091499c0099bc3810310f6004d9cb400597d08012ff3c880562e0004a94002011692c0213b248802072d0083d3c393534312f282625221d17150e0800
              else
                if Nat.ble 138 page then
                  if Nat.ble 139 page then
                    0x1671ad0023eb6880224b20081fc22004008cc00bfaf28806943500281222200fba8008171c40021bee4100aeb74011349f0401274e80153bd3002483f01001ecc4402d8690086ee3e00400fe201139fcc04220340801a6dd008179cc011b3c1401247be8027725a020d204c0057e2c000a86a60024fc260086b97e10057434201017c0047b52a020a06e22013998c4018fd1a003bcc02006ed02008ad3b8080dcd90020351800205bbc009bf74c80343fb0803b3240801a3c6201f708000b0bec8805d410004332e282522211f1b1912110d0705030100
                  else
                    0x278b40102e10b100fbc1401179edc4025ef28012d89f004165c20403c7dc021ba4310014b9e100aa504005c8f8020284da80208341008acf1a0053a038011d7ed8012ef7808016c242018e51800ab23200452a010029adba0091c6b00222fa3801457260806fdc4800d81a000ae54510058f60400890b80089e368008dffe801745bf100be07a20161a2404146b584075e6a0807eac0100bb12c2013cd500264e430046e74e100d11fc010a8ee08014c470202e2e2c27262423201e1b18120d09080500
                else
                  if Nat.ble 137 page then
                    0x58dcb0049ca722011ece4011d40d90030a131001c4b40055dc7000a6bdd0403b342080500be009f4dec08048b50044c2422006f7980088c624400f4820021dfbc080162a200413ebc00b991988066e4e00246d4208060170013631b00267dc9002c8a08100702c000b38228205bac3100b47c4010cc94c008b1c08010d699002f7a0c201e704400a580c8013064d008d52c22017a918012580b00803eea008a102c200759c4200bffe001106df0082085c10004e0c013b11a00167d540028e91a005e07000139a5d80153fde0029bdfc008b4028008f1d704008ce2004fbc08004defa0401a1320081534f100bf2d010117e701023c720044588f1006b40e040a8fe40111e268021f839004453f3e3b39322e2a24201c16130c080600
                  else
                    0x303880027cf54040949b800a5a390101390c0020fb8c01192558009ef2c80423ac3100eca38008198e000a1bcc00243245004860b8008fcd6020165cd0802c67308056784010200d440154b70021f188002039e00045dbc8023d50e84072c770809eb26400cfa44203a7870402acf810044b86100088a440191a9a001a988004c4088010efb60202b5fb80122a970082524221f1f1c1a15120f0e0a0604030200
            else
              if Nat.ble 132 page then
                if Nat.ble 134 page then
                  if Nat.ble 135 page then
                    0x1e983800bc8ef8805e5c20804a99e004040b800784e300450e470048b924100c693440185ae0801b3ee08028f9a1001e244013b170a007f42b0807abfe0048953c0206a4b00273b61040d653c201938b82027c9f84033c59080435c62003cba0203630300259aac002b2e80200fb4044014c4f80409ecf040e524e0053a260021a0ad8020bc1008085dde0087074800a19768407229e004d6646004bc964020ce690010d92808094fae2011611402183068800f16b008c5cf40056a20c023326384005828080ed1dc009c2220202ef5380123662004373633322a29251e181412110c08060400
                  else
                    0x1e657c00af2a4040543fd02089ec001037f680204340804671fe0027fd40005b1b3840310378015633f00434f3a005aaaa020349b404066988008ca9c210132a840124c9f880454f20807c69a004ebe2c010f2458800f6c500214a8000409ae80215de5001505aa0047c1ac101d1110021bbc08802cc9d00247f2c004391dc00809ff0015b5d2002ea76c0044300c01376b20045dc600087d146005d27d4202e5610045b4e3100af93c200b75280081d4f0024b73f01093924020e4eb0203ddba8403c85508068190010c99f00112bec0041d54f1002b9c010050bf804356cb8027dbea008e7ee8201cf1dc403464e001511850209623e01098be80203a0a20005d8300843433d3b372a292721201e1b15120a0900
                else
                  if Nat.ble 133 page then
                    0x5bb54002907ee009112a4201e98c010460ff08078d42004fa270009bc760022c61f00453934100a2cb420144fa08009cea002c2fca2012ac94022a8fe8012a3d61000d9cc00413364202b3ea0404402508056d201007cdb0020d13c0801705f001da28e2019eb18203065a8023484d1005561a0042477401320b7040508081007042c010765e0400de1b0400aa85100b1a7e200aabd0403bed40025811a008a7a240043370d0038ecf0044b94d080855e602025e94007915f80418f16002aa984008fccfc041f70da00160df002655fe004c251401050af80232a5b0045d5a22008f1a4400c41c84011b110043d393732302e2a241e1816120e0c080500
                  else
                    0x3fba2801486e308079590008bdaf401394600404391b00486db2008b567c20134b78800d4d4080f3dbc005e25a4403b0af2007542f400b11062014c2c420276970401105e004a47940087e294400d5418010c8f4010d1f8a0418b4080116dd088011f8608011984101f5464202e538840501db0089c04e00477f88010ca870012969c0801eb2a00500aa4401bd62801542e3008999f4009f88504031e9a00209c77004b1c3e10143f6001208060042bc530045085a008854e040351448403964610033cc01005f184023a35600436d8800236322f2c24201b1513110f0c0602010000
              else
                if Nat.ble 130 page then
                  if Nat.ble 131 page then
                    0xee95800999a40083073b08058d12080887c820101a68401b4f20402b54600231bee01039440022d70a04023ad9004e7ca00044f4702001b9b0025d111008a5c6600939408008ec1880419462100ca4e01014529c02081568027c1ff080d69cc1014d45c40050bf001790a0080a0082008ba8080093df580129a4b080970bc10092414043a0600805f113080a9c54005e0080202ff9001035c2808028211e1c1b191414110d09080604030200
                  else
                    0x6ca77004c7a5a101feff4102c2cf00256d4e10029d30100315d0020155e00233ba00803f1b4009cfc690034f30080470812007d66e008e4938011564b0022a2700042f60c1003735020386e4080709e4004cd96400977f8c022acac80110b980021d870011dbaf40119ceb0040448300205562101ddc04402f52180126d4104032a5e011c0e902012f910040d9c60080ef4c101896502029b7f80150c030029fc500052128440086a62003b15840068234008a28580084f428010893d002e3c5e008cd78000ad0dc0803984f0026c92200897de80101448801702871007dd3c100d175c00ace7880257c900020d62a1000bd382026c5e0013b9fc10065bec201ea6782032c97080601e3008752de004e9844400d00e801030d30044947413f362f2b27231d1816110e0a0700
                else
                  if Nat.ble 129 page then
                    0x20a1d8401360e01083e5a1002ee7c00a62950804489600269bd0080b3684040a73d0023c17e00241c30004179e00124eee04007a94002a1ec810099799001228b8800b6c3008acd3e100f559c201c7000027f7c70081a4ea010315580094e8384027df61002a748800519d50009f0a0800e6f3080fc17c009cf07c08232da004393e30803324a04196e04012532c00109437004f19de0058f01c00b04a20043b3e50200d10e011ea9b04032f4520039b580040e61200954694009a86e84025fc500232302e292624201d1a140f0c0703030300
                  else
                    0x86c6e100e81b42011f2020010242200a625a100bb40000ba4df0406539e008435bc004dc89c00901ab00177942080bd8e6100edfa400b68718804b4701008b1bc100b00b8012295180127ae300230eb2100d83d0010f3d18021616b008f37a400947704401cb168202a26d0089c6bc0052528401240e80012b243002d751e004e58e840197778021f824004128d20113747020166028011e82f08059a5820120410010c65900267fad1006e2f0008adf80008b461040167e7002302c2a2725221e1b1814100b0807050400
    else
      if Nat.ble 64 page then
        if Nat.ble 96 page then
          if Nat.ble 112 page then
            if Nat.ble 120 page then
              if Nat.ble 124 page then
                if Nat.ble 126 page then
                  if Nat.ble 127 page then
                    0x499ff1004207620071f5000b5ef5801673ba10060370100beae04016d6180166a40100b80fc100efc5c201be9384074283400d8ffc0050226c2006cee840012b2004a4686005c8460011303e8041859e002ba43a1016b1dc0105149001093940086d918010431a0012d3430804f5fd1005f3c4011670ec0098e618012a968008e087208184d88202de9708021f2108027e088004b5004005784880538041009e29a101341a820199260022a11002001e52101e8cd800ac01a0044df10080583f80040f374403ed3f08063e3f004c57368013104c00a20a58801c526002126162018f26c801bb238012fcdc002fb412005e736001288048020111a008413e3935302f2c2826232019130e070400
                  else
                    0xe693c2016cd0402268248403bcbc0086ab7e0085890c00b30ac80162752002b78844000446c022b89c8014913d1007cace010be7102013986002124680801e9980102f54410059dc0406ee98004c33d01017126c012abe3002531ac00277b44010a349c20145b88047409d08061bd2004b8c8c02309748014eb9b0028d42c010ebb7c0092ab90011eaa708027b10201eb7bc203a45784061c820089cd080049cf60013ab580406925e200c6c6c100f2044403d220001466b50028ca820050bce4009a2358802335f10040bc20058999800a478a84023f4c00201410008aff0c02387d3802541f1002943c8010fb94c009cd570042e898002f2e4200453764100975180265ee80025ee6c20088e3c00b770c8400d15400448423e352d2a231e1a130f0e0b08050200
                else
                  if Nat.ble 125 page then
                    0x2a9f780245a240046dfc40082c555003c8f28026abdf10067254200ce03020176d18400f66e01014862041c21f440290600026bde30089236c201163f80090165002236cc2004478c4002ba344023c3f020273760044d6c800484758100e387802453251002d3a40038a9fc00ace4b08046bd6008864c2008bf940201409980108ab7080d06c010185784200733884002ecf008c119e008d2834020355e0047365e100bcede004f651c080d44584017baa0800bd0e0040a1c800a25950043b58b0022e1a420050e6c008329e00404006008bffec201755d8012882f80200f3a080ed14c101ab3a8012794f8804dffa00288dbc008b863c0108aa700426970100423e373531312e2927201c19120c080100
                  else
                    0xf050e101bd56c203630d02057a71004976c820057ac808317840025cefc004252660052e1cc00a587480421a58100b09ea004acc78203fe660402df9e0801a0d4100335a40439725801655b0100c60ae010ad03c2032ca40011f2091002e51e1001120820316750025bc7a0089660a0051e7b40218c4d840042a4080ddfac101503b002094c08040b528100b73560094296c2023c900043de640026aa8000964d14202b54b0804c4120808ec4210111574021644680203607008f422600973054021631d0010dc7f100342e2b2b2826221e1c1a1714100b090400
              else
                if Nat.ble 122 page then
                  if Nat.ble 123 page then
                    0x1a3c5800b40208026578e100899902047099c00ade570015b496100938a0100bc6d0400a73c040216c60046e42a004d453040098238105ef2b1007ebfe0108bc5020109dd8027d8fb2006b63c100c53e0010da0d8017c951008f4452005a120c4027745840190be0802c61c00426a7400aaa3b0405181c1007b09e0048fbac00b1ea684077dd5080a8fbc101263f8008764680104f1108006d802011080c082026f0403cd4c0042f646101f65e440184cf000fa5390047147e00809d080131cac880500aa1008730c100829a02005c4a840261730103e0160101045404194e88081fce20803b3631302d29251e1a19130f0d0a050200
                  else
                    0xbcece40157a18201bebd0400d3ea08012d8a00822c0001041488011ac6e08042c620046507800811298046121100272b9c02045b38103b13401074b98080d2fb0010012e40236e008022c3e70203911a0080903400baebb802606a50808ae26004b25900090a068041792b010daf5c0114bbcc02229b8802323d20103a2d2010284d0009f98984014e9b00203c781009d1bc10047e50027970700454d64004397080127a8904016cf61000f532101dca14402fa7d8025459d040302b2a292825221e1b1a140e0b09060300
                else
                  if Nat.ble 121 page then
                    0x6dc69004b2d86008017e9003b0bb0026c40a002d130a00558d04082926108043b4900435dec00841118022fd210015ee22004a374e00898fe002067540200a38d008c66fe200c9878020b4f20400d467002e4906005a671c00ab3f30010c46b0040f8ee005ba6a000b16d90025443c040811fa2009ab5c008506504009a05080bead0080dea38801916584028f420020e7a2004ece94011d5818407ba66100f3ad4009d092800b868200452ec400884fa0009cba48012d1150401953b004bdfd42018ac4500308278803b0cf0046a6ac0103596400836300046b9a1008d723810151780402a04d80836fb60046035810057ab8082f4bc04010edd002413e36302c27201b1913100f0a09090200
                  else
                    0xfa5d40111bfd840219f80404078a004134ec005d2de00139ce60016f814080d80b6005523d4200a0ad0400eb1c002d50940415673c201d4588012a48b100e0cea20133228009c6a88010f57a004182c000545330400720088031de508049c9c0082b8550015f7d8016975d04086050010955f4023696000234104008e47fc011b95d401139880806a2e8002d25fe100c00d00091fc100404772040c227a00502db000b15950010342f080c90f6011589990026ef00043e3b30804fcbc01176480802ea0380226bac0024ba644007a6342008ea40807077d08038332c2823211e1d1a1815100e0c070100
            else
              if Nat.ble 116 page then
                if Nat.ble 118 page then
                  if Nat.ble 119 page then
                    0x783680081e134005e13780822d99801285a9080fabc64014d6340128dea001515a20085d7540045180c080272b00264e91008c3042011428940227bf3880359e32003eb820106c28c00afd688015273800273b62200bf1c8401366f80422e85004397be20145fcc401a0878026bc2210027f1a00953c24401d5248401bf9f0804511410062a74400446d8012c0980040ebb01000294c00b308c0025e05f10022b040042edf0023d2bc808109f100819152101d98a04037f830806ed40002da098004e7d9c0101a9a80227c9200839d4c201f63882037f348804c642004970e8004e025c020f92e8020b0f40023d3b38312a2423211f1c1916120f090700
                  else
                    0xe8a600114c2d880281040023e39c1018b400082be39001349e9004fec9e00540c98021ad59880358f8002f923a1018d10800a9e850404628400873d3c01082934010c7cd080655ce0807b83a0806e4fc4031d8c00208c9b002d3bd8101247cc10247cf0016a40d008c832e0057f8f80088226804609a9004a4e904012958c021fd07a003f2071003fce000847b6c023e2120804af670048e3fc010f9ecc00818b808078a4a080efa360418370401241138023be5a0024ee30009b77f440278640014631e00484d2200908198403b67a840375510084f88e0037738c800d73c0401a0820023b3734333330292624211d16110b060300
                else
                  if Nat.ble 117 page then
                    0x6c854020ba804004ffb240093c358080b2850807f7c600810780012c59d8015483800485a9a101d5c504030f9304002864040efeea011c4870202e9a688059dca008b156a2005583c00804230807b63c080b28461009ee2c800db0b880138570201114600949c0410255a300833a6300432a1a1003af74020274a004408cb00804ace101f5828403ce910045047500284962011f249440345e680137899100a6180800458742006fd408058a6802056cac0100f93c043c956900656dc040453ba20143918020ca8c8016c96a002c7dfa008a9144008904b040003dd0803934322f2c251f1e191713100d0a070500
                  else
                    0x9989c00499c44010d3ae802134dc004dd9b802134a25000b1aa00215ad30029ac76005c0dec022e8878022a8f7080044e4009fef0c403b89b84073099004ce98020197ad8021439b00100f1b100f9294080c8620008fc7d00206dfc008d41b601174888013536f0806a522010b5a3410121b10801b8c38402945000447e9e201f2ca900381890025fe1e002b2f4c00821b680132eb280124fce0081e39000404140013b53f801476e51008b030100bbf2404334918801dfd3002382e00100927c0096e868010442002034302c2b2721201c1a13100e0a06040200
              else
                if Nat.ble 114 page then
                  if Nat.ble 115 page then
                    0x71e110024342400450b9400bb1b08405f001080b3bb20114054800827e200255d6b00829ffe005cb23800b04bf80458ae90085c364100a599010073f4040023720022a526011b6908012cc220044c330080a5b4a00546c8c0097253880001fa008eb1400046360801331c0040016bb040712681009c7bc20112e7802557b51008a85a008a1ce4200b254080124df0085c652011d1cd8203044b8043b63a1006f4e22006017c2032ab20403774a0802d2d2a25231c1b181412100d0a08070200
                  else
                    0x491440235b1d04060bae0809f9820107d4a40409c0788011f2a008980e08009a388021169c8401868c00410ade101f0b8040301a284059dd4004abbc800504b6c00985d50017d5dd002e66a220110fb00221211801079a2080e018a0093a34c023bf7800114fc40800bbe8801a7e3820336848022a68a4000fb64004105cc02385f4001361381005468a040a0fb420114070041beba008072602000091400bcc738016773c002ceca62018915c00b05510044201b080f80940092b659003d80d801342f300251d1a4007c1c0200ae6a0014e292080708b610098c800106ce48024cbe5004e20360058009c009cc558020ab890803f3e38332d2c2826231e16100e09050400
                else
                  if Nat.ble 113 page then
                    0x1fff48203b906801727500043f68c10049cfc1000d9708048094100405b61002a3b8008302020074af5008c2f1600513a5800bf3ff8022be240083224200422254011817f00465d7c100371f80106ac780204ceb0406d74c1008deaa101e6c58011dfb18400f66b0041027a0113962020241968403e43f0044f40a009d23f000b9bb00026b662004bc316004dd48c100c13f040489150026c734008b34bc8014c158040223e0808f060200ead582009b4d8045a78c020922482006599c200bb1584008a39010332d29262222211d1b1a1713100d080500
                  else
                    0x314901005732e1008f2cc00b624a8405716b080aca64200efa880084d8908006460100f2fac008d51a402063a08010c5fd004d4a98010c539c103dcfd080720c30806b8a0020cd0e84031a7800160a7d008a1772200d8a1000998d400121327004e459c00583e4420303b300422f7400229c140042340c202dd3d80426677020e8ae0005757e8200a4ae0047acee002ee156080d2148040d51d04073a6a002d2334009372dc01248b0880473fa0022b06201166a640201ddc801786fb008a552a005f7840202e8bb8806fdac080c2ba620151d70401fe050040e89d008393632302c2a26201a1815110b09070500
          else
            if Nat.ble 104 page then
              if Nat.ble 108 page then
                if Nat.ble 110 page then
                  if Nat.ble 111 page then
                    0x19d4a801326f48083cf6e002caf6040192c6402241c088023702008f80b6004c6b41000329200229f30080395121016f0904022a3980442ff008052f9a10098da80236bc8900450fb010460a40047487c4006eb708009edd100f8392400174bc0434db184066f510085910c0082e69c0083ed60027d8ed0089399a004224fc1030ff80802ea7a0805c46610074f9c20358d1080651930108f060005fe2cc0238cfb00245b0200453fc80109c1dc00bdc35880216001002f2c2825231e1c191816110e0a07020000
                  else
                    0x7b3201006dbb8010b2090406116710016b94021b8f30013111e804436de10078b1600826f74023d85b84073e4f002d4c1e005f6040082f0a280137cf710048be02007d3e440152138011710e08029ed02003e1640085c3b804072e3100f1000008d7e2000a491820030fcd200555602003368c083dbc9002691f8100599fc0053ed2400a76da0041b00200213a2e1000eac48030ca080141dd7002292be801b3578011e2828012c1a800271e2c0052774800897e88047837f004ef86c009de5b000a9dda0401b64900434312f2a27221c1a16130e0b0b08070500
                else
                  if Nat.ble 109 page then
                    0xdbd0a00449d44103a0868014e9160048dcc8010d5fe0008b4a60804092000459f58100947c020126328206ee920087c3de008bfc7820158770020a72e1000a914009e0d28010b73b8807dd29002f8e36009a47ec00a275f90067018080506a6801efd9c00b0d050044aa24100d68da101530fc020f3df00260588002b70b60046d8a408378b68046aae9080a953810115ecc401dbbe0011be29008d618a0094df080091cfc80206eb9100d65f00038d920083003f0043b8f20026b394005cfae0011355f84006e6310034322d2923211d1c1b1815120c08040300
                  else
                    0x39df5001275be02013362201fe5e400b6d7c84056dcf0088ecb6005a76380434978100644d0080c8830004642d0010b9f10016a076100b17a20056010c4023ac60045d1d2002b4348008b1b20008e4a90026b62008088760008fcaac201ca9110029162100180f8005fd928012874c0044dff002013d76005d254802235b50023aa8a0800df44081623940124ccf80145abb200828c00055e33c009560b88079d7c002b0580004b6df8201376f840741910022e2b27211e1d1a1913110f0f0b07050100
              else
                if Nat.ble 106 page then
                  if Nat.ble 107 page then
                    0x1e99b4043bfab002664e30021310c100e27180084d1b9006a179004614960106e34c00b41440201ce5b0801e8848003a8a0400568480269dbc080bbe32200e6e44801993980225a140041a11a401b761040240648203c31f00418db8101f09a00437302801667d3004b7abc0053c8a01027551002295110200bd740056b730008d7d08806c043100a802a0113f224401aed48406af1c10095785001aee8401350ff84068a8e002b03ec008a32b81008d0f8045d60b00879cf00086683440329d40020bb87004b8f9a008d8330200eb9e8020b5b1008373333312e29231f191715110f09060400
                  else
                    0x5edac0049fa62004e46382016148a001df510042e4160042200c20018df002473fd0015a4201001c79040172cb80223064008f3ac02016bd30401203b0010c6f200416be8009900ac013152f0013a77b080365440045ab0c4005012804730d10028f162100d5acc400fe1d8013137e002ccc40100a39fc008afd48010a52e0807236a100211800200b988046d66c00292cf401125570041ffd88802c8d0002160de20171fd4202385e8010206400863b8c080873b40088b3e0027532b004dce66200c6dfc4004dac8806cf3c100d8eee0044e9ac20076c68400abe4008ff4f4010f0678201c3c880135cf4100bbef2200c9320011453480208980002413936342f292524201d1714110d080400
                else
                  if Nat.ble 105 page then
                    0xa24e20410581400a015b804224e20042257e20035878403e61108039181020d2f6e201774c84028c67802382470081d42a011987c5002ac5c80147e61080f4f86201dea6000b69fd8024aec81006be681013e4f4013848a0026c94f002d6cd4101aa0f420328b600154da81009eb50101421b4041834580279f320087246a004d55780211d3c0101afb80081ad54010232dc203741a000ccea5002b113e009351d0201c91b0012dded010dc18c005516f00216e570026730b008bd8f41011e684401eaf3840288570083433302e2c27241f1e1716150e0c080500
                  else
                    0x3b036002fa94a401708bc40132c70400e92b10006bbc1000a2ec00be7ab08077b7e080ef300004a0be800801490207934e004d45c6005a6d740131fcb00452e5c008442ce0086f2988001a74000da0bd1000335e040e07f8020bc650015b8900081b16a01118e8020098a288008362008ab10e04083364010ac6a0400e4990040f5902001e6c8202a1db8014b0360801dbee01022a5c00bce4b004716fe0023c99200980b30102b5c98400aa6f1001357a201d0120403240a0202eef40803b36e1000e4a008069e58400294d00435342e2923211f1d1b18120e0b07020000
            else
              if Nat.ble 100 page then
                if Nat.ble 102 page then
                  if Nat.ble 103 page then
                    0x743bb020acb46010fd34401163ad0014ae29002573b401084d80400613b0047f524002bb5fc00533cd8022074708037544002600f60087496420021050027c4de080d91740096b5cc020fdf204013a06008f5166201b3af80131dae8012fa06004ee78e201a635c0090b080101759e00411246081f1020403da3e801704e00805c32a20097370010b94200265e38008a8c66100b5e3c04162588014f4b94008ebc8004a74e40112e8c0017ea1c004cc14800542e88020eaf40800d9fa0800115408160bd42022420801165c900423aa204017c5402341c48015b54e00270748004d5fc001149d80401533c0088569a800bd25402108d500119539080f0cfc009d6fec203aaf38016268f0807c6a64003d684202aea4080043070024945413934302c2b25211d17120c080200
                  else
                    0xec89200495ab02000a77801675630024de361012ed7d00242668022d2fd0024a040008577540103c058025347e0208f40010003bac013d11200255ad34002bcc20080c934023508980257ce1100a52fe0093e7c800a237700127585080f5fc82012f7ec01249010040cbad0807902e2006707c2009bdc8044d59c00173040100e2308400a2f582067627002ad9b080149aa0200fd95001711720089e45e0807c2a4203cc1f00170a59004a0a82100a47c42000b9b00437bfb100d6b02010829f4402896d0043a1261006cee4004d3d2c01092578010f0930403835332d2a26201c1a1915110e09080600
                else
                  if Nat.ble 101 page then
                    0xbe3aa100ff118203a2bc8405ad82008a60401011d0a000a2ee484043d180406a254200914b88035c6580246bee080120361013c90c01233540023b8b600476a92008fab9c011cb3b8017899b040cb1c6005358d40085e920016d5290026116400808a6400bdb652006cd68004cdde200941b602020ee10013eacd002f761e00567480081fe758403c2de08053320400499ec0139f3d00463458400859d00048d1c840117ad002504940026cec2004af38802302120404db5b0089a4ba0412b951001f463010745f80026a7ee800a09b840127d48014919800238362f2e2b2725211e1816120d0a050100
                  else
                    0xc2d660095458402145cb200176c500226db8009de3708034ed80013b7a400832a7e201fa47800b9ca9010432d80083ef6c2005608c0109b7608064586002b4a5610062a5802260ae8014bc190027c9ce0085ea4c0089e690025005a0800b3e4008100d40135a9d002247bd002e491e011ace4800aff918024e9e400884b2a008bd5b84004d578807d353100db33a009a4624009c48b00217a1a0042b1b640040cf001167750011704400277fb6101c870c020e2c28041ba720020f4d0009e3b7800b229f8025ed1d002bb33a00970418022c28d8024d5a0008383736332f2a2926211e1c150e0c0b0700
              else
                if Nat.ble 98 page then
                  if Nat.ble 99 page then
                    0x7c4de080a4cbe0053f48c010e2c300416351004212501012aa8c0111323001696bd002bd400005a422000990cd0021a227008fbb4a101f1a2800b9c870805394d0028db48008bee1002059fd01050ff10083daaa0081837c00b2299840558990089fae201073f74203da4182070c9100456f3480128b9002130738015d02b00423f6801025628202d7400104f2850045fb5a1003beac2023ff90011fab00021bb4e200e8f40403775900159a3b020ad5ec020165e8043737600120f34002312b2927241d1a1613110e0a0907060200
                  else
                    0xec1b6201bc4e0403768f04066c0b100cb3e6004f2b50009460b801190de100fca8610149f5808144068801f8a6100db372201a0278021b58500446bca002630fc011fca38203cab10026e951080a7ddc100e461c011c81b1002ef310021732c10029ce8203f76a80143bea400574e4004795b04035fcc0805c091100335cc00462f00020b6d882079cc700289420008a865c403733d8025b7db100bde66004c8e44020c49f0017f3bb004b73be801f350c01384aea001cf5d1002f3601017acb8200b1a88026cfa4400cbe06201049b8401e5b68802b7ef0023833302c29271e1a1512100f0d0b070500
                else
                  if Nat.ble 97 page then
                    0xfd98c004b60f40089d308017661f040d54f210172fd802075d20087f14f020d59b00092c76c008a5a980212738010a133a100fd3f800a62ea0023faa6008f9c86004dc3d4083bca6820443431002e726008458540202a70808512950048c748004d8424400925900101e82002b4cb220090a342039119880710e5008b6f3200562550200f8e88017aa68004ef0ce0097feac00a7943002767f70802cdec0040e728013ec7a0407a97d100c8802080ade240235e4b8015c83900885d06008a2c6400819b50011e76c080371b8200d7a2c20147b90021af7d1003835312c2a2826211c1a15110e0a050300
                  else
                    0x6e6e600292fc000521c4c0097e8f80118e6b080e0f6c010d33dc0084d25840541f70407c07a010b5d4c0210b258011e7af10012216201f0a6000a8d028043323c1004a18e100638f4403b9908026fea7002cd8ce010eb350011b8fc8010c6020021399a401d318d0033feb802527080083a9d820008ae800a2b21804093f9080f9814801d64c40136dd28805c2730046e5fa004cad5800959cc0081a1cd01029a7c010318a0013a0280023940820067dde00843238400417880100c68008f6d840097de5c102f2a50403ca02004e25d600510e2420023c0001468841004254e100f379420171c5802214e7100ef218005bc7c0012d37504008232100413c3938332e2722201c16100c09070400
        else
          if Nat.ble 80 page then
            if Nat.ble 88 page then
              if Nat.ble 92 page then
                if Nat.ble 94 page then
                  if Nat.ble 95 page then
                    0x3dc4d84065b820023c6020045dbfc0213ea3840657701007f0fa004ce614010fea8040176870041bdd0100ebdf8020437c00447d0c0082e5e60082f6e8008030b0015ef12080076680219c3004021d4e0023c53b0085808e1014b58c010cae6002439af100f55720059da3400a6a9c100497231009098404105d55000d4240010bb52080baa34200b0cac02062de8407e1bc002f0d58200a7d9c0111ccb804195940088baf6010ea35c00b28a8840402dc080f40122017797400a586b80268f2e008b8d2a004ea3742012420080202150803632312b2925231f1d1c14110c0a080500
                  else
                    0xf586a801a1f0000b10e2002452950807353e004c8a54200d89980119ba40020eb32200035402034f9a0020722c004d8aa400974e340089a310400833c004e3f9600966ba8012ae9a8024fec3002911a4009f2130201f8448404becb08093c5000857d84402c830002582d80408f848004f1710008bed00020c0d1080de5ea1002ef64202fdc782052bf4080061f600949cb8101886d80116f600807faf2008eb1bc4010d9484026356004d53560054d84802269f404029ec80023c3b4800362f800a66e580126e80008274b201117ca88013bdb04013d61002382e2c2823211e18161613100d0c060300
                else
                  if Nat.ble 93 page then
                    0xdb39400595dfc400cba5804173d300412d440090cb24009c26580223fba0021284400808bac20004b6801343b90084af8a20149c1c201720808001cf3080db01a004e2b244002f90080049d0008928c4201f0bdc008a6898016f45d0806caa02009cc14400cd4080213716002824c82019f814200d1a108014de200223b3e100319a020333fe80101956080890c4004bc02c009329900223e504009e8c6010e51c801071660807ac44400ef670008a8fe40105f0d0107c379040eda4e005d96cc013afda002550a90046f8a0200c073001119978802075200838332d2d2b282423211c1b1614100d0900
                  else
                    0x1ff16800bb10c0015356a0046e60a008515740083e4e8010155f002b7910005278f820324e80405cb610808036810054e9401065d20405f9ef002a36040113b2e44023a9404040e030020601e0412e81820158410026f1dd004e03f4201a7590402f1f4001575500041b39c0817540c201d7e510015ad510016e5204165080022865908008da9080b03440110ec2c401b51d8206de8e100cfb600049d2d8200d8378011825c080cb9602018eb1c012c0b88012e3c90024437c10054fbc80051cb0013f2c40045012c01065e8c401952d820172b30023733302e292321201b1714110c0a050200
              else
                if Nat.ble 90 page then
                  if Nat.ble 91 page then
                    0x33f6c1000cfb4080b6d14101123580107d4f801076d3004f805c0099e4d800aca7a801172e50049485410105280008974a0080969200293fc2200b3088009483a80206ff1002fc46e8000188840391468016a4550805eb102014f71c01286a80014549900476956011e8dcc00bb0b20806b1350109a5ba20086064013c39e002752f3100ae3540094016c0128d719003c7b110073210100964d8200a9360014c2d6004c2462101592600129cb78804166e0042e2c2824201c1a1917130e0b0a05040100
                  else
                    0x5f2e60085c0562005ed382037fc48025a76400474cba005abf2000b03cca00585bf008ae7b2101162b00209f6102013508400d9342005368142022f5b840350430024bb640048ce24400b5a784053a4a10080f92040d0f08403dcb88024f88600449326201f5fa000b31cd0024924d00876bb0200ba8a800971d40022c7d800203bf20089c5f8008d16700477d9500285a20400e8d000214345020267441004a42a005cd6a8202980e8014e7ae0803396e0803e19c0104b0004028e4200231302e2b24241d1c1a170f0d0701000000
                else
                  if Nat.ble 89 page then
                    0x381282007aca1200ed08400452824800885680272a31002a5f1600466b6440075b28020d7f100802a48011a07cc100238582062c60080bad9600939ea40222e1a040437c0004612c02003dd1c401ef3580401e9102067ca4008c17fc0212be300476992004e59ce0118b7e420200ea01016f3e002a926a40091f200206b4280401d37002d09c010199ef8201d32280132a6110079a8a004e9b3c008ff39040108be100b80f0200cf9cc0110d6b8011d727080fdad88015c768400cdef88002d2200432312d292725231f1e1c1914100c080400
                  else
                    0x6c514040c9840800dfb0c0085b648055837e20088a7a100d88f8401aafd0021256d00821d98100382b0403e47900458fe20805d910201aff08202db2c8405ab1a080801e8004455bc023693a80219e8e0802eb5c081909a4402559200434a210805c0e401031114203285e84061761004aa722801516a440127f50041215700295a0420062218023520e0043e26d0024f57402066e70200c7870804b1030807791e10095f6c2001acd8014cda00028290a004bca3c011763f8800b1e70087faa6008c956020154a68400f2a9004fb5d0201a3394200c64880401faf008a2a404011c238021fad08022af5a0803d39322f2a2722211c1a1514110c080400
            else
              if Nat.ble 84 page then
                if Nat.ble 86 page then
                  if Nat.ble 87 page then
                    0x7afcb008e02a4801d6f1c402df5a80148a36080b04a804092274013bf0580258549100312600098513400aff758013c892080ee62e005e59680833016804503840025bd3e1005fd8c082af8580239eef10040288009fb38c0114e0880179d791007e58201071e6000790e404069aeb008985e0800ee5204018b53002240680800fbb8100f0aac10114dc0010c26f0045e2ba008baae0009512a81074d06100a01161013c37840006610046fec8080da8ec00555c980127a2e80102957100312f2c2a272423231e1b19160f0c090500
                  else
                    0x34cb082041ea30046c584004cc73002164770022112f08033a600103c384013766c0023e1f21003773e0418753400bc4df81026e1100234882020258c000b3a6788055e15008a305e008b4bbc08334870014778d002ff52a0119ce68201200a801628e6100162e000823e38013166e0014a7fe0026f6c4400db95400968f9001188f2002bc1cc0413b88810190ce801154ea080b754a0051c27402208f60402d30c0022deb80040a964803f6c3001762190204f036101eae2840370cd8045c8ab080b1ad4080c55f4008fb818041f324008362e2b2a262222201d1c1a1414100a0700
                else
                  if Nat.ble 85 page then
                    0x3f1e804078c3d002dbe964009550c020a505802651d7100b8f7400944eb401219b300265a4100236ec60106d5c040005c0802472e404063f2e010b8cac0088e458027c865010b931c00548084800bd9b004612ba0087ad58100a1ca0021368000413e410201d4ec009b7c80203250a8405a6ab100323ea0045e43c203cb850026396c10080716040efaa0009dbac0016e50b100d14da20164de04038c1f8805eba800277e76100d2b9c100b03788015f701001ffb8005ff0f8009bfca88008dd3100ae57a0054e49c00a16368011160b0801dd8600433a040105f46040731cd002c8e6410147a0800984c5801635810089eaa00050edd0200f64e0020bc2f002423d3935312f2d27221d1a191310090500
                  else
                    0x847780239aef0806d103008d5130009771ac20173280011c64f080ff56a009b8cfc0228346880488810024acaa00476468008bcf984014999010a25448009e8f440344dc8014ebb11000567c101ff8b80213a220041ecc0100a5f1a004f40f4010d2e680218340100f1da6005d8db4013a298840699f2001c727000581a5c012874d90049121002914fa01102cdc200b73f010591700807dd940106897800bd850002172970021251c005e4ec0403981e0026056f0088e5c40108f3501010dfb80272af70041f06410004734023d280002650d1200bda480215ea90401d99a9002a0350083b3a342c2c2a2724222015120f0e090600
              else
                if Nat.ble 82 page then
                  if Nat.ble 83 page then
                    0x73c98004cdf80008f151c008bce590014e81080f3cdc009c9bf400b05d5840325c3002d9bae201094340135810880696030049efd20051b81800a35e5001734e30027fcd610051f640102da70044437b0045343e0046ec60013f29d0016c68b0409b62000580fd4402e0f80027efd5004b522c40141760800c8030011887b080247a0011e8044042e2c50082906800446bfa0080c3dc0833dc680242faf00868a942009eeb88026592002435120807c51e100f6a8c040afb888072599080dc88a0053b63000a26008011fa4e002fba10201bd17c00a9c8b040419d200476c58200be95420160a204015b46008e790c005c7ee040371b70016898708070b74200d14cc20171240021c40440045403c3a35312e2b29231e1a1512100800
                  else
                    0x716a1040a1e4a100e96c80811ae80011121a4005ce480107caa400bac6c00129cd2100479562006a1fc043c73a80174f1b0409a7c40090babc401e7be002085fd00201e3820026d3c403c47d80144fac1005226e2004dccc203e53ba004e8d40089bfb0004ef318010481f8027acab0044c6b800806e4c00805a6802693cb0088edcc200d70d402114288017586b00495cd28010ef78009aa06802283b3100fdf042019ed74011d83b810680f9004a76d01013490000a076e84034ab8100312c2a261f1e1a151111110d0805020000
                else
                  if Nat.ble 81 page then
                    0x1eaae40123c8e8041b84308044e48004611004000fb0801580d5002ecf0c04168ed82022302802367db0801cb502001f9b8203fe6600142c30200ff0b2005943bc4002d39a0079e1d100a74c0040ebbf40136a1b0045029900299178021e9f040237d300024c28b002740e8101f0d882013e07802207ed08026afa0099ca60021ed8700138879002fe35c8010c7dc0093e448016592c020a4ec20058616800adc1d02053b5e08077622004aec7c40155a184027f900042f2c292822201d1a1713100f0c09070700
                  else
                    0x1dbd30081a35c005d5cb4012f8168014f1b210020894101d95b008325c00024d01e04072dda008a9608101508204018e1c1000f7ec201f2a190023ba9801259eb08044534101b8ef4402781a84049d6c002e24262014be6c402491fa0016668100e9d08005a75fc082d3dd0022c822008577b000919e8c0218cff880562e60046437c200ad5b44022f1b8203e8c5020677f4101bef84202b4bd0804cbb500290e34101086a4201d4280026d9d00085ce580081949c4036e7e80161d1801063dc80044462000ab3e3804471c300235332f2d272523201c1715120f09060200
          else
            if Nat.ble 72 page then
              if Nat.ble 76 page then
                if Nat.ble 78 page then
                  if Nat.ble 79 page then
                    0x391a7001356d510068fc82000ebe40210bca0041fbb001031efe009394a801139e58087f07210015528100208f5002bfaa8205557f080794c6101de7b000bd1f900125668004fd50a009f371800b3db18015eae800231db6100066404024def00141281008d204600987c04402d23c8084f33c080d1d42200e6f9c0095a1d801099b7008df058008f84e420385fd0806ce31080a3b6c10145c5c80144100107f460008fc04e011ba28c201549580115ce54002e2a28272522201f1e1c1614100c0a0500
                  else
                    0x1b4cfc202fa1f00453db00045e5520044bb6c4029c6080141f290025f8fa10037aa8102e5fc8044eb06004e9ef8201838a100240ef0203779610049a5a200e06bc4017d9d0405e813004b66cc100e46e41015bb10011e43300433a44201aac4c20322358806fe0b00230f02010549c800bb8048017142410090dae4000f7c402322ec8013327b0082b3bc0084495c043ae748044b3e10807bfca0803172c00bc4f18016276e00898fd40092ec3001050e98017588c004d96ac009861fd00256ba04012beb008e975610133bfc021de5c80119cba0040ee620810e5e40819f6b004089060043b3632302b2923211e1a16120d09080300
                else
                  if Nat.ble 77 page then
                    0x328c388050c8c0049a622004d8a5410377c880451b9e00257312101e44b802315e5001113f208073234004d1fc400b91e5080037e0080f8e94201ccfb002230fb8401de2c100146a2201dfcdc2024f268014289d00833cb8005b7c78013348300450647002f9bac0056132440204bf001536b400494bfc2004a0c840022bb88003bed002e64fa201a5454011e675802044fb008c645a101a852800afb370045e4941004ed5c20049ff4203ae660017234d080e241c009ae1fc012f6518803f020004334ea101f494820103cf80116b1e02036322f2c2a28231f1d1c1914100f0a0300
                  else
                    0x9f2601037d0a0203b30000866670013284ca005f75a004b71c2200f32b8010871f00110913004a8c3001121f0c0109342080001ec008c839a200b535c013d0838027d9a8002f451a01187f60009a7130042d7590084a31c0046a9fc00bcd2b80403653002e2c2e0087027c00b81c78405cc04004907dc008ecb340115f148021afea020c8bb8201052d0020be628026b953008a3b7e1008cf80010e96100204f6600259ca4005ad430012ea7c80436fd1010119f68000ed6820270c4040484c600280382200f0d7c2015bcb81004a760083635322c2826251e1c1a1411110c0b0600
              else
                if Nat.ble 74 page then
                  if Nat.ble 75 page then
                    0x1d8a60402a53580438d0b004414f610136938201d5830043970a040217dc2011e82801058490806d781002aef02101294f400931c38800ae85004cb4780094da780122fe300434277008e1dec201bfae80437f1588048f960808a41a100f90100084c340027cba2004d9dd0009693300123b1384030c01080485f00800d1fc203c0e70045d1ab00893e48004e77e820129ee04066f24008a5484100beb30400e6950021c7fa0804ecca004166bc011fab78043bc7f008679b2100a74dc4011e8b0041401000420bfe011f45e8008ac9680136fd70023c15c0103d134101da6c80824fa2002409d820029a8c009a2568021fd0d004dfdfe201b5acc102a60e8013d2bd002433f3b39343029221d18160f0d0a060400
                  else
                    0x4e4661008782a004d94cc008a5050011970a080f3f780058714c00a9d3a040268040803e57a0083eb04203bfe60021d717008108dc0040532040379ee8104c7191004316808073170008a33a0010a4a102008980005c1170023716e0804463f0046ad2e100c9ce02016fa7004105470400a612008065c82031430804047bf00283e401019169c082686d804295fb0102f4c00085e628023245f001431ba100477d20044fbb0010862b010076a0080e572e100ad754008f3540042ac18100160d000414b48012902e8014e31602057cc6004e306000bb8270044fc0510097c62004fca2c00974f10010f2710023d3938322e271e1c1b16100d0a0a070600
                else
                  if Nat.ble 73 page then
                    0x524040042b03040054460010140a004b9f4c00938ed400a4beb808398e908038aa4101b66c820303f78044d1180041ae14021ce18c2028f3c0405168d0088d98e100e2e48201740d0046e89a08072bfa101a2a2c022c93f8022828204035f54100bea48020c2f2880628ae08068a9e0047793c021950d8086c257002804bc100cdab4020e6060407eace00883c401013604c02223ea8403a6c300214d5a005d7dc02031c988204943a100ef4640098fa1c022808a00204cfb002302c27231d1b17151312110d0d0b070400
                  else
                    0x3c53e0025460b0049d0d2100de9a82016899080763dc0206ff1600473414012c801804562da080c94ac009720a800ac7c184012c050020f2fe00564f0c00a92be0202ed830021381e011989ec2031fcc0044ce9e0805da4e0407f1cc400505a00200f490809eedc004b87080136c278024e1ce0027b13010082488040d13d8010b7ec100d238800333f7402263d800835d3200842a340097d33440035e284047afb08027f0000886c34200fc2c00111bde004ee80e081ce178022330c08035e1d0020ccfc201b98802026deb00416f72008f2e14100f69f80082b4000836a711003a3532302b27201e1813110f0c07040100
            else
              if Nat.ble 68 page then
                if Nat.ble 70 page then
                  if Nat.ble 71 page then
                    0x2bb3b84053dac080643922006fc98403bc210016f167004b81bc0114c340401fcf100222188002384d84018306400a7de4801415670087a898009c95a8009b6900402d99700457e9200440248020298e0027871d100ac8e41004028001049620026c3301008d296004d1d6c008e8b1801117d0004c474c201e306400adde100418e7b0081cdb0201a40c84030a4d0014339b00182d6a0082f1844039eada0021c771000fcba201b890c0126aaf8020dc05008b35aa20127e1820362b488063d5000288dcc008b0b404012db88020605b10008780101bb68801244660800368f008b6872008a1758010cefc001187590803e3a33322f2925201f1b1613100e070400
                  else
                    0x37185004237cc10034c600438f6e8406af1e004496ac00884284020f0ec8407113f100c1460200cdd5002193650102a2ea080b223410138ce40414a08801264460013c4982003fa044022a268013b2e00804563e1004cc3c20042061006a0c40019b69200857974020355f00204ff6004bcf360045ee0c0089ea50017cc8300265a18004baa2420170678022a1b30041d8de2002a61c013482ca00510d3080486bc005e8ef000ae1d680103df1002f33620815a9e800a34770044664a002766922008f9608007e3280103109080eda82009bd760202c25d0084003a400393736312c26211c1a1915120f0c040000
                else
                  if Nat.ble 69 page then
                    0x8a90e100a11a84007b00880710c40808f6ce004ff358201f7d50801694300209bca0045b81800b87178406eb8f080954a0400fdb9000967a90402aa2d002e719600492fdc008aec2a00038d7080f30a8080fa5c0200ca3c008200700043f0c20116217820295140044adaa20088686201566584026c1380141b6f008dca942012e05c200dce284016793100203fe0080533c00bd4978025442508031a56009d112800b4e2e88053a31002ba84210133ab000a36c700242fcc0107cf66010a20b48013d4a002136be0801d15c10039dc000870758800cc4d08038352f2e2824211f1e1b1814120f0c0000
                  else
                    0x54ccc002f3af8005578fc011bd1280135ad700434b560092fff8008627e01007668080d9bc400973ab0009f64a84027ef7004d05ba0217ae54009e40c08047a9c00232aba01009d80023e30c0046f52d200b2b9200536d440826cee04009330008f909e005a455c0228e0f00425bea0204aab410027b2402037fa80437b4808055af210094e800083b9780177902200306ce0102f878203e4758404b12b0024da841008fc6400b62368024b66610063a46201a818820322588013a246080738f2004bce0001088a400143cc60023535342f2c2825221c15110f0e0a070100
              else
                if Nat.ble 66 page then
                  if Nat.ble 67 page then
                    0x684f30803cabc005fed0400bd13a8084d2840043ecf82004d6a0020013b80271b5a00269c4e101f3a04081cd520017bb32008c835410125a20200d4ee8040a3b9004ca92e1012e010401bbc200106e10080d9b7e010e69f401060da8014929c0089107c201b1950022c2d3880411aa08063dd6008c42bc01328ec0404ce9b002799fe010699f8009bc7400105ff1004c7af4020951b002395d48010af83080292721211f1d1b1814110f0a0806040200
                  else
                    0xfe37a2016f08c40272f5802378a70046266e0085d030007c0340015e5d30085243e00898b10010fbdb880420140020f00e0057a01802264680022fd890085922c201baeac01332dd00430a130804e37401015364023d42b8015305e0048a3ac004aaa48008e65b8026d50a0808c0120090d45d0020e30801411f300471bf8100465c84029d60010475fb0045bc34101dc128202eb720010f690004498a600489ab80204d531000924b10010a22201bafa800b65c18025cc3600270ce0101f6f580212f7780442969002811da10089dc8008d9138021635200403eb000547bf8402742f0044274d0043c3b36312f2b26211a17140f0c0b090300
                else
                  if Nat.ble 65 page then
                    0x1882484029282100034d40115d00400a1e3084047275004667a600410a20402830d00421323080f37f2201b1464402d78a0404c19f0028a6660110a0ac2038ddf08032de1100f4a0c003d2ff401270ba00110716008f265a00520328203ee1500269699100b4ad4200d3af000806368407d63c400bedda00970d900223942001191b6002f99c8011d40dc0126f378010bbba008ba06400880d3c200b24f0400045800499882004bb3cc011530580162bb60082e2b2926241e1c1816110c080504030100
                  else
                    0x1f43b8082e8b1002357f90023598c009c3a7000a42ab0802781800215cb8010c11780213bb38027513f004e0886401993cc202a53d8022c38d1005735c0085fa3000837a3802797ac10093176200ff7b0008701b802588b300263148005e059c103a24e00120d4408015f5608014f88203e5780047a9ae010d7116004e89b402111458022736800202150009a125400b2b1f040470f3008d8bb62004d3d000880890017755c004062b6081b48884035765200335e9008ed538009905dc00b1fd48024686400881030100b3368201195600419f4108037332f2d2521201f1e1a1513100d0b0800
      else
        if Nat.ble 32 page then
          if Nat.ble 48 page then
            if Nat.ble 56 page then
              if Nat.ble 60 page then
                if Nat.ble 62 page then
                  if Nat.ble 63 page then
                    0x30fc20080f9d4002141c4201d1c9c0139fc0001409090801b32e041ae1b0009a3e10801ed85080f15d6101800380088be100208a8c080d3082005695c4202153e0021f4b7080a50ee100f7c74008662e00201aca0808acc6020db318403e8ab00819013100eef5400988df4012cd2e002367061000f29e101e2f5000b7cbc0404e891100dd12e008748dc00bd69b88041f07100787c81011254800a5f360804bae00044b884200046d8010ec6980200ac7080e73ce005c0c644016dcc84006db9008322f2b2824201c1a1813100e0b0a060400
                  else
                    0xf8cda101bdc2c00b1c31002532690047cfc8010dcc140117e5580422fdc0083382e005b945000a85f78401a96800427b18019906c001155640027f3c5004c65b400587154008d4be0016b60d00243cd80201aa4c01348dd804245b4020f352e00599ee00084b7508058c3d008a353c008801444032ad2001481c8080644d2004178ac00822bd8047dbc8008aeedc201376d400a2aa70801d049008037d2003a4830021c727840186160802e0ec201daaac0132d818026591400293f00010f77a4011195d80417781002b702e0056c47008112d601042d550086df481005261c0087f4200205e9e0043c33302f2d29262624211e19130f080500
                else
                  if Nat.ble 61 page then
                    0x60a3e00216c64009f70d4012ab7284053d1300497678005f9dec01307fa004309c1010fafae009c0954202f2b20802f586004096c2201fc0e00121e13100004b0080ecdc8201caf68021d43b001744860045329e1007d340020e6218040d26c100f97da01021ed0023f17b801619dc00490866010f5a3c0104c650017c623004ac80a00504bac011825e840296d54007685e004c840500132b40010e5be00284234040e27d440116df001201f4002d6cee0090130800be1a1004135df004e6ca410141a040226c69a003ca1c010062740059ee402013cbd040142dd004393733302b2825201e1914100c0a080300
                  else
                    0xbd24000b35bc0045b80400880cd21008bde0100717320006fc1080c072010154eb80125d8b0402de2b008db5200054c3e400818a8001358720024937210056f50403a8ce8026fbd8100c8636010486b000834a98017eb1710052c42200562e8203aeb28802c62500222c08008536fc00b103a801167c0002f5bd8009a742c200b07280212cc5002dbbe21019700c011c62900122c32008de3ba4011bf6c201ab9f0041025a0022b2a242424201d1a15120f0e0c08060400
              else
                if Nat.ble 58 page then
                  if Nat.ble 59 page then
                    0xc8a1002187424082cd312003bdba002e25d88017afe000a1bb80013648300857f1200472df84000f968022bb77004d5b4601183f0c0426b608022872f08046b460041c5b8083127b08059a1100462930008b530c200dd7c0011aa3c004880e4100cf8c4009239c040119570041f2f2200391d40201097804008a8004befde100f6528023d8e38026b19c00895aa4004278dc40264e48103cb0a0806a510010429580103fb58805afdc100d205c010a5100010dd2e8040bde60020939e081789f44028e8e88049a5200473d9e10063ff0021fbcf8047bbd02006557a1009df78020a5440800e43d1003c3a3831302a24241c1a1611100b060500
                  else
                    0x3ee5c08004a1610072982004bf53c20048df8026c21a040d4934010e216440170560040c44e100f5e760415d7e4402860c0025b99f00268138008210c000bd2ea84076efe002dbb542016a13001287e080411526080201940102aa40082581e0010eea6020177941001fe0c01178d98802ed1d400447ce201dae100117a298022e0b2080f9fd2021c68dc80359e700153394080cdbe81015df9c011a8160023471b0023fd50005daa74012de9a8023229e0024bab20059b3ec0125f570400d15b00212be4101c435c10300298404ce070027986e00410edc0134c640804bda100227cbe00818c002000c608017def11002170201034b20010098384000d6f08042403d3835322a2623201c17130f0a0500
                else
                  if Nat.ble 57 page then
                    0x692f5002d0d8880019400203d5640404ca950029932c004fc21d000b9800403cf050805e60e01054c98083ab33840688d1004cf6d62016049840215c700478b2d008a9a2210145f180118428004342880043fdee10045314023e664004682820804d9e00107c70c400e6778801c90c008d6e02101acdcc00a905180142f260045d166005c28f420354d40405ea21080b79cc00967e6802012920023c7b2100ce87e008f8dd820352010024e4ac0042ea92011bf134009cb7280220c74080b8f880054bdd800a1077804316f500261e50100c1eec40148060045d67e0205c0582004ac104005fad00103f2e0803d3a35322d292622201b1514120f0c0500
                  else
                    0x3b2b1804646df080b92c0100f3da001392110403aeab00874642004e510c2010b2084017a610805b9b000888fd84015c8a80108f4d004f065a011cbd2c011f57aa003a5cf004d7b4a101aa7580222ac10801c719100cebe2100ebd580114bc5080681bd008be170005632240099b358402c8e701004cbc00802abc2038f498805082b10065e4000415fe800ab5cf002548c008090a80010bfb3c800903f8020b518100cc598201822f8022a8a3001226331002e2c2a2a242322201c1b18150e0a040000
            else
              if Nat.ble 52 page then
                if Nat.ble 54 page then
                  if Nat.ble 55 page then
                    0x7483b200b2dc80053cddc00a74f5040573850048bb68004c76981012d6900179e9d002974920107e8c02001fbc8014932608015e1e0082759840367458406097c100bb38e800df6e420168f580117e5e002cb0e60056cfbc00a4226100261cd004dd296005849d400b6093802595030086ec22004bea88200efcf00244bf8008ceef41013e704403f6f280172eaa002e51da800c5ab42002c7d00150ea2008708fc200de42001096a2040048df008ffafa0115ec8c021fcfc8403a48b0023f348004404ec00b994d8806362f400bd1400056d9f8021a8948401d64d080393533312d2a2724201e191816110c0600
                  else
                    0xcbdec01141b7020257f48021e016100e31780114902801254870012f9cf0085732e004a23f840390d200249d7200833d7e101fd170043a96704072019002d77fa04190a60042fbf208039ac61005c2fa1007455c2039fe984072ab9004cea4c0114dae4401619b08022229100206e4201c2fdc00b539e80269f8b002e0096010e4f4c010ef870011c01c0022f278005dd86000aff790023e1c301066dae200a1a0c00825cb0015e9bc002af5be02121e5c401620e8404c4de0026d61c100a288800888930800c6cf002ed1f2010fa41001022fb08076ea0080da0f0041807a8012b64888046f5a02086630020d01440114c21a007b116008f30b4009db2ac202129f04040d2f100018c6005b572c013249b20027ac71004844403e3b322b28231d19141109080300
                else
                  if Nat.ble 53 page then
                    0x2d5f800451169080621800109f90c010794704008d96002d54fa008a0de4400c6fd200149ea080a8ffe1011a85c008ba5f804412910800618e011ba8b040374da80154478002a7bd6004b563001120ab0020c6dc0021de5a0080a53400b66980046b6fc00282f8e010f8abc009d9dc0013a0bf00269672004934f000a5feb880691a9008acdc6010f2bc800997318402bdbb10033f020044502c2006ee50807a1d0004ec96e0116943c012be9a0085c9cb004b7e4c004a547c0211cd11002107a0042ae5e011fc6882029d49880529a02006e5aa008abab80081cbb8014a8660083a3534302d2b2423221a19110d09070100
                  else
                    0x392730044795608087dd8008c822000bb6140027178e0082000c005f8ee42038b3f0406a280080ea904011a8504401429484077155002b1ad8800ab52c0114c040010d1f2020cad88100a66d800801fa8027651a008134c2008d8170401431a010636cd0808defc10027318013a4140404c96700474c02009fd224022f1188025daad008faf90201d09440234999080564e200297092010986d8400cbe600162a73080c0d7a00492b2c20125c204020e58002bf2a400952dfc0221e3784043c080027dc4e100faf28400adfb0040c71000236322f2c2924211f1d1a1714110d0a0800
              else
                if Nat.ble 50 page then
                  if Nat.ble 51 page then
                    0x74cde0204d07601035a3c009f4d88403d21440053f5a1006bfd40208c820807129100298a9c005809080424ce8802128b8002e70f2009a7a8400afc40004240dc0103439000830bc040369a52006ccbb080b61c010098d7020100b4802094a201005ec4041df13400938540023a1ba1005ec76200873f4008c4310800bdca002e3360200d2e850010ca0040741af004c940410042fd40080e9f0015efaa100104e001013580008d82c0021833d0402814400997f404018bcb02026cd60081bef40415ff100224b7981022a1a0083534322d2b28221b1914110d0a08070300
                  else
                    0xf29d4100d24442008976a002477c002b2bd0008969f8020ae1f04070f3e002ab0cc10133670202425e0013fbb6002df52c10119598203ffcc8087a38e002b857c040e05940090f438040939c004005221016bd602021b968403c6400805c5b80091d748101e30c0042ff4700428066101abb4c00b718b80454a7500870a84004b2c140114b470026692b1003468c0106747000b4d5d0014f18d0804de76004624c80084ffd04078e39004d19c81018b49840236668802e2f60022a9340104df280238fa10404d7a1100974fe401130b840144ae8106cf0f400aa6ae004d8e50200cf6a0020651e0083c393835302e27231f1e1a1916110a0500
                else
                  if Nat.ble 49 page then
                    0x3fb798803d5070805d700040916b42037fc3004694a70028eeea004df128012ce362005134920082506201bdd7020310079003a04f00448290009db00000ad8f004058c8d004b15d801131d04202333384004138080ccb12005154c10017403840264640042c04200431af0200097b004728af00274e08009304b002051250800126f002d289e00560034101c3170800c697002f4d6600580eb400a02b28023f8e71003c020011b80bc20251e70021bb59002be20400574480021061000174e5c008e9a4c20086f39000c92184018054002e6c22005bd55400b033400403761080fe6fa0416743820207b38803e66f0043e3a36332f2824211f1c1813100d080400
                  else
                    0x6f98b004f3f88101d11100120dfd84037057100694c804031a3c2004da8080092e0020035ec005e5cc800bc2d784028b92004e68200116ab4801072088807bee2040b595a200120b4023b81f0014b7452005f974101b2558021e96d8013c1a600256c060095d168202552500220eab00235e84005b0ea0200afb400107445004fb148008dee28401abb38402e4770800421a009a966c081a8af002292400808547e008e6de8009876080412fd2008f943c009af54400b479584062842004882441010acb00090b6e802014cf0103534312c2b2825221f1b17140f0d0c0800
          else
            if Nat.ble 40 page then
              if Nat.ble 44 page then
                if Nat.ble 46 page then
                  if Nat.ble 47 page then
                    0x78d2c080559a10006270002f53da01120470009f6dd001138f4004022b200562bec02229190804d52508099a04004eb420400706d8406f29c0089386a010443744006d88802778fe00409a52010120f9000124a88064b9c0027affc101d0c84013672900203b06008cd5b6010ee4100088a48040076530049a0de005bf5804035a060106661e080794d8004b9798008540d840794df008f9366201c59c4009cdc1040359610086978c0101d37402314ca0015c987008568b6100ab7b00815639004214de08033302b292525211d1b1814130d0c060600
                  else
                    0x3e29d0012570900842a0a2005e17001142ef002752b7020de89400554e782029321801387f20047064e100deb94203ca85802693c9100a2592100db0700115706880601bd0046a008008bc1d4008fbea8105d0df4009d7748003f41c200573b0010ad820028d7ec00496d24010a6af804737910046996480084870080b4220010fb08002c09f6010fe53c0087ca50016a05e008b4c3a005046104019d7c0022b8590402a2a26251e1c1915100e0d080504040100
                else
                  if Nat.ble 45 page then
                    0x5ae95002ad368100d1b4c202ef088403b05e0806056c00494a2c012fc9002044d700808052a20107d80010846d802104cd0101cf7c080bd2e808142eb0016cb2d004173ce0042396802044cb00204d57004faa0c0094ebdc022483488021bdd0102a33a011d72b4402260e880782150806b748010bf7940813c1608061638002a558e2014725820327d2a0062d5e0085c952200453ac2034d6b8804249b00281d1e00887ad040378070206c075004cfede0056f13c0421a64900313ea0086210a02048b2400ba9f4001104fd0042e4440202f9d84035f160805da5308029b2e004195d40202ebf00402f2b0803d3a36332f2d2823211d1a16120a080600
                  else
                    0x121fa4402a1828402afa708023b44041fe494009876000227774002351202003a22c023f5a080271afa002a18580083ec94403ce110405e84f002a5a7600914400010a57f0008bd04002e1d4e00572aec00ac7990040d6eb080ebf7e009be874010a57800809ca9010d3d840099dfec082460d804293a9200a859e004f417c403204c0041c68408019ce80052afa0800be190400e92e002a9100008c0b200086b89880032aa0047c2b41009bc6420092f1080007ad080eb30a201d4e7c012e79600122bc200233322f2a26201c181412110f0c0b080400
              else
                if Nat.ble 42 page then
                  if Nat.ble 43 page then
                    0xe88062016f70c402cd5b0104fe750807d7f22009b8e000b82e30081c1ec0021c446400ef644008d3c480259b62004a8bbc0093fe884016ed38010eec708007798200a16b00213bcc80114c76002b252400552b3400a998a0043e510080c280810123f74020f40d0406da4e200d0734011774a802254040021fbab10022c9e00443130009e74b840285a01004ed5e2003d7304006dfa80477cc4080e327e801a0e6c02305900013b182080f988e005dae1404310571000edf9002195a6401544dc2019e7400127178004342e2c2b292322201c1919120d08030200
                  else
                    0xbaa681012ec70023aa450403cd80080d2d7610190738403104a8205d81a0043dc868019218c40310210406154a00458030200261780203df00017f3c6100e48ae041bcf4800999010026e865008c6fcc0097f29420281808801497f002e377a0059c4d000b0b938105c0450087c194200a489c0208c6d0010a0c400405ac40080aa64023483b040654f6010b6646004025ec00bbd638405943600889ed4008dec9c0099f378405efb808025cee100ebae84012cfb802446de00821e6a0082fc700139c8f04057bcc0087466e01072afc202b83c801299310043836342f2925201d1615120d0b09060200
                else
                  if Nat.ble 41 page then
                    0x264cc08036fb2040172c401012520027a03d100e216810173b7c40276578802922700247580800889e0009f26080438a41400f3364041c2210042301b04040824020004de005bb27c402c7c08021de3000828108004402840205dd5880379591005c754201aa460012e4278401b1282002c3e8101c548400b6052801192b6080f6ae60056da1c20323ef0105b6a90029d5c4005a35002010bbc80174fd4002769880083cd64020117e200699d50802d2922201b1515130f0c0a070706050100
                  else
                    0xdb0160117e8a0202d7ba8023b5330020011e201face000abb080402f148040360a2005bd68c00af91c8403035608049fd40084ffc800aeb4f8106ca3f02075ac401133dc400a60758403ebea002149c2101fca9c202d8d18013c1f70083300c801cb9d8022b33708035c7b1002063201009148200fec780267f5410067b2800547d94020415f00256d9c0089eaae1006a14001057da0806c4cd100ce8ec0057e1780215b79840200a0004d10762009b840200bf7d80166aca002c9d740081b6ac02358bc00159966100a26d4100ffe48200e38b8008532b00438332f2a2927231f1a191715110c090600
            else
              if Nat.ble 36 page then
                if Nat.ble 38 page then
                  if Nat.ble 39 page then
                    0x274a6880134ce008b9d62005c76b400ae62c84047150080680ea01084ead0001c0e0017d4000049067a008a3d5c008521d84051c5e1004aa88081363c001312788015d1ae10082e82004c76bc00be6920807be33100baa820415199840270564003d28a0046db36021de2dc0834630008440cc0045f7460099e6742019c198807a3e340086fd2100c0d58009587c0012409908038040020327f80135b498025808e0027c1de008944dc008367b8407d51a1008438e008f0848021e000880387a70041aa60200122f440231800023da640807b2a01000dcfc009ac6980227b980021f796101c4c4801312cf8400fda21003e3c3b35312f2e2a231f1d16110a060300
                  else
                    0x2f2d48025e4cb002ad60c02135a48012136a004347e820025c70010053c400b59238045e9c7004a8bc800929e94021cd55801340fc0024440e0044b90800b58460025351c002230362011f6c02013d428020cea400281a9e201f06ec00b777c8025e45f40097aec010ed6c80410cc50401121300288916004fa54400968c8002714c10027e574004cf29500169868011bf0d1001f5e00081386c010270600257081080e4778005631d4012b75d0403a72a10055fd8004991b0008bdba00103c10002e81fc1003043800858c4001096020040a71e101c567000b5fb80800ff4d004a8f5e00819d1840214ea80279ba3002a56f410148808009f1df00427350002423a322f2c2b24211c1918100b08060500
                else
                  if Nat.ble 37 page then
                    0xb03881015faf4022a9c40021992700430a3400996d6800b1b4f001620bb008c3de20095bfe42038a898042b317002166d8041f75a0012f824801595aa0049d30c00527e6800a34318407886300864662004967080091ff48400d141008fe49a00539fb48019dea802204580043408e005d896000adf548802f8ce002c63021017c1080121ff000214492080df15c004e35b400beb058017b3fd100c82c2401132d0401f934804240d400825b0e0081f9d8022fb8ca005e7680026b4724008dbb80206e2b8015185f0029fbe4081163e020188598012f0180802aec0201fd9b8013cb8c801413480805070c008802f400b62b50401f797002298c20118ae71001a6fc8042172b002443f3a3733312c2724201e16110b060300
                  else
                    0x6ea401008087a0085f09000bef258106c5c8004a5a5e00418494403a2b780139a0d002ff532801dfc90013327580465394008a7884009ce5540436f2704007bb3080f364e1019fa0c0232f2da003cdd50202bebc2002a1e000bc64e08076b2704083a1a200d5a94008676c8017620a10058eee01082b1c00861fd00471474002df7ca201b8b6c0096fd80406a5c5002d1cd220135254201af8b81028a4a002256e42016355820275078203a2e42006b0c2800a5424023f1f58407dc6e002a8a1c0111ce800122b708027026408003ab40117001400aa9680024080b100e80b8100c0770400c4c084006684040ddb8020153b2c2023cf708013e0b004413e3a3833302a25211d17120d0b080400
              else
                if Nat.ble 34 page then
                  if Nat.ble 35 page then
                    0x7528910084068100df42000b6a5c004589a108088d620046531402048e100179f5100486210008c9acc02397c58024112b10006cb0008afe00013096d8040e7980040b2b21013ca5400a511a804340c71003824a01014b64203535e8045d7a71005053e009d9a1400b33a18025a6a000292a6001026040100be988020c89b00463dda010bfdf0020f61700405792080fcc84005f29b00826daf00434f070022239a00802670401a71e8405bcb90802d2a272522201f1e1b16130e0c08020100
                  else
                    0x5f34c0049d59e004f9f50020e89800412aca002aa8a2201033f0021d69e00232b000801692c0082376810022cc8207dec2002d851c201a9e68401b1ac8401cc94100b19821016050c00abc1a8023f2c60027a446101c312820102c30017391b020e1e2c00826acc022287e8803164a40013b9c005b47150026a100047d21708096df0005abd1900302e2802248450022f9c20201ad780126be12003fae4004ab11001152778041fb738103e89a00256b4000815a9d00284a60204a8e50805de48020b69b8023e9ea8044f8540103ed1a0046070c0102d80802052bc10039342d2823211e1b1b191712100a0a0600
                else
                  if Nat.ble 33 page then
                    0xf109c101a6c000220c8180218a8508026f000100960800a824308029a010804410201076910100398a880568d2010a372e10140bb401227150040de08080faa1c009e9e8c083b82a00876918002ba21c2006a5dc013b5fe00172f8c0049c3ac100f10b8101bee50082a27a0044b8b21006c5b4203b33102029d5a00847736008083a8023cead801652cb002329d20042eaac0222444002261340080fb500040cea4023f4e20401d2de200b80f20112d4480094177a00749f4002c45880095dd5c020d1310040bdb20080ef44201f5904010e7618406f9200023294e4016c6f4201eb9f0010be920020baa2101cb4a8021595188006367002403a35302a221e1a191614110b09070300
                  else
                    0x1c393420369648024013a0108be9e20074380200cdb9880555fe002947f2100c8e4820145698041bca500836274011d8bac013774f0406e5380804a960201e01c8203818a840675f00047b1b80088ad9c0829ff70101bfd70022c27a0081f5ec00bbbbf8015c1740809ea4e1007f11c400954c8801041d080bacb60082940840011dd9006ab9b080f36a4101ccae00239939900665fe008cbca801163c3402272c30802a9e100449d1e0117b0d40084d5e804791b5020ec29e01148a0c009e4480402b1280104f2a0201c225800ac94e8012ec1a0804cc6610055c3800893ee8010953d008760f601081dc0200dd7304016d100023f3c39332f2a26201d1c13110d0d0b0400
        else
          if Nat.ble 16 page then
            if Nat.ble 24 page then
              if Nat.ble 28 page then
                if Nat.ble 30 page then
                  if Nat.ble 31 page then
                    0x177940200d8eb04030ca40803b5c4401c78180096eae8400be02004105ca005b793440021c280278582004004aa005ca0e00134eb98043923410022b262009b900009fa1700129dcb0023d1a4201ecd482013c0d80426caa002481f820086b40800a6d08020a085100f46f2011adee0022604d0404b4290807cbd2011e2b70202c9b10045457100260fb00407c4dc022b1e28044b1b80042369e201e48f0203a61900448cca0806c5c0008b46440212ed3808216ad08038f7e1016dc6c2027e0c804272b100833312f2b292723221f1813120e0b070300
                  else
                    0x7a5bd002a3af2009094dc009ce438800f12c10010cb01018a6b400abc071003503c002d07ac008c5b080105e590017dcf7002017b60085185c04086850010dff0100d39ec0091311c010d621802023350043d9c4200f83e8401c6b71003655b00443b2610008458403e5e10017a4910808ab4c080912c0400f6330800f761002e3162041a396000aeb6b0803f5f800447a44040b52c8009344d00117ac1080e1934100c9a3801120310041e7b9002df14e005a3e4840307728041f85f0083e2b410079290010c2a8a005ed45008bccbc011264f84018fab0012dc5e1003933302d2b2824231e1d1813100c0c0500
                else
                  if Nat.ble 29 page then
                    0x1930fc401d73100125d312002c80e2003589001068920045f5350028bad401040b0c023596784036bb4100533000208c75c20095a10017bb98100ab04a0112c86800a062f08025a2e020eee5e2010d39c020f470880129cb080085182007f194020df5088013714008f44020119d3d82013cd200416e6a08026dba005f91b40422abc04020eff1002f7c201014b8000800140017b6bf1006c5d8004c1cb04012ac990070b9f004c6fdc005376f04003655001767b6080c0632101010f400849a6801425e90100fb161001b6e8021b99204011ef6002b4e8a005492300124ff60044517b1003b3735322d282423201b15110d09060400
                  else
                    0x7ade3040cc04020103b84011bb3000112eda004ce3ce2004451c00be1fea007346108098d1e01108090201723e00424a9e10017788005e0db82035be88045812f004a42d0009032b0401a7fa80428f0b004130c2009ac050010715980108783002ce5a4005818840229f210804fe7d001456fe015d8d3420304f384054f2100290edc008b0c300084a130017922400489448008cbba40097b9f8021f058080b92502010547001100430026fc9e002d796a100eaea4009784f00127c36080da24e004214940236dbb08066522080c8d84200f578c100d41280457ea70083934322b2320201b1510100d0806010000
              else
                if Nat.ble 26 page then
                  if Nat.ble 27 page then
                    0x9744a005272a0022386d00143ae80023dbc02014e5500097b2800102387008f60ca0409035c010b3898807e7c5040c7e14008e8f8402197308102979e0040e0c20081295020187a78402521a0043990a1004f5c040007028017b511080ec01e005c9ec420117a7801206e10082c582010468c0403f15800150b6a0027fba201024df801154090805ec57002bcf901016086800b5d9a801693e40042513e01034abc01032fc00142ab1002cfd36008332f4403b372002619cd10066b7a1005795c0088b6482004d57004342f2c2a2928221d161412110e09080600
                  else
                    0x25edc80144c8d10050f2c0046ce2c200909d0047c97a002f476210199d38201c7350800bcab100114ba201154d880219630014141c00251d0c1006df882002fe98040201e002d3d4e00442010010824f8010c0b3080f016c005912e420310e98012cb6a00433258005c5228202810b0011ea7800434ab2010f83c40211d37a000b1d91001a8b6005c3584009436d80226a7700244fec081d3d4840391978015ea1e2004d26e0105e2c40139b93a00141f3002455e60084f4b82006e758010a1b608013984011589500085d57801062af020e79cc003c29dc402a1df001040d40023a352f28241f1b181715130e0c08070400
                else
                  if Nat.ble 25 page then
                    0x3d66a8016920600295ca6100e6d4c01098600010a1fe100f516e1016a330011de1700122fd300431d0c1011a448401d15d0013341c0023d1a6200288c8021ff588042711e004b185a1014e51402055cb0806e08e080c81360118b490022fda00400c02e0404130210019000402f03684054de1100515a40109d40400ba0918015ddd6004908e4008fbd5800997fd0026ce66004a32840083c5d40202f0d8010297a004fc976005abd24022d8de88041d4a0026d7e800982998009cbea80211dff002b32ea8013d06001240398803abd840036302c2b2624211c1a16110c0909070400
                  else
                    0x169ca420106fd004647900807280a008dd9b02004f8004047814002464da100832140089f8a0008cbb2002fe4f01013104c009e7b40203bc19008680d400400ed400b96698016ce6d400543a600858c44400a98a8405807208000efa010c076400824f180139d0f0024845a0088a30000862ac801759161007f77e008deb24401433e84017dd5100ef98e201b769402341f90015e108080b48e800562bd40227825001495630028edca1011a0b4201ecd900223d64004e9c3e10168f94202221280276ce81009aa2e08062ce000b66c80403c0da0042e9380084a978023d9df8024fd7d1008c3640088d66000bfe4484018ca20803f3d39342e292725211c100d0a06020200
            else
              if Nat.ble 20 page then
                if Nat.ble 22 page then
                  if Nat.ble 23 page then
                    0x1d11342035c26200310c00082654e0814769c013b8c880159d3f0029d034004336cc4034fc88803fc310086084000405554200079408077ad3400da9c20415efd0022fc5a8801e20c002399e02001cd24203672f8106a0d7008580902008fb840081fc58047ba92004a85021010ad18010877888000204002e5cc6080c6b4800916c200109aa010008bb2008bca8c010b6daa000240c004317820084f1e80804653001372790028870c100b886400bc68d0015b30a020a9ed60092d3a80099d6688069ca0002b106c01139cc402118570026239308045e800088867c008c786880123020803b3736322d2a26211c171411100e090500
                  else
                    0x742ad080e432a08175128201794200403ffe0040251e009af63c023360680808c78020d02a6011467b401397218026204f100a67c800320d4c02210b080167fa11005938c0800e5402022ac50202213a1001324c011eeeb000adfd1880399cc0026352420191eac0229fe980245d590047873600977e3808287ce8024e53800280a54080fac1c021cf95840227170021857e2010661c011e63b004761ff008cecd62019497c00a6aa80403e5e90047095e004ca4384032ec0040552e500269e32010cae2800a53fe8013858d0801da30100290cc02185b40022056800206f9c101bcc3c022b9792002ca5d08057706041e149000b8e4400163be1008413b3836312e2b27231b19120e0a070300
                else
                  if Nat.ble 21 page then
                    0x1c2ca4013693d8026ba88004a62628007247c00a96a08015255b100780e2100ad6142011d1e001178f7004bb916100cf74420112e780404991100c35d60093ab841024da48022ec800022ee88008453440236f448045e83300891806101021c8801cace8042e1a5080061ae011820504029cd4001531dc002aa1920107f36c203acb5801297cd080c86c010116998021ca9a88073f13080900540091327008113430400a21100411dfe008226500101ac90026b7c7080b79c801165150011b12b00110b6a020f714e20129d5c021e9d1801664a2002c0e9e0080b2700801527802450c20025d03810019a74013cdab801796ec0403f3a34302a23201e1c19110c0905020000
                  else
                    0x1eb7c42039053040569370024f8ec10022920200f68920011ea8100d744a2018717c20154480801f68308009abe20095ec800a4d1b801433770805ce540046810802017c08023cf8d004dece0081851a44009ea2040462d90025c1ae008759c800a06d5010670c51009c3ae1001ba5000bd15984019ff8004ae7520090236020150638807a56c004d30c2005a282c021f98a001395890024b928009919a0802e8809004b1091002b26241f1e1918151412110e0e0c090300
              else
                if Nat.ble 18 page then
                  if Nat.ble 19 page then
                    0x2e84b080506f420066538010c6ed04007300004de938100edcfc0414cf600172ade0088561600853af82037516880433ed08078c38101ef3a000b701480169490010b206c0113fd902020afe0106a3780807cb82100eb0b402108660101d2af100fa282101eb48801354c9040412b208035ece0404036820056ea010642310047de6a00414f05003094380154b070025ea9820045eec20369ae08072b180029a5fa010be2504003b290017c0f4004744fe1005c9a420039b20027d2cc0809f0822013208c201ebf10805c4f60022629a011eed4c00a292c8083840900859f7c01040b54020125e880002060803d3835322f29241d1a1615110d09070000
                  else
                    0x1b25b90009ab00407b64f002c1f58011b7dcc01319038405f82400854a48100a2e2c02136cd8401e8fb004fbd38011dec18042ca3680152a210806f0181014d170402456680120bab004bf9a200927aa4200dd0280412fe70020103a005ee490013d28080460c6c0027360c1008be9c200d9488025e1bd0027fe0810029d301001ba38047f9e20087e1b8200874e8020672d8015c4bb004b11d6010d9560201367400113d78004eb22a100a183440052f400179c4f0046aade004abd48201697582027a3800220114200e2a50400f56b00161aba002bc7ea2007f468008d0d4040161980083b3937302b28231d1915100d0a07060500
                else
                  if Nat.ble 17 page then
                    0x60227080a1760200eef90021b52a0403a59500856e02004a094c0116748840236c400433fde0202a114402e9c99005962d1009f152004925e440061eb8806259908040a78010b0f40200bd1d804555ed0808d660040ede6c021c06a0800f443400e1208005ba56820277328403097e080576da1011d050400ccec0405e42d10096214100f3788400fa7904013d370041260c008227702037fba8405ea5010074a3600432a8c203246f8404541c00258a3c005dc834402cab20014df5b004312d2a26211f1d1813110e0d0a06060300
                  else
                    0x3f15c001021a4100d4b1c004db32c008bb5f04015c47004dd298004ad998400413680206155002f8cca101b601000ae6d10025463b0028bef60043449c202da749005ad26080f853e04140e0400966f00010c10c008ff5d8101210f800abd8d0027a916004eefc81011dfe0011bbb8802204b9002ad33601095d1000b9b028046448600218e500081ad9c402123c801321ba004478ea080250a400ad9568044b398100864162003c090043ad5b80262d47100b26fc40124b34008a93b8020b5fe08032302c29282622201c1a1914120e0a0600
          else
            if Nat.ble 8 page then
              if Nat.ble 12 page then
                if Nat.ble 14 page then
                  if Nat.ble 15 page then
                    0xf176c02160398400790c80243aa90047aa24101f13081026477002374fb0804239e00987604403cb488016426e0083a7ec00861990100a55d0021032b0081ee78101a3cb401176108010a35210002e041019adc84012e2a8400990b100dbff40051f5c8021d8b080232a8b0803c51e00424564803314c80135aae0800a5c4101898f80099ca30017b09f0089d7e82012546002218a704028c0b0082223e009622342006ff480401b6b008fe5924018bc9c010662c0014df29080339781019f600022692c00133ed300434312f2b2a231f1c1613110b0805030100
                  else
                    0xf1dcc0058c7e4202b530802356a7004593540801775402262d5080477470025d6ae0042e30401032ef04003877004f58a40094490820253d00023e673100466648008a6f0020641288069689100cffd20099d454803c2a08406692304080a1c08098b880084fd1001015e0002bf6ee10083814020e99380109d6c080b1b4c004dd2080237cf9804502be1006143a201c14f90039cc00013db090027ac44004e6e8820121c890012f91008fcea2081ad67c203253e8025032a0046956a1009ee0008256848202d42c02053fb400574bfc2026556002482850048df4a00918690401384480401247010e75240418c8e800916590010a0ea002403a342d2a24201e1b1a1411100e0b0400
                else
                  if Nat.ble 13 page then
                    0x33620802638f7080be6080208473c010e3fb804769de400b8928201365b820085f78804f1130027a8c400854be400b10fe080046f8002b2542004a13a000bd50f00447633002ee5420054897440051b18406cab8080c7d520112e0740120bc508034b8c00250b1e0106eda400b8ec01004ec0310098cde0209ddec2032bb80043d1d6004652ae004b2db820073c50403636b00419b1600823d204025d2d00439ab10024f3ee011430a0021d44380128f2c0023c0520104bbb480020988404fa64004727f6100d0380200a7a28400edd2040dd226101a0c3402308f380415be20081aeca005bd3c8011ed260400c9f70023e393532302e2c29221e1916130d080300
                  else
                    0x22ba502009fd0004f8014040d3d0880161031001d72604031c60203cebe9006a8b8002af9100052152c01135d28021e6d1002716840800d790009afe29003259208044970011c398402310118404697e002640ae0099ba8d003264a0014d379002f2d1c005cb340021bcac0402fd7e008513aa101274cc01353e58046a6ed002c33e8005345f800bf34b0406afee0101fb9a10023c38023aeb680261d24008a16ae0205104001094fa0040fe0b200f68c8080d73fc402a66380419a44080312f2e2a24221f1b1813120e0a04030200
              else
                if Nat.ble 10 page then
                  if Nat.ble 11 page then
                    0x15da180224fbb80130e300102ce86008329304020eed00126e0c0801bd4a00432e8800bf04000165503080714a0800bf501001248f84020ce61004c1642008ed58010850a804088890800d2a8005e2f242039c410016a9531002eb1e100305c0020591c8407d14f004e258001144fc0401be2780826b6b0084bfa00047a16420214b288039afb0044448c009ea96000bae9e0021f15a0803dc0a009b52dc00b1d688025da40008a062e080b3b80200ae8208010c0c002cc1420052e25400a5aa68044787c0016cc7e0816f66880138fe8401be5700211656040e1800009215d8040b693100fff3c011749b4102b16b8405553b10095b8a0090a7d04004c1100459857004a26b4004d3d040218741840782c1002b445e008c5fbc2013e7504074f090804b46423c37312a27231c17131009050100
                  else
                    0x3fee30405ad171006a7f08008ba94400fab000405fb9004dc9b60108f3d4401fc738012757300261ef8005c6d00022a49e002500a0080794d60085715800bafe804074b7c080942b800495330011137d8027a35000257f76101d79b001248d78043657d008451241007a22402220768020793e080de7f8201e94ac011e8e604013181100bd41001132a780118b6488027e5800803422101e72a0023b7d0001668d9002a32b0005e9de0201b66b80423b781002e282624231e19181712100f0c07040300
                else
                  if Nat.ble 9 page then
                    0xfc370009b177c203321c0020edbc0040de621017a9580105fe400251f98002584fa0808bb74008c9860020fba604000da80099f1084028a4e804479380043f05a201627500424036804241dd002f70080093afd440191698012167300225e50041e2c7802261c28021db270802f8ba0104c940080100d8026fac208099caa0045d40c402e1cb0046e9540209562200903c78009e69d8026b5ad100d61f620185e30012f2b380223c7a080e2b3c005f39bc00ad703880448250047056a005bfedc01358a680164fb0004a6144400e4724009799e8400a78c080383331312b27241f1b191615110c0b0700
                  else
                    0xb4c0c00954058203256e8043bc7f00473736008968d0202bc8d0045156300249b500092d6e8401dcf08402ffe208046c7c004439bc20206af08030afe1000b3d0101ec6f04033d9200155f372001418a009f756840307ff8105d4ea0088bac4004f3788200eec58011b398020edc600815e24800abb888013d0251003531c0085038020041ea0046f25f040ac6440808efd0010a2450406c3a7008c457010118e3840166950806c01e002cd5b2020e5880201a2818022f26f004293ce0057ef6c00ac5d980255ce50206e5b8010b9c900100b1104078a9900465af2200c7f60101279e8017655c080da7780097c1b4012dcf02000c116008ba94a00954d7000921768040bfd700444423e3b36332f2f28211d19130d090400
            else
              if Nat.ble 4 page then
                if Nat.ble 6 page then
                  if Nat.ble 7 page then
                    0x167c0c20267838013093808047b6a1003cea8013176b0405975f10090d1a200851f900012a600277a4e002e29f400547790010b9bc8013e2610803a8ca0055d7d040112530047c859002caaea008dc1e02015d398011de52008b9b08401120a402173f18045730a100ad46a0055a4d82026c1104030972008f770c101855f0402ede60084608a0806e8e20089cd80202ad870024750108084d20004c525401181138807f95608052ebc008078800099eef8012c3bc0202f2f2a2524211f1d1b181515100a050200
                  else
                    0x717fa1000d32a02000240012067600412d7e010a7e921013500008115f98047f7c4004beaa800574e2420277470403c6b60041e004201e6f280137d118025656a4009d0d60089e22400822a58016a41e0208c3d0005052a40112d8504019ac400206bb2011fe79001314620013c4ad1000e038401acd98041c2fb8402c225002b5b02010d8ccc0105ad30807edf8400bc38800479eec02051ed00203993002c068e40172d38008aa338024d4710022d2a29282523211f19130f0c0904040100
                else
                  if Nat.ble 5 page then
                    0x7fd8c080819b0004ee6f401190bf81070e57200d7402100973580809f8300436ec00205967400445970023b4a6040531e40802be9800430d4c00b55a5004569a20102b1be0092e3f40096cb28402a3390024f47a081c4ca400b72d884040b72080568300055076d002771a900332bb01015e24011314e400a11000042f07508034836004517440136c038015f3c80808a04c2007dd78083d43400143866100440c00207c9bc10058070026902f080b899c010eb0390000055001572ba02037e1e1014ca94082146a8020a933080b944402142b1800a02680081e26f0083935312e2a2723231f1b16120d09070400
                  else
                    0xe1c7a100a7dd4008608c8016eaa100280c6c00426f080239abc0026eed910088c52010fa60c8015e318027ca6a002eaee2005f370400b8d350015e57c0025c8941009d1a400996ff00204f22008f175a2009e730012cc49801502ef004330021003c81040031b8040009f0002006f0005d425400906d20024e57610086efc0056ec18202d5ab80839d49100580a610076d7401053360046e6500029b93a100fa02c4018c54802241d0008d2c5a02167b7402282f10403e3b540047fc4100429f48025be90013c9f30407351e010bc50c402655c080291af0021a89400414a60403d92984051c320028d9d6008dd84c009ae3a80133197020403d3a35332e2c2a23211f19140e0a0600
              else
                if Nat.ble 2 page then
                  if Nat.ble 3 page then
                    0xfd694005662a40127c318802a913008abb06008aab7000941468406af3008057fd81001bb3402018198025f227002954a6100fd65c009767f00217bc902080ac2005bd82c012660788033883004469d601009358007e5050016d114080a667400546c000221624804199460082798600871d8c013fe180406ae1e080d5b8808199764009a634040278fc080dcc520056c59c01271b480147a3d0083f99e005fee600095ec980215ae50402a5b0801f4488201b289002796b2080cdcce0117add0202f08000422122008f64720410c79c0215dfc801133c1004d35440093334c201af5e00406df51003c3835312c2b26261f1e18130f0d080400
                  else
                    0xdfe18101a54b4011ffb20023feb00025cfec0082f8ac1038b24001541fc20025ca800402a78201ddf104020a1a004d7fbe0098f2ac0230c6800137f5a0082ef6c02011d6000a0ee30017c90b004c189a00940bf8011a3a680111791004fc02020175e84402aa5d8407c78e010e1692005b4a61002d60980136d700024e8f2005a76084030cc90401fd5a00237a80201f8fe420219f88804055d0027c788800a562802110880406f554008a247c0053f7080104d3e80108bd5002d30b00057f4d0012bbfb0021872c0800b11a201dfcf8802ce22004228461003e69e200422b40129b7180140af00043c3632302a292424211b17110c08070200
                else
                  if Nat.ble 1 page then
                    0x1bb28800b655b0404cee20105e3d2101012bc02128878045b5ed0046dbe2004cdf7440102268801ad28400f693e005dba1000a864c0021cb93004395d20044350c2002ff70040fc7d0081a2f61001700400b749c0101071d0018b0b400893cac2005b3980404316080eb046010c12442038b2c0046aace0407d2f0004ab2a4010881380142c79100625c610082090200c50d040418e10026a06801095fd4400d94f00404ee5008f1bbe080084c8013b73600175141008b10960111581002197db0801cf89080fa660009a140c400809d8400101e0023733312e2c252522201c1a15110c0a0400
                  else
                    0x753b3002dcc3a200fb644400ee612005a5480029cdb60049600c00841158805ef340806ef36005c92ac04256d40010aca7010153f40041af64008b4dd801519bc0089c8ee20071178010549a0807a3b0100975a8800fb750009bc038107330d004a8354800b9534400917380878c22040dc91600532a1c010ccea80213594080167620115bb3000a4fe78041d25a0021f09a009cbc4000b0c2b802201a1080322d6201287940112d37a007925d080e1c380417a2f000927f88045a92708082126100cc5c00095a208010d93100835312d2b2625211e1d19130f0b09050500

private def ct (index : ℕ) : ℕ :=
  let page := bucketPage (index / 16)
  let j := index % 16
  let lo := (page >>> (8 * j)) &&& 255
  let hi := (page >>> (8 * (j + 1))) &&& 255
  (page >>> (136 + 31 * lo)) &&& ((1 <<< (31 * (hi - lo))) - 1)


private def baselineDoubleCheck (table : ℕ → ℕ)
    (tagged : List Cell × ℕ) (d : List Cell) : Bool :=
  (placements d tagged.1).all fun c =>
    let b := d ++ c
    let mask := boardMask table b
    mask.testBit tagged.2 && rowBoundsCheck mask tagged.2 b

private def maskByKey (table : ℕ → ℕ) (key : ℕ) : ℕ :=
  packedBucketLookup (key / 8192) 16 (table (key % 8192))

private def doubleCheck (table : ℕ → ℕ)
    (tagged : List Cell × ℕ) (d : List Cell) : Bool :=
  if tagged.1 = [] then baselineDoubleCheck table tagged d
  else if d = [] then baselineDoubleCheck table tagged d
  else OMA.PolyominoCached.cachedCheck (maskByKey table)
    (fun b => multiBoundsCheck (boardMask table b) b) tagged d

private theorem doubleCheck_eq (table : ℕ → ℕ) (tagged : List Cell × ℕ) (d : List Cell) :
    doubleCheck table tagged d = baselineDoubleCheck table tagged d := by
  unfold doubleCheck
  split
  · rfl
  · rename_i htagged
    split
    · rfl
    · rename_i hd
      exact (OMA.PolyominoCached.cached_eq (maskByKey table)
        (fun b => multiBoundsCheck (boardMask table b) b) tagged d htagged hd).symm

private lemma rowCheck_from_doubles (table : ℕ → ℕ) (tagged : List Cell × ℕ)
    (ds : List (List Cell)) (he : compactDoubles tagged.1 = ds)
    (h : ds.all (doubleCheck table tagged) = true) : packedRowCheck table tagged = true := by
  unfold packedRowCheck compactTriples
  rw [he]
  simp only [List.all_flatMap, List.all_map, Function.comp_def]
  rw [show doubleCheck table tagged = baselineDoubleCheck table tagged from
    funext (doubleCheck_eq table tagged)] at h
  exact h

private def ds0 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(1,6),(1,7)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,8)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0),(3,0),(4,0)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1),(3,1),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2),(3,2),(4,2),(5,2)],
]
private def m0 := (pentominoes.zipIdx)[0]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he0 : PLift (compactDoubles m0.1 = ds0) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_0 : PLift (doubleCheck ct m0 ds0[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_1 : PLift (doubleCheck ct m0 ds0[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_2 : PLift (doubleCheck ct m0 ds0[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_3 : PLift (doubleCheck ct m0 ds0[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_4 : PLift (doubleCheck ct m0 ds0[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_5 : PLift (doubleCheck ct m0 ds0[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_6 : PLift (doubleCheck ct m0 ds0[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_7 : PLift (doubleCheck ct m0 ds0[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h0_8 : PLift (doubleCheck ct m0 ds0[8]! = true) := ⟨by decide +kernel⟩
private theorem r0 : packedRowCheck ct m0 = true := by
  apply rowCheck_from_doubles _ _ _ he0.down
  have eq : ds0 = [ds0[0]!, ds0[1]!, ds0[2]!, ds0[3]!, ds0[4]!, ds0[5]!, ds0[6]!, ds0[7]!, ds0[8]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h0_0.down, h0_1.down, h0_2.down, h0_3.down, h0_4.down, h0_5.down, h0_6.down, h0_7.down, h0_8.down]

private def ds1 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(1,4),(1,5),(2,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(1,5),(1,6),(2,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,2),(3,0),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,1),(2,2),(2,3),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,2),(2,3),(2,4),(2,5),(3,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,5),(2,6),(3,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(1,7),(2,7)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,5),(2,6),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,3),(1,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(1,7),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,2),(2,3),(2,4),(2,5),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(1,4),(1,5),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,1),(2,2),(2,3),(2,4),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(1,5),(1,6),(2,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,7)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2),(4,2)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2),(5,2)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(4,2),(5,2),(6,2)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2),(5,1),(6,1),(7,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,3),(2,4),(2,5),(2,6)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(1,5),(1,6),(1,7)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,3),(3,0),(3,3)],
  [(0,1),(1,1),(2,1),(3,0),(3,1),(3,2),(3,3),(4,2),(5,2),(6,2)],
  [(0,1),(1,1),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(4,2),(5,2)],
  [(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(3,3)],
  [(0,1),(1,1),(2,1),(3,0),(3,1),(4,1),(4,2),(5,1),(6,1),(7,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(1,6),(1,7)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,5),(1,0),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(3,2),(4,2),(5,2),(5,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,6),(1,0),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,2),(5,2),(6,2),(6,3)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(7,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3),(3,4),(3,5),(3,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,4),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1),(3,1),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,1),(3,1),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,3),(3,3),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,2),(2,0),(3,0)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,5),(3,1)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,5)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(3,4),(3,5),(4,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,5),(3,5),(4,5)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2),(4,3),(4,4),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(2,1),(3,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,2),(3,1)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2)],
  [(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(3,4),(3,5),(4,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,2),(3,2),(4,2)],
  [(0,0),(0,1),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(3,0),(3,1)],
  [(0,0),(0,1),(1,1),(1,5),(2,1),(2,2),(2,3),(2,4),(2,5),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,4),(3,4),(4,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(2,4),(3,4),(3,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,3),(3,3),(4,3),(4,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,5),(2,0),(3,0)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,3),(4,3),(5,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(3,1),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,4),(3,4),(4,4)],
  [(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(3,1),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(3,1)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(2,4),(2,5),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,4),(3,4),(3,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(3,1),(4,0),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(3,2),(4,1),(4,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(2,0),(3,0),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(3,4),(4,4),(4,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3),(4,3),(5,3),(5,4)],
]
private def m1 := (pentominoes.zipIdx)[1]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he1 : PLift (compactDoubles m1.1 = ds1) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_0 : PLift (doubleCheck ct m1 ds1[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_1 : PLift (doubleCheck ct m1 ds1[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_2 : PLift (doubleCheck ct m1 ds1[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_3 : PLift (doubleCheck ct m1 ds1[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_4 : PLift (doubleCheck ct m1 ds1[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_5 : PLift (doubleCheck ct m1 ds1[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_6 : PLift (doubleCheck ct m1 ds1[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_7 : PLift (doubleCheck ct m1 ds1[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_8 : PLift (doubleCheck ct m1 ds1[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_9 : PLift (doubleCheck ct m1 ds1[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_10 : PLift (doubleCheck ct m1 ds1[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_11 : PLift (doubleCheck ct m1 ds1[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_12 : PLift (doubleCheck ct m1 ds1[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_13 : PLift (doubleCheck ct m1 ds1[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_14 : PLift (doubleCheck ct m1 ds1[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_15 : PLift (doubleCheck ct m1 ds1[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_16 : PLift (doubleCheck ct m1 ds1[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_17 : PLift (doubleCheck ct m1 ds1[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_18 : PLift (doubleCheck ct m1 ds1[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_19 : PLift (doubleCheck ct m1 ds1[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_20 : PLift (doubleCheck ct m1 ds1[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_21 : PLift (doubleCheck ct m1 ds1[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_22 : PLift (doubleCheck ct m1 ds1[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_23 : PLift (doubleCheck ct m1 ds1[23]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_24 : PLift (doubleCheck ct m1 ds1[24]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_25 : PLift (doubleCheck ct m1 ds1[25]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_26 : PLift (doubleCheck ct m1 ds1[26]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_27 : PLift (doubleCheck ct m1 ds1[27]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_28 : PLift (doubleCheck ct m1 ds1[28]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_29 : PLift (doubleCheck ct m1 ds1[29]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_30 : PLift (doubleCheck ct m1 ds1[30]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_31 : PLift (doubleCheck ct m1 ds1[31]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_32 : PLift (doubleCheck ct m1 ds1[32]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_33 : PLift (doubleCheck ct m1 ds1[33]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_34 : PLift (doubleCheck ct m1 ds1[34]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_35 : PLift (doubleCheck ct m1 ds1[35]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_36 : PLift (doubleCheck ct m1 ds1[36]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_37 : PLift (doubleCheck ct m1 ds1[37]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_38 : PLift (doubleCheck ct m1 ds1[38]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_39 : PLift (doubleCheck ct m1 ds1[39]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_40 : PLift (doubleCheck ct m1 ds1[40]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_41 : PLift (doubleCheck ct m1 ds1[41]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_42 : PLift (doubleCheck ct m1 ds1[42]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_43 : PLift (doubleCheck ct m1 ds1[43]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_44 : PLift (doubleCheck ct m1 ds1[44]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_45 : PLift (doubleCheck ct m1 ds1[45]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_46 : PLift (doubleCheck ct m1 ds1[46]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_47 : PLift (doubleCheck ct m1 ds1[47]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_48 : PLift (doubleCheck ct m1 ds1[48]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_49 : PLift (doubleCheck ct m1 ds1[49]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_50 : PLift (doubleCheck ct m1 ds1[50]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_51 : PLift (doubleCheck ct m1 ds1[51]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_52 : PLift (doubleCheck ct m1 ds1[52]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_53 : PLift (doubleCheck ct m1 ds1[53]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_54 : PLift (doubleCheck ct m1 ds1[54]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_55 : PLift (doubleCheck ct m1 ds1[55]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_56 : PLift (doubleCheck ct m1 ds1[56]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_57 : PLift (doubleCheck ct m1 ds1[57]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_58 : PLift (doubleCheck ct m1 ds1[58]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_59 : PLift (doubleCheck ct m1 ds1[59]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_60 : PLift (doubleCheck ct m1 ds1[60]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_61 : PLift (doubleCheck ct m1 ds1[61]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_62 : PLift (doubleCheck ct m1 ds1[62]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_63 : PLift (doubleCheck ct m1 ds1[63]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_64 : PLift (doubleCheck ct m1 ds1[64]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_65 : PLift (doubleCheck ct m1 ds1[65]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_66 : PLift (doubleCheck ct m1 ds1[66]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_67 : PLift (doubleCheck ct m1 ds1[67]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_68 : PLift (doubleCheck ct m1 ds1[68]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_69 : PLift (doubleCheck ct m1 ds1[69]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_70 : PLift (doubleCheck ct m1 ds1[70]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_71 : PLift (doubleCheck ct m1 ds1[71]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_72 : PLift (doubleCheck ct m1 ds1[72]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_73 : PLift (doubleCheck ct m1 ds1[73]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_74 : PLift (doubleCheck ct m1 ds1[74]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_75 : PLift (doubleCheck ct m1 ds1[75]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_76 : PLift (doubleCheck ct m1 ds1[76]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_77 : PLift (doubleCheck ct m1 ds1[77]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_78 : PLift (doubleCheck ct m1 ds1[78]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_79 : PLift (doubleCheck ct m1 ds1[79]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_80 : PLift (doubleCheck ct m1 ds1[80]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_81 : PLift (doubleCheck ct m1 ds1[81]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h1_82 : PLift (doubleCheck ct m1 ds1[82]! = true) := ⟨by decide +kernel⟩
private theorem r1 : packedRowCheck ct m1 = true := by
  apply rowCheck_from_doubles _ _ _ he1.down
  have eq : ds1 = [ds1[0]!, ds1[1]!, ds1[2]!, ds1[3]!, ds1[4]!, ds1[5]!, ds1[6]!, ds1[7]!, ds1[8]!, ds1[9]!, ds1[10]!, ds1[11]!, ds1[12]!, ds1[13]!, ds1[14]!, ds1[15]!, ds1[16]!, ds1[17]!, ds1[18]!, ds1[19]!, ds1[20]!, ds1[21]!, ds1[22]!, ds1[23]!, ds1[24]!, ds1[25]!, ds1[26]!, ds1[27]!, ds1[28]!, ds1[29]!, ds1[30]!, ds1[31]!, ds1[32]!, ds1[33]!, ds1[34]!, ds1[35]!, ds1[36]!, ds1[37]!, ds1[38]!, ds1[39]!, ds1[40]!, ds1[41]!, ds1[42]!, ds1[43]!, ds1[44]!, ds1[45]!, ds1[46]!, ds1[47]!, ds1[48]!, ds1[49]!, ds1[50]!, ds1[51]!, ds1[52]!, ds1[53]!, ds1[54]!, ds1[55]!, ds1[56]!, ds1[57]!, ds1[58]!, ds1[59]!, ds1[60]!, ds1[61]!, ds1[62]!, ds1[63]!, ds1[64]!, ds1[65]!, ds1[66]!, ds1[67]!, ds1[68]!, ds1[69]!, ds1[70]!, ds1[71]!, ds1[72]!, ds1[73]!, ds1[74]!, ds1[75]!, ds1[76]!, ds1[77]!, ds1[78]!, ds1[79]!, ds1[80]!, ds1[81]!, ds1[82]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h1_0.down, h1_1.down, h1_2.down, h1_3.down, h1_4.down, h1_5.down, h1_6.down, h1_7.down, h1_8.down, h1_9.down, h1_10.down, h1_11.down, h1_12.down, h1_13.down, h1_14.down, h1_15.down, h1_16.down, h1_17.down, h1_18.down, h1_19.down, h1_20.down, h1_21.down, h1_22.down, h1_23.down, h1_24.down, h1_25.down, h1_26.down, h1_27.down, h1_28.down, h1_29.down, h1_30.down, h1_31.down, h1_32.down, h1_33.down, h1_34.down, h1_35.down, h1_36.down, h1_37.down, h1_38.down, h1_39.down, h1_40.down, h1_41.down, h1_42.down, h1_43.down, h1_44.down, h1_45.down, h1_46.down, h1_47.down, h1_48.down, h1_49.down, h1_50.down, h1_51.down, h1_52.down, h1_53.down, h1_54.down, h1_55.down, h1_56.down, h1_57.down, h1_58.down, h1_59.down, h1_60.down, h1_61.down, h1_62.down, h1_63.down, h1_64.down, h1_65.down, h1_66.down, h1_67.down, h1_68.down, h1_69.down, h1_70.down, h1_71.down, h1_72.down, h1_73.down, h1_74.down, h1_75.down, h1_76.down, h1_77.down, h1_78.down, h1_79.down, h1_80.down, h1_81.down, h1_82.down]

private def ds2 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(1,5),(1,6),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(2,2),(2,3),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(2,2),(2,3),(2,4),(2,5),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(1,5),(1,6),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2),(2,3),(2,4)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5),(3,3)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,2),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,0),(3,1),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5)],
  [(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3),(5,2),(6,2)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2),(5,2)],
  [(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,1),(1,1),(2,0),(2,1),(3,1),(4,1),(5,1),(5,2),(6,1),(7,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,5),(1,1),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,5)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,6)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(2,2),(3,1),(3,2),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0),(3,0)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,4),(1,5),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(3,1),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,3),(2,4),(3,3),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(3,2),(4,1),(5,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,4),(3,1)],
  [(0,1),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,4),(3,3),(4,3)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(4,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5),(2,4),(3,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,3),(3,1)],
  [(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(3,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(3,3),(3,4),(4,3),(5,3)],
  [(0,1),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2),(3,1),(4,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(4,1),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(2,0),(2,1),(3,0)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3),(2,0),(3,0)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,4),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(3,0),(3,1),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,3),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(4,1),(4,2),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,0),(3,1),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(3,3),(3,4),(4,3)],
  [(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(3,3),(3,4),(3,5),(4,3)],
  [(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(3,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,1),(3,2),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(3,1),(3,2),(4,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,0),(2,1),(3,0)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(4,0),(4,1),(5,1)],
]
private def m2 := (pentominoes.zipIdx)[2]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he2 : PLift (compactDoubles m2.1 = ds2) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_0 : PLift (doubleCheck ct m2 ds2[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_1 : PLift (doubleCheck ct m2 ds2[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_2 : PLift (doubleCheck ct m2 ds2[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_3 : PLift (doubleCheck ct m2 ds2[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_4 : PLift (doubleCheck ct m2 ds2[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_5 : PLift (doubleCheck ct m2 ds2[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_6 : PLift (doubleCheck ct m2 ds2[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_7 : PLift (doubleCheck ct m2 ds2[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_8 : PLift (doubleCheck ct m2 ds2[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_9 : PLift (doubleCheck ct m2 ds2[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_10 : PLift (doubleCheck ct m2 ds2[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_11 : PLift (doubleCheck ct m2 ds2[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_12 : PLift (doubleCheck ct m2 ds2[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_13 : PLift (doubleCheck ct m2 ds2[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_14 : PLift (doubleCheck ct m2 ds2[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_15 : PLift (doubleCheck ct m2 ds2[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_16 : PLift (doubleCheck ct m2 ds2[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_17 : PLift (doubleCheck ct m2 ds2[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_18 : PLift (doubleCheck ct m2 ds2[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_19 : PLift (doubleCheck ct m2 ds2[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_20 : PLift (doubleCheck ct m2 ds2[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_21 : PLift (doubleCheck ct m2 ds2[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_22 : PLift (doubleCheck ct m2 ds2[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_23 : PLift (doubleCheck ct m2 ds2[23]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_24 : PLift (doubleCheck ct m2 ds2[24]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_25 : PLift (doubleCheck ct m2 ds2[25]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_26 : PLift (doubleCheck ct m2 ds2[26]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_27 : PLift (doubleCheck ct m2 ds2[27]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_28 : PLift (doubleCheck ct m2 ds2[28]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_29 : PLift (doubleCheck ct m2 ds2[29]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_30 : PLift (doubleCheck ct m2 ds2[30]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_31 : PLift (doubleCheck ct m2 ds2[31]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_32 : PLift (doubleCheck ct m2 ds2[32]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_33 : PLift (doubleCheck ct m2 ds2[33]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_34 : PLift (doubleCheck ct m2 ds2[34]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_35 : PLift (doubleCheck ct m2 ds2[35]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_36 : PLift (doubleCheck ct m2 ds2[36]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_37 : PLift (doubleCheck ct m2 ds2[37]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_38 : PLift (doubleCheck ct m2 ds2[38]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_39 : PLift (doubleCheck ct m2 ds2[39]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_40 : PLift (doubleCheck ct m2 ds2[40]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_41 : PLift (doubleCheck ct m2 ds2[41]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_42 : PLift (doubleCheck ct m2 ds2[42]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_43 : PLift (doubleCheck ct m2 ds2[43]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_44 : PLift (doubleCheck ct m2 ds2[44]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_45 : PLift (doubleCheck ct m2 ds2[45]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_46 : PLift (doubleCheck ct m2 ds2[46]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_47 : PLift (doubleCheck ct m2 ds2[47]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_48 : PLift (doubleCheck ct m2 ds2[48]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_49 : PLift (doubleCheck ct m2 ds2[49]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_50 : PLift (doubleCheck ct m2 ds2[50]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_51 : PLift (doubleCheck ct m2 ds2[51]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_52 : PLift (doubleCheck ct m2 ds2[52]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_53 : PLift (doubleCheck ct m2 ds2[53]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_54 : PLift (doubleCheck ct m2 ds2[54]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_55 : PLift (doubleCheck ct m2 ds2[55]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_56 : PLift (doubleCheck ct m2 ds2[56]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_57 : PLift (doubleCheck ct m2 ds2[57]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_58 : PLift (doubleCheck ct m2 ds2[58]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_59 : PLift (doubleCheck ct m2 ds2[59]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_60 : PLift (doubleCheck ct m2 ds2[60]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_61 : PLift (doubleCheck ct m2 ds2[61]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_62 : PLift (doubleCheck ct m2 ds2[62]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_63 : PLift (doubleCheck ct m2 ds2[63]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_64 : PLift (doubleCheck ct m2 ds2[64]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_65 : PLift (doubleCheck ct m2 ds2[65]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_66 : PLift (doubleCheck ct m2 ds2[66]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_67 : PLift (doubleCheck ct m2 ds2[67]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_68 : PLift (doubleCheck ct m2 ds2[68]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_69 : PLift (doubleCheck ct m2 ds2[69]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_70 : PLift (doubleCheck ct m2 ds2[70]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_71 : PLift (doubleCheck ct m2 ds2[71]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_72 : PLift (doubleCheck ct m2 ds2[72]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h2_73 : PLift (doubleCheck ct m2 ds2[73]! = true) := ⟨by decide +kernel⟩
private theorem r2 : packedRowCheck ct m2 = true := by
  apply rowCheck_from_doubles _ _ _ he2.down
  have eq : ds2 = [ds2[0]!, ds2[1]!, ds2[2]!, ds2[3]!, ds2[4]!, ds2[5]!, ds2[6]!, ds2[7]!, ds2[8]!, ds2[9]!, ds2[10]!, ds2[11]!, ds2[12]!, ds2[13]!, ds2[14]!, ds2[15]!, ds2[16]!, ds2[17]!, ds2[18]!, ds2[19]!, ds2[20]!, ds2[21]!, ds2[22]!, ds2[23]!, ds2[24]!, ds2[25]!, ds2[26]!, ds2[27]!, ds2[28]!, ds2[29]!, ds2[30]!, ds2[31]!, ds2[32]!, ds2[33]!, ds2[34]!, ds2[35]!, ds2[36]!, ds2[37]!, ds2[38]!, ds2[39]!, ds2[40]!, ds2[41]!, ds2[42]!, ds2[43]!, ds2[44]!, ds2[45]!, ds2[46]!, ds2[47]!, ds2[48]!, ds2[49]!, ds2[50]!, ds2[51]!, ds2[52]!, ds2[53]!, ds2[54]!, ds2[55]!, ds2[56]!, ds2[57]!, ds2[58]!, ds2[59]!, ds2[60]!, ds2[61]!, ds2[62]!, ds2[63]!, ds2[64]!, ds2[65]!, ds2[66]!, ds2[67]!, ds2[68]!, ds2[69]!, ds2[70]!, ds2[71]!, ds2[72]!, ds2[73]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h2_0.down, h2_1.down, h2_2.down, h2_3.down, h2_4.down, h2_5.down, h2_6.down, h2_7.down, h2_8.down, h2_9.down, h2_10.down, h2_11.down, h2_12.down, h2_13.down, h2_14.down, h2_15.down, h2_16.down, h2_17.down, h2_18.down, h2_19.down, h2_20.down, h2_21.down, h2_22.down, h2_23.down, h2_24.down, h2_25.down, h2_26.down, h2_27.down, h2_28.down, h2_29.down, h2_30.down, h2_31.down, h2_32.down, h2_33.down, h2_34.down, h2_35.down, h2_36.down, h2_37.down, h2_38.down, h2_39.down, h2_40.down, h2_41.down, h2_42.down, h2_43.down, h2_44.down, h2_45.down, h2_46.down, h2_47.down, h2_48.down, h2_49.down, h2_50.down, h2_51.down, h2_52.down, h2_53.down, h2_54.down, h2_55.down, h2_56.down, h2_57.down, h2_58.down, h2_59.down, h2_60.down, h2_61.down, h2_62.down, h2_63.down, h2_64.down, h2_65.down, h2_66.down, h2_67.down, h2_68.down, h2_69.down, h2_70.down, h2_71.down, h2_72.down, h2_73.down]

private def ds3 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,3),(1,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2),(3,3)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3),(3,4)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,0),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4),(2,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,0)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,1),(3,2),(4,1)],
  [(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,1)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(4,2)],
  [(0,0),(0,1),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4),(2,0)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(3,2),(4,1),(4,2)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(4,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,4),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,2),(3,3),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,0),(3,1),(4,0),(4,1)],
]
private def m3 := (pentominoes.zipIdx)[3]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he3 : PLift (compactDoubles m3.1 = ds3) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_0 : PLift (doubleCheck ct m3 ds3[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_1 : PLift (doubleCheck ct m3 ds3[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_2 : PLift (doubleCheck ct m3 ds3[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_3 : PLift (doubleCheck ct m3 ds3[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_4 : PLift (doubleCheck ct m3 ds3[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_5 : PLift (doubleCheck ct m3 ds3[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_6 : PLift (doubleCheck ct m3 ds3[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_7 : PLift (doubleCheck ct m3 ds3[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_8 : PLift (doubleCheck ct m3 ds3[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_9 : PLift (doubleCheck ct m3 ds3[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_10 : PLift (doubleCheck ct m3 ds3[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_11 : PLift (doubleCheck ct m3 ds3[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_12 : PLift (doubleCheck ct m3 ds3[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_13 : PLift (doubleCheck ct m3 ds3[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_14 : PLift (doubleCheck ct m3 ds3[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_15 : PLift (doubleCheck ct m3 ds3[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_16 : PLift (doubleCheck ct m3 ds3[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_17 : PLift (doubleCheck ct m3 ds3[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_18 : PLift (doubleCheck ct m3 ds3[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_19 : PLift (doubleCheck ct m3 ds3[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_20 : PLift (doubleCheck ct m3 ds3[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_21 : PLift (doubleCheck ct m3 ds3[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_22 : PLift (doubleCheck ct m3 ds3[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_23 : PLift (doubleCheck ct m3 ds3[23]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_24 : PLift (doubleCheck ct m3 ds3[24]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_25 : PLift (doubleCheck ct m3 ds3[25]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_26 : PLift (doubleCheck ct m3 ds3[26]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_27 : PLift (doubleCheck ct m3 ds3[27]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_28 : PLift (doubleCheck ct m3 ds3[28]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_29 : PLift (doubleCheck ct m3 ds3[29]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_30 : PLift (doubleCheck ct m3 ds3[30]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_31 : PLift (doubleCheck ct m3 ds3[31]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_32 : PLift (doubleCheck ct m3 ds3[32]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_33 : PLift (doubleCheck ct m3 ds3[33]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_34 : PLift (doubleCheck ct m3 ds3[34]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_35 : PLift (doubleCheck ct m3 ds3[35]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_36 : PLift (doubleCheck ct m3 ds3[36]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_37 : PLift (doubleCheck ct m3 ds3[37]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_38 : PLift (doubleCheck ct m3 ds3[38]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_39 : PLift (doubleCheck ct m3 ds3[39]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_40 : PLift (doubleCheck ct m3 ds3[40]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_41 : PLift (doubleCheck ct m3 ds3[41]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_42 : PLift (doubleCheck ct m3 ds3[42]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_43 : PLift (doubleCheck ct m3 ds3[43]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_44 : PLift (doubleCheck ct m3 ds3[44]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_45 : PLift (doubleCheck ct m3 ds3[45]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_46 : PLift (doubleCheck ct m3 ds3[46]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_47 : PLift (doubleCheck ct m3 ds3[47]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_48 : PLift (doubleCheck ct m3 ds3[48]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_49 : PLift (doubleCheck ct m3 ds3[49]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_50 : PLift (doubleCheck ct m3 ds3[50]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_51 : PLift (doubleCheck ct m3 ds3[51]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_52 : PLift (doubleCheck ct m3 ds3[52]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_53 : PLift (doubleCheck ct m3 ds3[53]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_54 : PLift (doubleCheck ct m3 ds3[54]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_55 : PLift (doubleCheck ct m3 ds3[55]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_56 : PLift (doubleCheck ct m3 ds3[56]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_57 : PLift (doubleCheck ct m3 ds3[57]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_58 : PLift (doubleCheck ct m3 ds3[58]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_59 : PLift (doubleCheck ct m3 ds3[59]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_60 : PLift (doubleCheck ct m3 ds3[60]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_61 : PLift (doubleCheck ct m3 ds3[61]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_62 : PLift (doubleCheck ct m3 ds3[62]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h3_63 : PLift (doubleCheck ct m3 ds3[63]! = true) := ⟨by decide +kernel⟩
private theorem r3 : packedRowCheck ct m3 = true := by
  apply rowCheck_from_doubles _ _ _ he3.down
  have eq : ds3 = [ds3[0]!, ds3[1]!, ds3[2]!, ds3[3]!, ds3[4]!, ds3[5]!, ds3[6]!, ds3[7]!, ds3[8]!, ds3[9]!, ds3[10]!, ds3[11]!, ds3[12]!, ds3[13]!, ds3[14]!, ds3[15]!, ds3[16]!, ds3[17]!, ds3[18]!, ds3[19]!, ds3[20]!, ds3[21]!, ds3[22]!, ds3[23]!, ds3[24]!, ds3[25]!, ds3[26]!, ds3[27]!, ds3[28]!, ds3[29]!, ds3[30]!, ds3[31]!, ds3[32]!, ds3[33]!, ds3[34]!, ds3[35]!, ds3[36]!, ds3[37]!, ds3[38]!, ds3[39]!, ds3[40]!, ds3[41]!, ds3[42]!, ds3[43]!, ds3[44]!, ds3[45]!, ds3[46]!, ds3[47]!, ds3[48]!, ds3[49]!, ds3[50]!, ds3[51]!, ds3[52]!, ds3[53]!, ds3[54]!, ds3[55]!, ds3[56]!, ds3[57]!, ds3[58]!, ds3[59]!, ds3[60]!, ds3[61]!, ds3[62]!, ds3[63]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h3_0.down, h3_1.down, h3_2.down, h3_3.down, h3_4.down, h3_5.down, h3_6.down, h3_7.down, h3_8.down, h3_9.down, h3_10.down, h3_11.down, h3_12.down, h3_13.down, h3_14.down, h3_15.down, h3_16.down, h3_17.down, h3_18.down, h3_19.down, h3_20.down, h3_21.down, h3_22.down, h3_23.down, h3_24.down, h3_25.down, h3_26.down, h3_27.down, h3_28.down, h3_29.down, h3_30.down, h3_31.down, h3_32.down, h3_33.down, h3_34.down, h3_35.down, h3_36.down, h3_37.down, h3_38.down, h3_39.down, h3_40.down, h3_41.down, h3_42.down, h3_43.down, h3_44.down, h3_45.down, h3_46.down, h3_47.down, h3_48.down, h3_49.down, h3_50.down, h3_51.down, h3_52.down, h3_53.down, h3_54.down, h3_55.down, h3_56.down, h3_57.down, h3_58.down, h3_59.down, h3_60.down, h3_61.down, h3_62.down, h3_63.down]

private def ds4 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(2,4),(3,2),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,2),(1,3),(1,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,1),(2,2),(2,3),(3,1),(3,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3)],
  [(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1),(5,1),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,5),(1,0),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,4),(3,2),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,3),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,4),(2,0),(2,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(0,4),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1)],
  [(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(2,4),(3,2),(3,4)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,4),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(0,4),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1)],
]
private def m4 := (pentominoes.zipIdx)[4]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he4 : PLift (compactDoubles m4.1 = ds4) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_0 : PLift (doubleCheck ct m4 ds4[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_1 : PLift (doubleCheck ct m4 ds4[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_2 : PLift (doubleCheck ct m4 ds4[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_3 : PLift (doubleCheck ct m4 ds4[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_4 : PLift (doubleCheck ct m4 ds4[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_5 : PLift (doubleCheck ct m4 ds4[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_6 : PLift (doubleCheck ct m4 ds4[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_7 : PLift (doubleCheck ct m4 ds4[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_8 : PLift (doubleCheck ct m4 ds4[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_9 : PLift (doubleCheck ct m4 ds4[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_10 : PLift (doubleCheck ct m4 ds4[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_11 : PLift (doubleCheck ct m4 ds4[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_12 : PLift (doubleCheck ct m4 ds4[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_13 : PLift (doubleCheck ct m4 ds4[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_14 : PLift (doubleCheck ct m4 ds4[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_15 : PLift (doubleCheck ct m4 ds4[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_16 : PLift (doubleCheck ct m4 ds4[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_17 : PLift (doubleCheck ct m4 ds4[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_18 : PLift (doubleCheck ct m4 ds4[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_19 : PLift (doubleCheck ct m4 ds4[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_20 : PLift (doubleCheck ct m4 ds4[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h4_21 : PLift (doubleCheck ct m4 ds4[21]! = true) := ⟨by decide +kernel⟩
private theorem r4 : packedRowCheck ct m4 = true := by
  apply rowCheck_from_doubles _ _ _ he4.down
  have eq : ds4 = [ds4[0]!, ds4[1]!, ds4[2]!, ds4[3]!, ds4[4]!, ds4[5]!, ds4[6]!, ds4[7]!, ds4[8]!, ds4[9]!, ds4[10]!, ds4[11]!, ds4[12]!, ds4[13]!, ds4[14]!, ds4[15]!, ds4[16]!, ds4[17]!, ds4[18]!, ds4[19]!, ds4[20]!, ds4[21]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h4_0.down, h4_1.down, h4_2.down, h4_3.down, h4_4.down, h4_5.down, h4_6.down, h4_7.down, h4_8.down, h4_9.down, h4_10.down, h4_11.down, h4_12.down, h4_13.down, h4_14.down, h4_15.down, h4_16.down, h4_17.down, h4_18.down, h4_19.down, h4_20.down, h4_21.down]

private def ds5 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,0),(2,2),(3,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,3),(2,0),(2,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,2),(2,5),(3,5)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(2,5),(3,5),(4,5)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(3,4),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(2,5),(3,3),(4,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(3,1),(3,2),(3,3),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,0),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,5),(2,0),(2,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2),(3,2),(3,3),(3,4)],
  [(0,2),(1,2),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,3),(4,3)],
  [(0,1),(1,1),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(3,3),(3,4),(3,5)],
  [(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(3,1),(4,1),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3),(4,3),(4,4),(4,5)],
  [(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(5,3),(5,4)],
]
private def m5 := (pentominoes.zipIdx)[5]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he5 : PLift (compactDoubles m5.1 = ds5) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_0 : PLift (doubleCheck ct m5 ds5[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_1 : PLift (doubleCheck ct m5 ds5[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_2 : PLift (doubleCheck ct m5 ds5[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_3 : PLift (doubleCheck ct m5 ds5[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_4 : PLift (doubleCheck ct m5 ds5[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_5 : PLift (doubleCheck ct m5 ds5[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_6 : PLift (doubleCheck ct m5 ds5[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_7 : PLift (doubleCheck ct m5 ds5[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_8 : PLift (doubleCheck ct m5 ds5[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_9 : PLift (doubleCheck ct m5 ds5[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_10 : PLift (doubleCheck ct m5 ds5[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_11 : PLift (doubleCheck ct m5 ds5[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_12 : PLift (doubleCheck ct m5 ds5[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_13 : PLift (doubleCheck ct m5 ds5[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_14 : PLift (doubleCheck ct m5 ds5[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_15 : PLift (doubleCheck ct m5 ds5[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_16 : PLift (doubleCheck ct m5 ds5[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_17 : PLift (doubleCheck ct m5 ds5[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_18 : PLift (doubleCheck ct m5 ds5[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_19 : PLift (doubleCheck ct m5 ds5[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_20 : PLift (doubleCheck ct m5 ds5[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_21 : PLift (doubleCheck ct m5 ds5[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_22 : PLift (doubleCheck ct m5 ds5[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h5_23 : PLift (doubleCheck ct m5 ds5[23]! = true) := ⟨by decide +kernel⟩
private theorem r5 : packedRowCheck ct m5 = true := by
  apply rowCheck_from_doubles _ _ _ he5.down
  have eq : ds5 = [ds5[0]!, ds5[1]!, ds5[2]!, ds5[3]!, ds5[4]!, ds5[5]!, ds5[6]!, ds5[7]!, ds5[8]!, ds5[9]!, ds5[10]!, ds5[11]!, ds5[12]!, ds5[13]!, ds5[14]!, ds5[15]!, ds5[16]!, ds5[17]!, ds5[18]!, ds5[19]!, ds5[20]!, ds5[21]!, ds5[22]!, ds5[23]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h5_0.down, h5_1.down, h5_2.down, h5_3.down, h5_4.down, h5_5.down, h5_6.down, h5_7.down, h5_8.down, h5_9.down, h5_10.down, h5_11.down, h5_12.down, h5_13.down, h5_14.down, h5_15.down, h5_16.down, h5_17.down, h5_18.down, h5_19.down, h5_20.down, h5_21.down, h5_22.down, h5_23.down]

private def ds6 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,1),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(3,2),(3,3),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,4),(2,1),(2,4)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(2,4),(3,3),(4,3)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(3,2),(4,1),(5,1)],
  [(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(3,3)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(4,1),(5,1)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2),(5,2)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(3,2),(3,3),(3,4),(4,3),(5,3)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,4),(4,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1),(5,0),(5,1),(5,2)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(3,2),(4,1),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(0,4),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(1,5),(2,1),(2,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(3,2),(3,3),(3,4),(4,2)],
  [(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1),(4,2),(4,3),(5,1)],
  [(0,1),(1,1),(1,2),(1,3),(2,1),(3,0),(3,1),(3,2),(4,1),(5,1)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,3),(3,4),(3,5),(4,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,4),(2,1),(2,2),(2,3),(2,4),(3,4)],
]
private def m6 := (pentominoes.zipIdx)[6]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he6 : PLift (compactDoubles m6.1 = ds6) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_0 : PLift (doubleCheck ct m6 ds6[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_1 : PLift (doubleCheck ct m6 ds6[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_2 : PLift (doubleCheck ct m6 ds6[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_3 : PLift (doubleCheck ct m6 ds6[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_4 : PLift (doubleCheck ct m6 ds6[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_5 : PLift (doubleCheck ct m6 ds6[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_6 : PLift (doubleCheck ct m6 ds6[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_7 : PLift (doubleCheck ct m6 ds6[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_8 : PLift (doubleCheck ct m6 ds6[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_9 : PLift (doubleCheck ct m6 ds6[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_10 : PLift (doubleCheck ct m6 ds6[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_11 : PLift (doubleCheck ct m6 ds6[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_12 : PLift (doubleCheck ct m6 ds6[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_13 : PLift (doubleCheck ct m6 ds6[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_14 : PLift (doubleCheck ct m6 ds6[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_15 : PLift (doubleCheck ct m6 ds6[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_16 : PLift (doubleCheck ct m6 ds6[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_17 : PLift (doubleCheck ct m6 ds6[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_18 : PLift (doubleCheck ct m6 ds6[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_19 : PLift (doubleCheck ct m6 ds6[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_20 : PLift (doubleCheck ct m6 ds6[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h6_21 : PLift (doubleCheck ct m6 ds6[21]! = true) := ⟨by decide +kernel⟩
private theorem r6 : packedRowCheck ct m6 = true := by
  apply rowCheck_from_doubles _ _ _ he6.down
  have eq : ds6 = [ds6[0]!, ds6[1]!, ds6[2]!, ds6[3]!, ds6[4]!, ds6[5]!, ds6[6]!, ds6[7]!, ds6[8]!, ds6[9]!, ds6[10]!, ds6[11]!, ds6[12]!, ds6[13]!, ds6[14]!, ds6[15]!, ds6[16]!, ds6[17]!, ds6[18]!, ds6[19]!, ds6[20]!, ds6[21]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h6_0.down, h6_1.down, h6_2.down, h6_3.down, h6_4.down, h6_5.down, h6_6.down, h6_7.down, h6_8.down, h6_9.down, h6_10.down, h6_11.down, h6_12.down, h6_13.down, h6_14.down, h6_15.down, h6_16.down, h6_17.down, h6_18.down, h6_19.down, h6_20.down, h6_21.down]

private def ds7 : List (List Cell) := [
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2)],
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(1,5),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(2,4),(3,4),(3,5)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,5),(3,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(1,6),(2,6),(2,7)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(2,3),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,5),(1,6),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(3,1),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(2,3),(3,0),(3,1)],
  [(0,0),(0,1),(0,6),(0,7),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(2,4),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,2),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,5),(1,6),(2,3),(2,4),(2,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,0),(3,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,1),(3,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(3,2),(3,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4)],
  [(0,0),(0,1),(0,2),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(3,0),(3,1),(3,2)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,1),(3,2),(3,3)],
  [(0,0),(0,1),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5)],
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(3,5),(3,6)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,4),(3,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,3),(3,4)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,6),(2,7)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3)],
  [(0,1),(0,2),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(3,2),(3,3)],
  [(0,1),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(3,2),(3,3),(3,4)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(3,3),(3,4),(3,5)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,5),(2,6),(2,7)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(3,1)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(3,1),(3,2),(4,2)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,5)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(4,2),(4,3),(5,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3),(4,3),(4,4),(5,4)],
  [(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(3,5)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(3,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(3,2),(4,2),(5,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3),(4,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(3,2),(3,3),(4,2),(5,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(3,3),(4,2),(4,3),(5,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2),(4,1),(4,2),(5,1)],
  [(0,0),(0,1),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(3,0),(3,1),(4,0)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,1),(3,2),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3),(4,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(4,1),(4,2),(5,1)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3),(4,2),(4,3),(5,2)],
  [(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,1),(3,2),(4,1),(5,1)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,2),(3,3),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,1),(3,1)],
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1),(3,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(3,4),(3,5),(4,5)],
  [(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(3,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(4,1),(4,2),(5,2)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(3,2),(4,2)],
  [(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(1,5),(2,5),(3,5)],
  [(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,5),(4,5)],
]
private def m7 := (pentominoes.zipIdx)[7]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he7 : PLift (compactDoubles m7.1 = ds7) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_0 : PLift (doubleCheck ct m7 ds7[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_1 : PLift (doubleCheck ct m7 ds7[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_2 : PLift (doubleCheck ct m7 ds7[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_3 : PLift (doubleCheck ct m7 ds7[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_4 : PLift (doubleCheck ct m7 ds7[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_5 : PLift (doubleCheck ct m7 ds7[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_6 : PLift (doubleCheck ct m7 ds7[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_7 : PLift (doubleCheck ct m7 ds7[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_8 : PLift (doubleCheck ct m7 ds7[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_9 : PLift (doubleCheck ct m7 ds7[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_10 : PLift (doubleCheck ct m7 ds7[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_11 : PLift (doubleCheck ct m7 ds7[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_12 : PLift (doubleCheck ct m7 ds7[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_13 : PLift (doubleCheck ct m7 ds7[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_14 : PLift (doubleCheck ct m7 ds7[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_15 : PLift (doubleCheck ct m7 ds7[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_16 : PLift (doubleCheck ct m7 ds7[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_17 : PLift (doubleCheck ct m7 ds7[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_18 : PLift (doubleCheck ct m7 ds7[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_19 : PLift (doubleCheck ct m7 ds7[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_20 : PLift (doubleCheck ct m7 ds7[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_21 : PLift (doubleCheck ct m7 ds7[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_22 : PLift (doubleCheck ct m7 ds7[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_23 : PLift (doubleCheck ct m7 ds7[23]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_24 : PLift (doubleCheck ct m7 ds7[24]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_25 : PLift (doubleCheck ct m7 ds7[25]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_26 : PLift (doubleCheck ct m7 ds7[26]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_27 : PLift (doubleCheck ct m7 ds7[27]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_28 : PLift (doubleCheck ct m7 ds7[28]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_29 : PLift (doubleCheck ct m7 ds7[29]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_30 : PLift (doubleCheck ct m7 ds7[30]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_31 : PLift (doubleCheck ct m7 ds7[31]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_32 : PLift (doubleCheck ct m7 ds7[32]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_33 : PLift (doubleCheck ct m7 ds7[33]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_34 : PLift (doubleCheck ct m7 ds7[34]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_35 : PLift (doubleCheck ct m7 ds7[35]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_36 : PLift (doubleCheck ct m7 ds7[36]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_37 : PLift (doubleCheck ct m7 ds7[37]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_38 : PLift (doubleCheck ct m7 ds7[38]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_39 : PLift (doubleCheck ct m7 ds7[39]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_40 : PLift (doubleCheck ct m7 ds7[40]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_41 : PLift (doubleCheck ct m7 ds7[41]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_42 : PLift (doubleCheck ct m7 ds7[42]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_43 : PLift (doubleCheck ct m7 ds7[43]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_44 : PLift (doubleCheck ct m7 ds7[44]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_45 : PLift (doubleCheck ct m7 ds7[45]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_46 : PLift (doubleCheck ct m7 ds7[46]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_47 : PLift (doubleCheck ct m7 ds7[47]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_48 : PLift (doubleCheck ct m7 ds7[48]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_49 : PLift (doubleCheck ct m7 ds7[49]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_50 : PLift (doubleCheck ct m7 ds7[50]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_51 : PLift (doubleCheck ct m7 ds7[51]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_52 : PLift (doubleCheck ct m7 ds7[52]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_53 : PLift (doubleCheck ct m7 ds7[53]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_54 : PLift (doubleCheck ct m7 ds7[54]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_55 : PLift (doubleCheck ct m7 ds7[55]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_56 : PLift (doubleCheck ct m7 ds7[56]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_57 : PLift (doubleCheck ct m7 ds7[57]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_58 : PLift (doubleCheck ct m7 ds7[58]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_59 : PLift (doubleCheck ct m7 ds7[59]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_60 : PLift (doubleCheck ct m7 ds7[60]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_61 : PLift (doubleCheck ct m7 ds7[61]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_62 : PLift (doubleCheck ct m7 ds7[62]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_63 : PLift (doubleCheck ct m7 ds7[63]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_64 : PLift (doubleCheck ct m7 ds7[64]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_65 : PLift (doubleCheck ct m7 ds7[65]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_66 : PLift (doubleCheck ct m7 ds7[66]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_67 : PLift (doubleCheck ct m7 ds7[67]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_68 : PLift (doubleCheck ct m7 ds7[68]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_69 : PLift (doubleCheck ct m7 ds7[69]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_70 : PLift (doubleCheck ct m7 ds7[70]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_71 : PLift (doubleCheck ct m7 ds7[71]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_72 : PLift (doubleCheck ct m7 ds7[72]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h7_73 : PLift (doubleCheck ct m7 ds7[73]! = true) := ⟨by decide +kernel⟩
private theorem r7 : packedRowCheck ct m7 = true := by
  apply rowCheck_from_doubles _ _ _ he7.down
  have eq : ds7 = [ds7[0]!, ds7[1]!, ds7[2]!, ds7[3]!, ds7[4]!, ds7[5]!, ds7[6]!, ds7[7]!, ds7[8]!, ds7[9]!, ds7[10]!, ds7[11]!, ds7[12]!, ds7[13]!, ds7[14]!, ds7[15]!, ds7[16]!, ds7[17]!, ds7[18]!, ds7[19]!, ds7[20]!, ds7[21]!, ds7[22]!, ds7[23]!, ds7[24]!, ds7[25]!, ds7[26]!, ds7[27]!, ds7[28]!, ds7[29]!, ds7[30]!, ds7[31]!, ds7[32]!, ds7[33]!, ds7[34]!, ds7[35]!, ds7[36]!, ds7[37]!, ds7[38]!, ds7[39]!, ds7[40]!, ds7[41]!, ds7[42]!, ds7[43]!, ds7[44]!, ds7[45]!, ds7[46]!, ds7[47]!, ds7[48]!, ds7[49]!, ds7[50]!, ds7[51]!, ds7[52]!, ds7[53]!, ds7[54]!, ds7[55]!, ds7[56]!, ds7[57]!, ds7[58]!, ds7[59]!, ds7[60]!, ds7[61]!, ds7[62]!, ds7[63]!, ds7[64]!, ds7[65]!, ds7[66]!, ds7[67]!, ds7[68]!, ds7[69]!, ds7[70]!, ds7[71]!, ds7[72]!, ds7[73]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h7_0.down, h7_1.down, h7_2.down, h7_3.down, h7_4.down, h7_5.down, h7_6.down, h7_7.down, h7_8.down, h7_9.down, h7_10.down, h7_11.down, h7_12.down, h7_13.down, h7_14.down, h7_15.down, h7_16.down, h7_17.down, h7_18.down, h7_19.down, h7_20.down, h7_21.down, h7_22.down, h7_23.down, h7_24.down, h7_25.down, h7_26.down, h7_27.down, h7_28.down, h7_29.down, h7_30.down, h7_31.down, h7_32.down, h7_33.down, h7_34.down, h7_35.down, h7_36.down, h7_37.down, h7_38.down, h7_39.down, h7_40.down, h7_41.down, h7_42.down, h7_43.down, h7_44.down, h7_45.down, h7_46.down, h7_47.down, h7_48.down, h7_49.down, h7_50.down, h7_51.down, h7_52.down, h7_53.down, h7_54.down, h7_55.down, h7_56.down, h7_57.down, h7_58.down, h7_59.down, h7_60.down, h7_61.down, h7_62.down, h7_63.down, h7_64.down, h7_65.down, h7_66.down, h7_67.down, h7_68.down, h7_69.down, h7_70.down, h7_71.down, h7_72.down, h7_73.down]

private def ds8 : List (List Cell) := [
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2),(4,2),(4,3),(5,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1),(4,1),(4,2),(5,1)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)],
  [(0,1),(0,2),(1,0),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,3),(2,4),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(3,2),(4,2),(4,3),(5,2)],
  [(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,4),(1,5),(2,1),(2,4)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2),(4,0),(4,1),(5,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4)],
  [(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3)],
  [(0,1),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3)],
  [(0,1),(1,0),(1,1),(1,2),(1,4),(2,2),(2,3),(2,4),(2,5),(3,3)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(3,4),(4,2)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(3,2),(4,1),(4,2),(4,3),(5,1)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,2),(3,3),(4,1),(4,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3),(2,4),(3,2),(3,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(4,2),(5,0),(5,1)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),(3,5),(4,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(2,5),(3,4)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(3,2),(4,2),(4,3),(4,4),(5,3)],
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3)],
  [(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,4)],
  [(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)],
  [(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,3),(3,4)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4),(2,5)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,0),(4,1),(5,1),(5,2)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(4,1),(4,2)],
  [(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1),(3,2),(4,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3),(2,4),(2,5),(3,4)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,2),(3,3),(3,4),(4,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(4,2),(4,3),(5,2)],
  [(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,4)],
  [(0,1),(0,2),(1,0),(1,1),(1,4),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2),(3,3),(4,3)],
  [(0,1),(1,0),(1,1),(1,2),(1,4),(1,5),(2,2),(2,3),(2,4),(3,4)],
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(1,5),(2,1),(2,4)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(3,2),(3,3),(4,1),(4,2),(5,2)],
  [(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(3,3),(4,1)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1),(3,2),(4,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,4),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,4)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(4,3),(5,2)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,3),(3,1),(3,2),(3,3),(4,2)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(3,4),(4,3)],
  [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2)],
  [(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4),(3,5),(4,4)],
  [(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4),(2,5),(3,4)],
  [(0,1),(0,2),(1,0),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,1)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,4)],
  [(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,5)],
]
private def m8 := (pentominoes.zipIdx)[8]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he8 : PLift (compactDoubles m8.1 = ds8) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_0 : PLift (doubleCheck ct m8 ds8[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_1 : PLift (doubleCheck ct m8 ds8[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_2 : PLift (doubleCheck ct m8 ds8[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_3 : PLift (doubleCheck ct m8 ds8[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_4 : PLift (doubleCheck ct m8 ds8[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_5 : PLift (doubleCheck ct m8 ds8[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_6 : PLift (doubleCheck ct m8 ds8[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_7 : PLift (doubleCheck ct m8 ds8[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_8 : PLift (doubleCheck ct m8 ds8[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_9 : PLift (doubleCheck ct m8 ds8[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_10 : PLift (doubleCheck ct m8 ds8[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_11 : PLift (doubleCheck ct m8 ds8[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_12 : PLift (doubleCheck ct m8 ds8[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_13 : PLift (doubleCheck ct m8 ds8[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_14 : PLift (doubleCheck ct m8 ds8[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_15 : PLift (doubleCheck ct m8 ds8[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_16 : PLift (doubleCheck ct m8 ds8[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_17 : PLift (doubleCheck ct m8 ds8[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_18 : PLift (doubleCheck ct m8 ds8[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_19 : PLift (doubleCheck ct m8 ds8[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_20 : PLift (doubleCheck ct m8 ds8[20]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_21 : PLift (doubleCheck ct m8 ds8[21]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_22 : PLift (doubleCheck ct m8 ds8[22]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_23 : PLift (doubleCheck ct m8 ds8[23]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_24 : PLift (doubleCheck ct m8 ds8[24]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_25 : PLift (doubleCheck ct m8 ds8[25]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_26 : PLift (doubleCheck ct m8 ds8[26]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_27 : PLift (doubleCheck ct m8 ds8[27]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_28 : PLift (doubleCheck ct m8 ds8[28]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_29 : PLift (doubleCheck ct m8 ds8[29]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_30 : PLift (doubleCheck ct m8 ds8[30]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_31 : PLift (doubleCheck ct m8 ds8[31]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_32 : PLift (doubleCheck ct m8 ds8[32]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_33 : PLift (doubleCheck ct m8 ds8[33]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_34 : PLift (doubleCheck ct m8 ds8[34]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_35 : PLift (doubleCheck ct m8 ds8[35]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_36 : PLift (doubleCheck ct m8 ds8[36]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_37 : PLift (doubleCheck ct m8 ds8[37]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_38 : PLift (doubleCheck ct m8 ds8[38]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_39 : PLift (doubleCheck ct m8 ds8[39]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_40 : PLift (doubleCheck ct m8 ds8[40]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_41 : PLift (doubleCheck ct m8 ds8[41]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_42 : PLift (doubleCheck ct m8 ds8[42]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_43 : PLift (doubleCheck ct m8 ds8[43]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_44 : PLift (doubleCheck ct m8 ds8[44]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_45 : PLift (doubleCheck ct m8 ds8[45]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_46 : PLift (doubleCheck ct m8 ds8[46]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_47 : PLift (doubleCheck ct m8 ds8[47]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_48 : PLift (doubleCheck ct m8 ds8[48]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_49 : PLift (doubleCheck ct m8 ds8[49]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_50 : PLift (doubleCheck ct m8 ds8[50]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_51 : PLift (doubleCheck ct m8 ds8[51]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_52 : PLift (doubleCheck ct m8 ds8[52]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_53 : PLift (doubleCheck ct m8 ds8[53]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_54 : PLift (doubleCheck ct m8 ds8[54]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_55 : PLift (doubleCheck ct m8 ds8[55]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_56 : PLift (doubleCheck ct m8 ds8[56]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_57 : PLift (doubleCheck ct m8 ds8[57]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_58 : PLift (doubleCheck ct m8 ds8[58]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_59 : PLift (doubleCheck ct m8 ds8[59]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_60 : PLift (doubleCheck ct m8 ds8[60]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_61 : PLift (doubleCheck ct m8 ds8[61]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_62 : PLift (doubleCheck ct m8 ds8[62]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_63 : PLift (doubleCheck ct m8 ds8[63]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h8_64 : PLift (doubleCheck ct m8 ds8[64]! = true) := ⟨by decide +kernel⟩
private theorem r8 : packedRowCheck ct m8 = true := by
  apply rowCheck_from_doubles _ _ _ he8.down
  have eq : ds8 = [ds8[0]!, ds8[1]!, ds8[2]!, ds8[3]!, ds8[4]!, ds8[5]!, ds8[6]!, ds8[7]!, ds8[8]!, ds8[9]!, ds8[10]!, ds8[11]!, ds8[12]!, ds8[13]!, ds8[14]!, ds8[15]!, ds8[16]!, ds8[17]!, ds8[18]!, ds8[19]!, ds8[20]!, ds8[21]!, ds8[22]!, ds8[23]!, ds8[24]!, ds8[25]!, ds8[26]!, ds8[27]!, ds8[28]!, ds8[29]!, ds8[30]!, ds8[31]!, ds8[32]!, ds8[33]!, ds8[34]!, ds8[35]!, ds8[36]!, ds8[37]!, ds8[38]!, ds8[39]!, ds8[40]!, ds8[41]!, ds8[42]!, ds8[43]!, ds8[44]!, ds8[45]!, ds8[46]!, ds8[47]!, ds8[48]!, ds8[49]!, ds8[50]!, ds8[51]!, ds8[52]!, ds8[53]!, ds8[54]!, ds8[55]!, ds8[56]!, ds8[57]!, ds8[58]!, ds8[59]!, ds8[60]!, ds8[61]!, ds8[62]!, ds8[63]!, ds8[64]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h8_0.down, h8_1.down, h8_2.down, h8_3.down, h8_4.down, h8_5.down, h8_6.down, h8_7.down, h8_8.down, h8_9.down, h8_10.down, h8_11.down, h8_12.down, h8_13.down, h8_14.down, h8_15.down, h8_16.down, h8_17.down, h8_18.down, h8_19.down, h8_20.down, h8_21.down, h8_22.down, h8_23.down, h8_24.down, h8_25.down, h8_26.down, h8_27.down, h8_28.down, h8_29.down, h8_30.down, h8_31.down, h8_32.down, h8_33.down, h8_34.down, h8_35.down, h8_36.down, h8_37.down, h8_38.down, h8_39.down, h8_40.down, h8_41.down, h8_42.down, h8_43.down, h8_44.down, h8_45.down, h8_46.down, h8_47.down, h8_48.down, h8_49.down, h8_50.down, h8_51.down, h8_52.down, h8_53.down, h8_54.down, h8_55.down, h8_56.down, h8_57.down, h8_58.down, h8_59.down, h8_60.down, h8_61.down, h8_62.down, h8_63.down, h8_64.down]

private def ds9 : List (List Cell) := [
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4),(3,5),(4,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4),(2,5),(3,5)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(4,1),(4,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,4),(2,2),(2,3),(2,4),(3,2),(3,3)],
  [(0,0),(0,1),(0,5),(1,1),(1,2),(1,4),(1,5),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(4,1),(4,2),(5,0),(5,1)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3),(4,1),(4,2),(5,1)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)],
  [(0,0),(0,1),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(1,4),(1,5),(2,2),(2,3),(2,4),(3,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),(4,4),(4,5)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,4),(3,5)],
  [(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(4,2),(4,3),(5,3),(5,4)],
  [(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4),(2,5)],
  [(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)],
]
private def m9 := (pentominoes.zipIdx)[9]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he9 : PLift (compactDoubles m9.1 = ds9) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_0 : PLift (doubleCheck ct m9 ds9[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_1 : PLift (doubleCheck ct m9 ds9[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_2 : PLift (doubleCheck ct m9 ds9[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_3 : PLift (doubleCheck ct m9 ds9[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_4 : PLift (doubleCheck ct m9 ds9[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_5 : PLift (doubleCheck ct m9 ds9[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_6 : PLift (doubleCheck ct m9 ds9[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_7 : PLift (doubleCheck ct m9 ds9[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_8 : PLift (doubleCheck ct m9 ds9[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_9 : PLift (doubleCheck ct m9 ds9[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_10 : PLift (doubleCheck ct m9 ds9[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_11 : PLift (doubleCheck ct m9 ds9[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_12 : PLift (doubleCheck ct m9 ds9[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_13 : PLift (doubleCheck ct m9 ds9[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_14 : PLift (doubleCheck ct m9 ds9[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_15 : PLift (doubleCheck ct m9 ds9[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_16 : PLift (doubleCheck ct m9 ds9[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_17 : PLift (doubleCheck ct m9 ds9[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h9_18 : PLift (doubleCheck ct m9 ds9[18]! = true) := ⟨by decide +kernel⟩
private theorem r9 : packedRowCheck ct m9 = true := by
  apply rowCheck_from_doubles _ _ _ he9.down
  have eq : ds9 = [ds9[0]!, ds9[1]!, ds9[2]!, ds9[3]!, ds9[4]!, ds9[5]!, ds9[6]!, ds9[7]!, ds9[8]!, ds9[9]!, ds9[10]!, ds9[11]!, ds9[12]!, ds9[13]!, ds9[14]!, ds9[15]!, ds9[16]!, ds9[17]!, ds9[18]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h9_0.down, h9_1.down, h9_2.down, h9_3.down, h9_4.down, h9_5.down, h9_6.down, h9_7.down, h9_8.down, h9_9.down, h9_10.down, h9_11.down, h9_12.down, h9_13.down, h9_14.down, h9_15.down, h9_16.down, h9_17.down, h9_18.down]

private def ds10 : List (List Cell) := [
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)],
  [(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,3),(3,4)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(3,2),(4,2),(5,2),(5,3)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(5,3),(5,4)],
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,4),(4,4),(4,5)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,0),(3,1),(4,1),(5,1),(5,2)],
  [(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2),(4,1),(4,2)],
  [(0,0),(0,1),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3),(3,2),(3,3)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3),(4,2),(5,1),(5,2)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(3,2),(4,1),(5,0),(5,1)],
  [(0,0),(0,1),(0,4),(0,5),(1,1),(1,4),(2,1),(2,2),(2,3),(2,4)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,3),(4,2),(4,3)],
  [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,4)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,3),(3,4),(3,5),(4,5)],
  [(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(2,3),(2,4),(2,5),(3,5)],
  [(0,1),(0,2),(1,1),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,2)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,1)],
  [(0,0),(0,1),(1,1),(2,1),(2,2),(2,4),(3,2),(3,3),(3,4),(4,2)],
  [(0,0),(0,1),(0,5),(1,1),(1,3),(1,4),(1,5),(2,1),(2,2),(2,3)],
  [(0,0),(0,1),(1,1),(1,5),(2,1),(2,2),(2,3),(2,4),(2,5),(3,3)],
]
private def m10 := (pentominoes.zipIdx)[10]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he10 : PLift (compactDoubles m10.1 = ds10) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_0 : PLift (doubleCheck ct m10 ds10[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_1 : PLift (doubleCheck ct m10 ds10[1]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_2 : PLift (doubleCheck ct m10 ds10[2]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_3 : PLift (doubleCheck ct m10 ds10[3]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_4 : PLift (doubleCheck ct m10 ds10[4]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_5 : PLift (doubleCheck ct m10 ds10[5]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_6 : PLift (doubleCheck ct m10 ds10[6]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_7 : PLift (doubleCheck ct m10 ds10[7]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_8 : PLift (doubleCheck ct m10 ds10[8]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_9 : PLift (doubleCheck ct m10 ds10[9]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_10 : PLift (doubleCheck ct m10 ds10[10]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_11 : PLift (doubleCheck ct m10 ds10[11]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_12 : PLift (doubleCheck ct m10 ds10[12]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_13 : PLift (doubleCheck ct m10 ds10[13]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_14 : PLift (doubleCheck ct m10 ds10[14]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_15 : PLift (doubleCheck ct m10 ds10[15]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_16 : PLift (doubleCheck ct m10 ds10[16]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_17 : PLift (doubleCheck ct m10 ds10[17]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_18 : PLift (doubleCheck ct m10 ds10[18]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_19 : PLift (doubleCheck ct m10 ds10[19]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h10_20 : PLift (doubleCheck ct m10 ds10[20]! = true) := ⟨by decide +kernel⟩
private theorem r10 : packedRowCheck ct m10 = true := by
  apply rowCheck_from_doubles _ _ _ he10.down
  have eq : ds10 = [ds10[0]!, ds10[1]!, ds10[2]!, ds10[3]!, ds10[4]!, ds10[5]!, ds10[6]!, ds10[7]!, ds10[8]!, ds10[9]!, ds10[10]!, ds10[11]!, ds10[12]!, ds10[13]!, ds10[14]!, ds10[15]!, ds10[16]!, ds10[17]!, ds10[18]!, ds10[19]!, ds10[20]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h10_0.down, h10_1.down, h10_2.down, h10_3.down, h10_4.down, h10_5.down, h10_6.down, h10_7.down, h10_8.down, h10_9.down, h10_10.down, h10_11.down, h10_12.down, h10_13.down, h10_14.down, h10_15.down, h10_16.down, h10_17.down, h10_18.down, h10_19.down, h10_20.down]

private def ds11 : List (List Cell) := [
  [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,3)],
  [(0,1),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,4)],
]
private def m11 := (pentominoes.zipIdx)[11]!
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def he11 : PLift (compactDoubles m11.1 = ds11) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h11_0 : PLift (doubleCheck ct m11 ds11[0]! = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def h11_1 : PLift (doubleCheck ct m11 ds11[1]! = true) := ⟨by decide +kernel⟩
private theorem r11 : packedRowCheck ct m11 = true := by
  apply rowCheck_from_doubles _ _ _ he11.down
  have eq : ds11 = [ds11[0]!, ds11[1]!] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, h11_0.down, h11_1.down]

private theorem certificate : (pentominoes.zipIdx).all (packedRowCheck ct) = true := by
  have eq : pentominoes.zipIdx = [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11] := by rfl
  rw [eq]
  simp only [List.all_cons, List.all_nil, Bool.true_and, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]

theorem result : OMA.R_oeis_a380455_R1.H2 := packedCensus certificate

end PolyominoH2

theorem OMA.solution : OMA.R_oeis_a380455_R1.H2 := PolyominoH2.result
