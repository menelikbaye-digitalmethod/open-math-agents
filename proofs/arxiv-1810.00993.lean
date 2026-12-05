import OMAStatements.S_arxiv_1810_00993

/-!
For a finite set of letters, count words by descents and odd-order permutations
by the sum of their cyclic minima. In each case introduce a second polynomial
which gives an object of degree d the complementary degree n - d.

The products of the ordinary and complementary families agree under subset
convolution. For ballot words this follows by cutting an arbitrary word at its
first or last minimum height. For odd-order permutations it follows by removing
the cycle of the largest letter. Finally the ballot and cycle bounds separate
ordinary and complementary degrees on every nonempty set of letters.
-/

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Multiply families of weights by splitting the label set between the two factors. -/
def conv (f g : Finset α → R) (s : Finset α) : R :=
  ∑ p ∈ s.powerset, f p * g (s \ p)

lemma conv_comm (f g : Finset α → R) : conv f g = conv g f := by
  funext s
  apply sum_nbij' (s \ ·) (s \ ·) <;> simp only [mem_powerset]
  · exact fun _ _ => sdiff_subset
  · exact fun _ _ => sdiff_subset
  · intro p hp; ext i; simp_all
  · intro p hp; ext i; simp_all
  · intro p hp; rw [mul_comm]; congr 2; ext i; simp_all

lemma conv_assoc (f g h : Finset α → R) : conv (conv f g) h = conv f (conv g h) := by
  funext s
  simp only [conv, sum_mul, mul_sum, sum_sigma']
  apply sum_nbij' (fun (z : (_ : Finset α) × Finset α) => ⟨z.2,z.1 \ z.2⟩)
    (fun z => ⟨z.1 ∪ z.2,z.1⟩) <;> simp only [mem_sigma, mem_powerset, and_imp]
  · intro z h₁ h₂; refine ⟨h₂.trans h₁, ?_⟩; intro i hi; simp only [mem_sdiff] at *; exact ⟨h₁ hi.1,hi.2⟩
  · intro z h₁ h₂; exact ⟨union_subset h₁ (h₂.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨a,b⟩ ha hb; simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    ext i; simp; grind
  · rintro ⟨a,b⟩ ha hb; congr 1; ext i; simp; grind
  · rintro ⟨a,b⟩ ha hb; rw [mul_assoc]
    congr 3; ext i; simp; grind

lemma conv_add_right (f g h : Finset α → R) :
    conv f (g+h) = conv f g + conv f h := by
  funext s; simp [conv, mul_add, sum_add_distrib]

def delta (b : R) (s : Finset α) : R := if s=∅ then b else 0

lemma conv_delta (b : R) (f : Finset α → R) :
    conv (delta b) f = fun s => b * f s := by
  funext s; simp [conv, delta, ite_mul]

lemma conv_congr {s : Finset α} {f g f' g' : Finset α → R}
    (hf : ∀ u ⊆ s, f u = f' u) (hg : ∀ u ⊆ s, g u = g' u) :
    conv f g s = conv f' g' s := by
  exact sum_congr rfl fun u hu => congrArg₂ _ (hf u (mem_powerset.mp hu)) (hg _ sdiff_subset)

lemma conv_insert (f g : Finset α → R) {s : Finset α} {m : α} (hm : m ∉ s) :
    conv f g (insert m s) = conv (fun p => f (insert m p)) g s +
      conv f (fun p => g (insert m p)) s := by
  classical
  rw [conv, powerset_insert, sum_union]
  · rw [sum_image]
    · rw [add_comm]; congr 1
      · apply sum_congr rfl; intro p hp
        have hm' : m ∉ p := fun h => hm (mem_powerset.mp hp h)
        congr 2; ext i; simp; grind
      · apply sum_congr rfl; intro p hp
        have hm' : m ∉ p := fun h => hm (mem_powerset.mp hp h)
        congr 2; ext i; simp; grind
    · intro a ha b hb he
      have aa : m ∉ a := fun h => hm (mem_powerset.mp ha h)
      have bb : m ∉ b := fun h => hm (mem_powerset.mp hb h)
      simpa [aa,bb] using congrArg (fun u : Finset α => u.erase m) he
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb
    exact hm (mem_powerset.mp ha (mem_insert_self _ _))

def Family (α R : Type*) := Finset α → R

instance : CoeFun (Family α R) (fun _ => Finset α → R) := ⟨fun f => f⟩

instance : Add (Family α R) := ⟨fun f g s => f s + g s⟩
instance : Neg (Family α R) := ⟨fun f s => -f s⟩
instance : Zero (Family α R) := ⟨fun _ => 0⟩
instance : One (Family α R) := ⟨delta 1⟩
instance : Mul (Family α R) := ⟨conv⟩
instance : CommRing (Family α R) :=
  CommRing.ofMinimalAxioms (fun _ _ _ => funext fun _ => add_assoc ..)
    (fun _ => funext fun _ => zero_add _) (fun _ => funext fun _ => neg_add_cancel _)
    conv_assoc conv_comm (fun f => (conv_delta (1 : R) f).trans (funext fun _ => one_mul _))
    conv_add_right

def scalar (t : R) : Family α R := delta t
lemma sc_mul (t : R) (f : Family α R) (s : Finset α) :
    ((scalar t : Family α R) * f) s = t * f s := congrFun (conv_delta t f) s

/-- Restrict a family to the subsets of a fixed alphabet. -/
def clip (s : Finset α) (f : Family α R) : Family α R := fun u => if u ⊆ s then f u else 0

/-- Evaluate on subsets enlarged by one distinguished label. For a fresh label this obeys the product rule. -/
def deriv (s : Finset α) (m : α) (f : Family α R) : Family α R :=
  clip s (fun u => f (insert m u))

lemma clip_ext {s : Finset α} {f g : Family α R} (h : ∀ u ⊆ s, f u = g u) :
    clip s f = clip s g := by funext u; by_cases hu : u ⊆ s <;> simp [clip, hu, h]

lemma clip_at {s u : Finset α} (hu : u ⊆ s) (f : Family α R) : clip s f u = f u := if_pos hu

@[simp] lemma clip_plus (s : Finset α) (f g : Family α R) :
    clip s (f+g) = clip s f + clip s g := by
  funext u; change (if u⊆s then f u+g u else 0) = _+_
  by_cases h : u ⊆ s <;> simp [clip,h]

@[simp] lemma clip_minus (s : Finset α) (f : Family α R) :
    clip s (-f) = -clip s f := by
  funext u; change (if u⊆s then -f u else 0) = -_
  by_cases h : u ⊆ s <;> simp [clip,h]

@[simp] lemma clip_scalar (s : Finset α) (t : R) : clip s (scalar t) = scalar t := by
  funext u; by_cases hu : u=∅ <;> simp [clip, scalar, delta, hu]

lemma conv_clip (s : Finset α) (f g : Family α R) (u : Finset α) :
    conv (clip s f) (clip s g) u = clip s (f*g) u := by
  by_cases hu : u ⊆ s
  · rw [clip_at hu]; apply conv_congr
    · exact fun p hp => clip_at (hp.trans hu) f
    · exact fun p hp => clip_at (hp.trans hu) g
  · simp only [clip, if_neg hu, conv]
    apply sum_eq_zero; intro p hp
    by_cases h : p ⊆ s
    · have h' : ¬ u \ p ⊆ s := fun hh => hu (fun j hj => by
          by_cases hjp : j∈p
          · exact h hjp
          · exact hh (mem_sdiff.mpr ⟨hj,hjp⟩))
      simp [h']
    · simp [h]

@[simp] lemma clip_times (s : Finset α) (f g : Family α R) :
    clip s (f*g) = clip s f * clip s g := funext fun u => (conv_clip s f g u).symm

@[simp] lemma deriv_plus (s : Finset α) (m : α) (f g : Family α R) :
    deriv s m (f+g) = deriv s m f + deriv s m g := clip_plus s _ _

@[simp] lemma deriv_minus (s : Finset α) (m : α) (f : Family α R) :
    deriv s m (-f) = -deriv s m f := clip_minus s _

@[simp] lemma deriv_scalar (s : Finset α) (m : α) (t : R) :
    deriv s m (scalar t) = 0 := by funext u; simp [deriv, clip, scalar, delta]; rfl

lemma deriv_times {s : Finset α} {m : α} (hm : m ∉ s) (f g : Family α R) :
    deriv s m (f*g) = deriv s m f * clip s g + clip s f * deriv s m g := by
  unfold deriv
  let df : Family α R := fun u => f (insert m u)
  let dg : Family α R := fun u => g (insert m u)
  trans clip s (df*g + f*dg)
  · apply clip_ext; exact fun u hu => conv_insert f g (fun h => hm (hu h))
  · simp only [clip_plus, clip_times]; rfl

lemma clip_insert_eq {s : Finset α} {m : α} {f g : Family α R}
    (h : clip s f = clip s g) (d : deriv s m f = deriv s m g) :
    clip (insert m s) f = clip (insert m s) g := by
  apply clip_ext; intro u hu
  by_cases hm : m ∈ u
  · have hsub : u.erase m ⊆ s := by intro i hi; have := hu (mem_erase.mp hi).2; grind
    simpa [deriv, clip, hsub, insert_erase hm] using congrFun d (u.erase m)
  · have hsub : u ⊆ s := by intro i hi; have := hu hi; grind
    simpa [clip, hsub] using congrFun h u

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [Inhabited α]

lemma get_at (l : List α) {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h

variable [LinearOrder α]

def step (l : List α) (i : ℕ) : ℕ := if l[i+1]! < l[i]! then 1 else 0

def count (l : List α) (i : ℕ) : ℕ := ∑ j ∈ range i, step l j

def height (l : List α) (i : ℕ) : ℤ := (i : ℤ) - 2 * (count l i : ℤ)

def desc (l : List α) := count l (l.length - 1)

def ballot (l : List α) : Prop := ∀ i < l.length, 0 ≤ height l i

instance (l : List α) : Decidable (ballot l) := by unfold ballot; infer_instance

@[simp] lemma count_zero (l : List α) : count l 0 = 0 := by simp [count]
lemma count_succ (l : List α) (i : ℕ) : count l (i+1) = count l i + step l i :=
  sum_range_succ _ _
@[simp] lemma height_zero (l : List α) : height l 0 = 0 := by simp [height]
lemma height_succ (l : List α) (i : ℕ) :
    height l (i+1) = height l i + 1 - 2 * (step l i : ℤ) := by
  simp [height, count_succ]; ring

lemma step_take (l : List α) {i k : ℕ} (hi : i+1 < k) (hk : k ≤ l.length) :
    step (l.take k) i = step l i := by
  unfold step
  have a : i + 1 < (l.take k).length := by simp; omega
  have b : i < (l.take k).length := by omega
  simp only [get_at (l.take k) a, get_at (l.take k) b, get_at l (show i+1 < l.length by omega),
    get_at l (show i < l.length by omega), List.getElem_take]

lemma height_take (l : List α) {i k : ℕ} (hi : i < k) (hk : k ≤ l.length) :
    height (l.take k) i = height l i := by
  unfold height count
  congr 3
  exact sum_congr rfl fun j hj => step_take _ (by have := mem_range.mp hj; omega) hk

lemma step_drop (l : List α) {i k : ℕ} (h : k+i+1 < l.length) :
    step (l.drop k) i = step l (k+i) := by
  unfold step
  have a : i+1 < (l.drop k).length := by simp; omega
  have b : i < (l.drop k).length := by omega
  simp only [get_at (l.drop k) a, get_at (l.drop k) b, get_at l (show k+(i+1) < l.length by omega),
    get_at l (show k+i < l.length by omega), List.getElem_drop, Nat.add_assoc]

lemma height_drop (l : List α) {k i : ℕ} (h : k+i < l.length) :
    height (l.drop k) i = height l (k+i) - height l k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [height_succ, ih (by omega), Nat.add_succ, height_succ, step_drop _ (by omega)]
    ring

lemma step_reverse (l : List α) (hl : l.Nodup) {i : ℕ} (hi : i+1 < l.length) :
    step l.reverse i + step l (l.length - 2 - i) = 1 := by
  have a : i + 1 < l.reverse.length := by simpa
  have b : i < l.reverse.length := by omega
  have c : l.length - 2 - i + 1 < l.length := by omega
  have d : l.length - 2 - i < l.length := by omega
  have e : l.length - 1 - (i+1) = l.length - 2 - i := by omega
  have f : l.length - 1 - i = l.length - 2 - i + 1 := by omega
  have ne : l[l.length-2-i] ≠ l[l.length-2-i+1] := by
    intro he
    have := (hl.getElem_inj_iff.mp he)
    omega
  simp only [step, get_at l.reverse a, get_at l.reverse b, get_at l c,
    get_at l d, List.getElem_reverse, e, f]
  split <;> split <;> simp_all <;> order

lemma height_reverse (l : List α) (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    height l.reverse i = height l (l.length - 1 - i) - height l (l.length - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := step_reverse l hl hi
    have e : l.length-1-i = l.length-2-i + 1 := by omega
    have f : l.length-1-(i+1) = l.length-2-i := by omega
    rw [height_succ, ih (by omega), e, height_succ, f]
    omega

lemma ballot_rev_take (l : List α) (hl : l.Nodup) {k : ℕ} (hk : k ≤ l.length) :
    ballot (l.take k).reverse ↔ ∀ j < k, height l (k-1) ≤ height l j := by
  have len : (l.take k).length = k := by simp [hk]
  simp only [ballot, List.length_reverse, len]
  constructor
  · intro h j hj
    specialize h (k-1-j) (by omega)
    rw [height_reverse (l.take k) hl.take (by omega), len,
      show k-1-(k-1-j)=j by omega, height_take _ hj hk, height_take _ (by omega) hk] at h
    omega
  · intro h i hi
    rw [height_reverse (l.take k) hl.take (by omega), len, height_take _ (by omega) hk,
      height_take _ (by omega) hk]
    have := h (k-1-i) (by omega)
    omega

lemma ballot_drop (l : List α) {k : ℕ} (hk : k ≤ l.length) :
    ballot (l.drop k) ↔ ∀ j, k ≤ j → j < l.length → height l k ≤ height l j := by
  simp only [ballot, List.length_drop]
  constructor
  · intro h j hj hj'
    specialize h (j-k) (by omega)
    rw [height_drop _ (by omega), show k+(j-k)=j by omega] at h
    omega
  · intro h i hi
    rw [height_drop _ (by omega)]
    have := h (k+i) (by omega) (by omega)
    omega

lemma extrema {n : ℕ} (hn : 0 < n) (h : ℕ → ℤ) :
    ∃ a b, a ≤ b ∧ b < n ∧ (∀ j < n, h a ≤ h j) ∧ h b = h a ∧
      (∀ j < a, h a < h j) ∧ (∀ j, b < j → j < n → h b < h j) := by
  obtain ⟨x,hx,hmin⟩ := (range n).exists_min_image h ⟨0, mem_range.mpr hn⟩
  let s := (range n).filter fun i => h i = h x
  have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  have ha := mem_filter.mp (s.min'_mem hs)
  have hb := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.min' hs, s.max' hs, s.min'_le _ (s.max'_mem hs), mem_range.mp hb.1, ?_,
    hb.2.trans ha.2.symm, ?_, ?_⟩
  · intro j hj; rw [ha.2]; exact hmin _ (mem_range.mpr hj)
  · intro j hj
    have hjn : j ∈ range n := mem_range.mpr (lt_trans hj (mem_range.mp ha.1))
    rw [ha.2]
    apply lt_of_le_of_ne (hmin j hjn)
    intro e
    exact hj.not_ge (s.min'_le _ (mem_filter.mpr ⟨hjn,e.symm⟩))
  · intro j hj hjn
    rw [hb.2]
    apply lt_of_le_of_ne (hmin j (mem_range.mpr hjn))
    intro e
    exact hj.not_ge (s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hjn,e.symm⟩))

def cutExp (l : List α) (k : ℕ) := k - desc (l.take k).reverse + desc (l.drop k)

lemma cutExp_start (l : List α) : cutExp l 0 = desc l := by simp [cutExp]

lemma rev_count (l : List α) (hl : l.Nodup) (hn : 0 < l.length) :
    desc l.reverse + desc l = l.length - 1 := by
  have h := height_reverse l hl (i := l.length-1) (by omega)
  rw [Nat.sub_self, height_zero] at h
  simp only [desc, List.length_reverse, height] at *
  omega

lemma cutExp_end (l : List α) (hl : l.Nodup) (hn : 0 < l.length) :
    cutExp l l.length = desc l + 1 := by
  have h := rev_count l hl hn
  simp [cutExp, desc, count] at *; omega

lemma cutExp_inside (l : List α) (hl : l.Nodup) {k : ℕ} (hk : 0 < k) (hn : k < l.length) :
    cutExp l k + step l (k-1) = desc l + 1 := by
  have len : (l.take k).length = k := by simp [hn.le]
  have a := rev_count (l.take k) hl.take (by omega)
  have b := height_take l (i := k-1) (by omega) hn.le
  have c := height_drop l (k := k) (i := l.length - k - 1) (by omega)
  have d := height_succ l (k-1)
  rw [show k-1+1=k by omega] at d
  rw [show k+(l.length-k-1)=l.length-1 by omega] at c
  simp only [cutExp, height, desc, List.length_reverse, List.length_drop, len] at *
  omega

lemma height_neighbor (l : List α) {k : ℕ} (hk : 0 < k) :
    (step l (k-1) = 0 ∧ height l (k-1) < height l k) ∨
      (step l (k-1) = 1 ∧ height l k < height l (k-1)) := by
  have h := height_succ l (k-1)
  rw [show k-1+1=k by omega] at h
  unfold step at *
  split at h <;> simp_all
  omega

/-- Reverse the letters before a cut. Both pieces are ballot precisely at the cut before
the first minimum or after the last minimum. Their respective degrees are d and d + 1. -/
lemma cut_sum {R : Type*} [Semiring R] (t : R) (l : List α) (hl : l.Nodup)
    (hn : 0 < l.length) :
    ∑ k ∈ range (l.length+1), (if ballot (l.take k).reverse ∧ ballot (l.drop k)
      then t ^ cutExp l k else 0) = t ^ desc l + t ^ (desc l + 1) := by
  classical
  obtain ⟨a,b,hab,hbn,hmin,heq,hfirst,hlast⟩ := extrema hn (height l)
  have hat : a < l.length := by omega
  have cuts (k : ℕ) (hk : k ≤ l.length) :
      ballot (l.take k).reverse ∧ ballot (l.drop k) ↔ k=a ∨ k=b+1 := by
    rw [ballot_rev_take _ hl hk, ballot_drop _ hk]
    constructor
    · rintro ⟨p,q⟩
      by_cases hka : k ≤ a
      · have hh := q a hka hat
        exact Or.inl (by by_contra! h; have := hfirst k (by omega); omega)
      by_cases hbk : b < k
      · have hh := p b hbk
        exact Or.inr (by by_contra! h; have := hlast (k-1) (by omega) (by omega); omega)
      have hp := p a (by omega)
      have hq := q b (by omega) hbn
      have h₁ := hmin (k-1) (by omega)
      have h₂ := hmin k (by omega)
      rcases height_neighbor l (k := k) (by omega) with h | h <;> omega
    · rintro (rfl | rfl)
      · refine ⟨fun j hj => ?_, fun j _ hj => hmin j hj⟩
        have h := hfirst j hj
        have h' := hfirst (k-1) (by omega)
        have h'' := height_succ l (k-1)
        rw [show k-1+1=k by omega] at h''
        unfold step at h''; split at h'' <;> omega
      · refine ⟨fun j hj => ?_, fun j hj hjn => ?_⟩
        · simpa [heq] using hmin j (by omega)
        have h := hlast j (by omega) hjn
        have h' := hlast (b+1) (by omega) (by omega)
        have h'' := height_succ l b
        unfold step at h''; split at h'' <;> omega
  have ea : cutExp l a = desc l := by
    by_cases h : a = 0
    · simpa [h] using cutExp_start l
    have h' := hfirst (a-1) (by omega)
    have e := cutExp_inside l hl (k := a) (by omega) hat
    rcases height_neighbor l (k := a) (by omega) with h | h <;> omega
  have eb : cutExp l (b+1) = desc l + 1 := by
    by_cases h : b+1=l.length
    · rw [h]; exact cutExp_end l hl hn
    have h' := hlast (b+1) (by omega) (by omega)
    have e := cutExp_inside l hl (k := b+1) (by omega) (by omega)
    rcases height_neighbor l (k := b+1) (by omega) with h | h <;>
      simp only [Nat.add_sub_cancel] at * <;> omega
  calc
    _ = ∑ k ∈ range (l.length+1), ((if k=a then t^desc l else 0) +
          (if k=b+1 then t^(desc l+1) else 0)) := by
      apply sum_congr rfl
      intro k hk
      simp only [cuts k (by have := mem_range.mp hk; omega)]
      by_cases h : k=a <;> by_cases h' : k=b+1 <;> simp_all
    _ = _ := by simp [sum_add_distrib, hat.le, Nat.succ_le_of_lt hbn]

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [LinearOrder α]
variable {R : Type*} [CommRing R]

def words (s : Finset α) : Finset (List α) := (s.sort.permutations).toFinset

lemma mem_words {s : Finset α} {l : List α} : l ∈ words s ↔ l.Nodup ∧ l.toFinset = s := by
  simp only [words, List.mem_toFinset, List.mem_permutations]
  have hf : s.sort.toFinset = s := by ext; simp
  have hn : s.sort.Nodup := by simp
  exact ⟨fun h => ⟨h.nodup_iff.mpr hn, (List.toFinset_eq_of_perm _ _ h).trans hf⟩,
    fun ⟨h,h'⟩ => List.perm_of_nodup_nodup_toFinset_eq h hn (h'.trans hf.symm)⟩

lemma length_word {s : Finset α} {l : List α} (h : l ∈ words s) : l.length = s.card := by
  obtain ⟨a,rfl⟩ := mem_words.mp h
  exact (List.toFinset_card_of_nodup a).symm

@[simp] lemma words_empty : words (∅ : Finset α) = {[]} := by simp [words]

def parts (s : Finset α) : Finset (List α × List α) :=
  s.powerset.biUnion fun p => words p ×ˢ words (s \ p)

lemma mem_parts {s : Finset α} {a b : List α} :
    (a,b) ∈ parts s ↔ a++b ∈ words s := by
  simp only [parts, mem_biUnion, mem_powerset, mem_product, mem_words,
    List.nodup_append', List.toFinset_append]
  constructor
  · rintro ⟨p,hp,⟨ha,rfl⟩,hb,hb'⟩
    refine ⟨⟨ha,hb,?_⟩,?_⟩
    · intro x hx hy
      have h : x ∈ b.toFinset := by simpa using hy
      rw [hb'] at h; exact (mem_sdiff.mp h).2 (by simpa using hx)
    · rw [hb']; ext x; simp only [mem_union, mem_sdiff]; grind
  · rintro ⟨⟨ha,hb,hd⟩,rfl⟩
    refine ⟨a.toFinset,subset_union_left,⟨ha,rfl⟩,hb,?_⟩
    ext x; simp; specialize hd (a:=x); tauto

lemma part_sum (s : Finset α) (F : List α → List α → R) :
    ∑ p ∈ parts s, F p.1 p.2 =
    ∑ u ∈ s.powerset, ∑ a ∈ words u, ∑ b ∈ words (s\u), F a b := by
  rw [parts, sum_biUnion]; swap
  · intro p hp q hq hpq; apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    exact hpq ((mem_words.mp (mem_product.mp h).1).2.symm.trans
        (mem_words.mp (mem_product.mp h').1).2)
  exact sum_congr rfl fun _ _ => sum_product _ _ _

lemma part_cuts (s : Finset α) (F : List α → List α → R) :
    ∑ p ∈ parts s, F p.1 p.2 =
    ∑ l ∈ words s, ∑ k ∈ range (l.length+1), F (l.take k) (l.drop k) := by
  rw [sum_sigma']
  apply sum_nbij' (fun p => ⟨p.1++p.2,p.1.length⟩)
    (fun z => (z.1.take z.2,z.1.drop z.2))
  · rintro ⟨a,b⟩ hp; simp [mem_parts.mp hp]
  · rintro ⟨l,k⟩ h; exact mem_parts.mpr (by simpa using (mem_sigma.mp h).1)
  · rintro ⟨a,b⟩ h; simp
  · rintro ⟨l,k⟩ h
    have hk := mem_range.mp (mem_sigma.mp h).2
    change k < l.length+1 at hk
    simp [show k ≤ l.length by omega]
  · rintro ⟨a,b⟩ h; simp

lemma sum_word_rev (s : Finset α) (F : List α → R) :
    ∑ l ∈ words s, F l.reverse = ∑ l ∈ words s, F l := by
  apply sum_nbij' List.reverse List.reverse <;> simp [mem_words]

/-- The empty word has weight one. Each nonempty Eulerian polynomial is multiplied by 1 + t. -/
def pairedEuler (t : R) (E : Family α R) : Family α R := scalar (1+t) * E + scalar (-t)

lemma pairedEuler_val (t : R) (E : Family α R) (s : Finset α) :
    pairedEuler t E s = (1+t)*E s + (if s=∅ then -t else 0) := by
  change ((scalar (1+t) : Family α R) * E) s + _ = _
  rw [sc_mul]; rfl

/-- On the right of a new maximum, a nonempty word gains one descent. -/
def rightEuler (t : R) (E : Family α R) : Family α R :=
  scalar t * E + scalar (1-t)

lemma tail_val (t : R) (E : Family α R) (s : Finset α) :
    rightEuler t E s = t*E s + (if s=∅ then 1-t else 0) := by
  change ((scalar t : Family α R)*E) s + _ = _; rw [sc_mul]; rfl

lemma cons_word {s : Finset α} {m : α} (hm : m ∉ s) {a b : List α} :
    a ++ m::b ∈ words (insert m s) ↔ a ++ b ∈ words s := by
  rw [mem_words, mem_words, List.nodup_middle, List.nodup_cons]
  have hh := List.toFinset_eq_of_perm _ _ (List.perm_middle (l₁:=a) (l₂:=b) (a:=m))
  rw [hh, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hx,hn⟩,hs⟩
    refine ⟨hn,?_⟩
    have hx' : m ∉ (a++b).toFinset := by simpa using hx
    simpa only [erase_insert hx', erase_insert hm] using congrArg (fun u : Finset α => u.erase m) hs
  · rintro ⟨hn,hs⟩
    have hx : m ∉ (a++b).toFinset := hs ▸ hm
    exact ⟨⟨by simpa using hx,hn⟩,congrArg _ hs⟩

lemma sum_with_max {s : Finset α} {m : α} (hm : m ∉ s) (F : List α → R) :
    ∑ l ∈ words (insert m s), F l = ∑ p ∈ parts s, F (p.1++m::p.2) := by
  symm
  apply sum_bij (fun (z : List α × List α) _ => z.1 ++ m::z.2)
  · rintro ⟨a,b⟩ h; exact (cons_word hm).mpr (mem_parts.mp h)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    have hs := (mem_words.mp (mem_parts.mp h)).2
    have hnm : m ∉ a++b := by simpa [← hs] using hm
    simp only [List.mem_append, not_or] at hnm
    obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hnm.1 hnm.2).mp e
    rfl
  · intro l hl
    have hx : m ∈ l := by
      rw [← List.mem_toFinset, (mem_words.mp hl).2]; simp
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    exact ⟨(a,b),mem_parts.mpr ((cons_word hm).mp hl),rfl⟩
  · intros; rfl

variable [Inhabited α]

def euler (t : R) : Family α R := fun s => ∑ l ∈ words s, t ^ desc l

def ballots (t : R) (flip : Bool) : Family α R := fun s =>
  ∑ l ∈ words s, if ballot l then t ^ (if flip then s.card - desc l else desc l) else 0

lemma ballot_product (t : R) :
    (ballots t true * ballots t false : Family α R) = pairedEuler t (euler t) := by
  funext s
  change conv _ _ s = _
  rw [pairedEuler_val]
  by_cases hs : s=∅
  · subst s
    have hh : ballot ([] : List α) := by simp [ballot]
    simp only [conv, powerset_empty, sum_singleton, sdiff_self, ballots, euler, words_empty,
      hh, if_true, card_empty, Bool.false_eq_true, if_false, desc, List.length_nil,
      count_zero, pow_zero, zero_tsub, mul_one, add_neg_cancel_right, bot_eq_empty]
  rw [if_neg hs, add_zero]
  let F (a b : List α) := if ballot a.reverse ∧ ballot b then
    t^(a.length - desc a.reverse + desc b) else 0
  calc
    _ = ∑ p ∈ parts s, F p.1 p.2 := by
      rw [part_sum]
      apply sum_congr rfl
      intro u hu
      change (∑ a ∈ words u, _) * (∑ b ∈ words _, _) = _
      rw [sum_mul]
      rw [← sum_word_rev u]
      apply sum_congr rfl; intro a ha
      rw [mul_sum]
      apply sum_congr rfl; intro b hb
      have he := length_word ha
      by_cases h : ballot a.reverse <;> by_cases h' : ballot b <;>
        simp [F,h,h',he,pow_add]
    _ = _ := by
      rw [part_cuts]
      unfold euler
      rw [mul_sum]
      apply sum_congr rfl; intro l hl
      have hn : 0 < l.length := by rw [length_word hl]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      rw [show (1+t)*t^desc l = t^desc l+t^(desc l+1) by rw [pow_succ]; ring, ← cut_sum t l (mem_words.mp hl).1 hn]
      · apply sum_congr rfl; intro k hk
        have h : k ≤ l.length := by have := mem_range.mp hk; omega
        simp [F,cutExp,h]


@[simp] lemma desc_nil : desc ([] : List α) = 0 := by simp [desc]
@[simp] lemma desc_single (m : α) : desc [m] = 0 := by simp [desc]
lemma desc_cons (a b : α) (l : List α) :
    desc (a::b::l) = desc (b::l) + (if b<a then 1 else 0) := by
  simp only [desc, List.length_cons, Nat.add_sub_cancel, count, sum_range_succ', step,
    List.getElem!_cons_succ, List.getElem!_cons_zero]

lemma desc_max {m : α} (a b : List α) (hm : ∀ i ∈ a++b, i < m) :
    desc (a++m::b) = desc a + desc b + (if b=[] then 0 else 1) := by
  induction a with
  | nil =>
    cases b with
    | nil => simp
    | cons x b => simp [desc_cons, hm x (by simp)]
  | cons x a ih =>
    cases a with
    | nil =>
      simp only [List.cons_append,List.nil_append, desc_cons]
      have hxm := hm x (by simp)
      simpa [not_lt.mpr hxm.le] using ih (by simp_all)
    | cons y a =>
      simp only [List.cons_append, desc_cons]
      have hr := ih (fun i hi => hm i (by simp at hi ⊢; tauto))
      simp only [List.cons_append] at hr
      omega

/-- Split a word immediately before and after its largest letter. -/
lemma euler_insert (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    euler t (insert m s) = (euler t * rightEuler t (euler t) : Family α R) s := by
  have hnm : m ∉ s := fun h => (hm m h).false
  change ∑ l ∈ words (insert m s), t ^ desc l = conv _ _ s
  rw [sum_with_max hnm, part_sum s (fun a b => t ^ desc (a ++ m :: b))]
  apply sum_congr rfl; intro u hu
  rw [tail_val]
  by_cases h : s\u = ∅
  · simp [h,euler]
    apply sum_congr rfl; intro a ha
    have hx : ∀ x ∈ a++[], x < m := by
      intro x h; apply hm; apply mem_powerset.mp hu
      rw [← (mem_words.mp ha).2]; simpa using h
    simp [desc_max a [] hx]
  · rw [if_neg h,add_zero]
    change _ = (∑ a ∈ words u, _) * (t * ∑ b ∈ words (s\u), _)
    rw [sum_mul]; apply sum_congr rfl; intro a ha
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro b hb
    have hb' : b ≠ [] := by rintro rfl; exact h (mem_words.mp hb).2.symm
    rw [desc_max a b, if_neg hb', pow_succ, pow_add]; ring
    intro x hx
    apply hm
    rcases List.mem_append.mp hx with h₁|h₂
    · apply mem_powerset.mp hu; rw [← (mem_words.mp ha).2]; simpa
    · apply (sdiff_subset : s\u ⊆ s); rw [← (mem_words.mp hb).2]; simpa

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [LinearOrder α]
variable {R : Type*} [CommRing R]

@[simp] lemma scalar_add (x y : R) : (scalar (x+y) : Family α R) = scalar x + scalar y := by
  funext u; change (if u=∅ then x+y else 0) = (if u=∅ then x else 0)+(if u=∅ then y else 0)
  split <;> simp_all

@[simp] lemma scalar_neg (x : R) : (scalar (-x) : Family α R) = -scalar x := by
  funext u; change (if u=∅ then -x else 0) = -(if u=∅ then x else 0)
  split <;> simp
@[simp] lemma scalar_one : (scalar (1:R) : Family α R) = 1 := rfl

lemma clip_unit (s : Finset α) : clip s (1 : Family α R) = 1 := clip_scalar s 1
lemma deriv_unit (s : Finset α) (m : α) : deriv s m (1 : Family α R) = 0 := deriv_scalar s m 1

def signed (f : Family α R) : Family α R := fun s => (-1 : R)^s.card * f s

lemma signed_mul (f g : Family α R) : signed (f*g) = signed f * signed g := by
  funext s; change (-1:R)^s.card * conv f g s = conv (signed f) (signed g) s
  unfold conv; rw [mul_sum]; apply sum_congr rfl; intro p hp
  have h : s.card = p.card + (s\p).card := by
    rw [card_sdiff_of_subset (mem_powerset.mp hp)]
    have := card_le_card (mem_powerset.mp hp); omega
  rw [h,pow_add]; unfold signed; ring

lemma signed_add {β : Type*} (f g : Family β R) : signed (f+g) = signed f + signed g := by
  funext s; exact mul_add _ _ _
lemma signed_scalar (t : R) : signed (scalar t : Family α R) = scalar t := by
  funext u; by_cases h : u=∅ <;> simp [signed,scalar,delta,h]

@[simp] lemma signed_tail (t : R) (E : Family α R) :
    signed (rightEuler t E) = rightEuler t (signed E) := by
  simp [rightEuler,signed_add,signed_mul,signed_scalar]

variable [Inhabited α]

lemma deriv_euler (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (euler t) = clip s (euler t * rightEuler t (euler t)) := by
  apply clip_ext; exact fun u hu => euler_insert t (fun x hx => hm x (hu hx))

lemma deriv_signed_euler (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (signed (euler t)) = -clip s (signed (euler t) * rightEuler t (signed (euler t))) := by
  rw [← clip_minus, ← signed_tail, ← signed_mul]
  apply clip_ext; intro u hu
  change (-1:R)^(insert m u).card * euler t (insert m u) = -((-1:R)^u.card * _)
  rw [card_insert_of_notMem (fun h => (hm m (hu h)).false),pow_succ,
    euler_insert t (fun x hx => hm x (hu hx))]
  ring

/-- If E is the Eulerian family, then signed E times pairedEuler E equals rightEuler E.
Induct on the alphabet, using the product rule and the split at the largest letter. -/
lemma signed_identity (t : R) (s : Finset α) :
    clip s (signed (euler t) * pairedEuler t (euler t)) = clip s (rightEuler t (euler t)) := by
  induction s using induction_on_max with
  | empty =>
    apply clip_ext; intro u hu; have := subset_empty.mp hu; subst u
    change conv _ _ ∅ = _
    simp [conv, signed, pairedEuler_val, tail_val, euler]
  | insert m s hm ih =>
    apply clip_insert_eq ih
    have hnm : m ∉ s := fun h => (hm m h).false
    simp only [pairedEuler, rightEuler, clip_plus, clip_times, clip_scalar, scalar_add, scalar_one,
      scalar_neg, sub_eq_add_neg] at ih
    rw [deriv_times hnm, deriv_signed_euler t hm]
    simp only [pairedEuler,rightEuler, deriv_plus, deriv_times hnm, deriv_scalar,
      zero_mul, zero_add, add_zero, deriv_euler t hm, clip_plus, clip_times, clip_scalar,
      scalar_add, scalar_one, scalar_neg, sub_eq_add_neg, clip_unit, deriv_unit, clip_minus, deriv_minus, neg_zero] at *
    linear_combination (-(clip s (signed (euler t)) * scalar t + (1 - scalar t)) +
      (scalar t * clip s (euler t) + (1 - scalar t))) * ih

/-- Adding the signed family cancels odd-sized tails. The scalar term adjusts the empty tail. -/
def oddKernel (t : R) (E : Family α R) :=
  scalar t * (E + signed E) + scalar (1-t)

lemma deriv_pairedEuler (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (pairedEuler t (euler t)) = clip s (oddKernel t (euler t) * pairedEuler t (euler t)) := by
  have hnm : m ∉ s := fun h => (hm m h).false
  have ih := signed_identity t s
  unfold pairedEuler rightEuler at ih
  unfold pairedEuler oddKernel
  simp only [deriv_plus, deriv_times hnm, deriv_scalar, zero_mul, zero_add, add_zero,
    deriv_euler t hm, rightEuler, clip_times, clip_plus, clip_scalar, sub_eq_add_neg,
    scalar_add, scalar_neg, scalar_one, clip_unit, deriv_unit, clip_minus, deriv_minus, neg_zero] at *
  linear_combination - scalar t * ih

lemma prod_unique (t : R) (P Q : Family α R) (hp : P ∅ = 1) (hq : Q ∅ = 1)
    (C D : α → Family α R)
    (hP : ∀ s m, (∀ x ∈ s, x < m) → deriv s m P = clip s (C m * P))
    (hQ : ∀ s m, (∀ x ∈ s, x < m) → deriv s m Q = clip s (D m * Q))
    (hK : ∀ s m, (∀ x ∈ s, x < m) → clip s (C m + D m) = clip s (oddKernel t (euler t))) :
    P*Q = pairedEuler t (euler t) := by
  suffices H : ∀ s, clip s (P*Q) = clip s (pairedEuler t (euler t)) by
    funext s; simpa only [clip_at Subset.rfl] using congrFun (H s) s
  intro s; induction s using induction_on_max with
  | empty =>
    apply clip_ext; intro u hu; obtain rfl := subset_empty.mp hu
    have aux (f g : Finset α → R) : conv f g ∅ = f ∅ * g ∅ := by simp [conv]
    calc
      _ = P ∅ * Q ∅ := aux P Q
      _ = _ := by rw [hp,hq]; simp [pairedEuler_val,euler]
  | insert m s hm ih =>
    apply clip_insert_eq ih
    rw [deriv_times (fun h => (hm m h).false), hP s m hm, hQ s m hm, deriv_pairedEuler t hm, clip_times s (oddKernel t (euler t)) (pairedEuler t (euler t)),
      ← ih, ← hK s m hm]
    simp only [clip_times, clip_plus]; ring

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset Equiv Equiv.Perm
variable {α : Type*} [LinearOrder α] [Fintype α]
variable {R : Type*} [CommRing R]

def perms (s : Finset α) : Finset (Perm α) := univ.filter fun f => f.support ⊆ s
@[simp] lemma mem_perms {s : Finset α} {f : Perm α} : f ∈ perms s ↔ f.support ⊆ s := by simp [perms]
@[simp] lemma perms_empty : perms (∅ : Finset α) = {1} := by ext; simp

def tails (s : Finset α) : Finset (List α × Perm α) :=
  s.powerset.biUnion fun u => words u ×ˢ perms (s\u)

lemma mem_tails {s : Finset α} {w : List α} {f : Perm α} :
    (w,f) ∈ tails s ↔ w.Nodup ∧ w.toFinset ⊆ s ∧ f.support ⊆ s\w.toFinset := by
  simp only [tails,mem_biUnion,mem_powerset,mem_product,mem_words,mem_perms]
  constructor
  · rintro ⟨u,hu,⟨hn,rfl⟩,hf⟩; exact ⟨hn,hu,hf⟩
  · rintro ⟨hn,hu,hf⟩; exact ⟨_,hu,⟨hn,rfl⟩,hf⟩

lemma tail_sum (s : Finset α) (F : List α → Perm α → R) :
    ∑ p ∈ tails s, F p.1 p.2 =
    ∑ u ∈ s.powerset, ∑ a ∈ words u, ∑ b ∈ perms (s\u), F a b := by
  rw [tails, sum_biUnion]; swap
  · intro p hp q hq hpq; apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    exact hpq ((mem_words.mp (mem_product.mp h).1).2.symm.trans
        (mem_words.mp (mem_product.mp h').1).2)
  exact sum_congr rfl fun _ _ => sum_product _ _ _

lemma cycle_supp {m : α} {w : List α} (hn : (m::w).Nodup) (h : w ≠ []) :
    (m::w).formPerm.support = insert m w.toFinset := by
  rw [List.support_formPerm_of_nodup _ hn, List.toFinset_cons]
  rintro x he; injection he with _ he; exact h he

lemma root_data {s : Finset α} {m : α} (hm : m ∉ s) {w : List α} {f : Perm α}
    (h : (w,f) ∈ tails s) :
    (m::w).Nodup ∧ f.Disjoint (m::w).formPerm ∧ f m=m ∧
      (f*(m::w).formPerm).support ⊆ insert m s := by
  obtain ⟨hn,hw,hf⟩ := mem_tails.mp h
  have hnm : m ∉ w := fun hy => hm (hw (List.mem_toFinset.mpr hy))
  have hc : (m::w).Nodup := List.nodup_cons.mpr ⟨hnm,hn⟩
  have hs : (m::w).formPerm.support ⊆ insert m w.toFinset := by
    intro x hx; simpa using List.mem_of_formPerm_apply_ne (mem_support.mp hx)
  have hfm : f m=m := notMem_support.mp (fun h => hm (mem_sdiff.mp (hf h)).1)
  have hd : f.Disjoint (m::w).formPerm := by
    apply disjoint_iff_disjoint_support.mpr; apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp (hs hy) with rfl | hi
    · exact (mem_support.mp hx) hfm
    · exact (mem_sdiff.mp (hf hx)).2 hi
  refine ⟨hc,hd,hfm,?_⟩
  rw [hd.support_mul]
  exact union_subset ((hf.trans sdiff_subset).trans (subset_insert _ _)) (hs.trans (insert_subset_insert _ hw))

lemma cycle_root {m : α} {w : List α} (hn : (m::w).Nodup) :
    (m::w).formPerm.cycleOf m = (m::w).formPerm := by
  cases w with
  | nil => simp only [List.formPerm_singleton]; exact cycleOf_one m
  | cons a w =>
    apply (List.isCycle_formPerm hn (by simp)).cycleOf_eq
    exact mem_support.mp (by rw [cycle_supp hn (by simp)]; simp)

lemma cycle_tail {m : α} {w : List α} (hn : (m::w).Nodup) :
    ((m::w).formPerm.toList m).tail = w := by
  cases w with
  | nil => simp
  | cons a w =>
    have h := toList_formPerm_nontrivial (m::a::w) (by simp) hn
    change (m::a::w).formPerm.toList m = _ at h
    rw [h]; rfl

/-- The cycle through m has a unique linear representation starting at m. A fixed
point corresponds to an empty tail. The residual permutation uses the other letters. -/
lemma sum_perms_insert {s : Finset α} {m : α} (hm : m ∉ s) (F : Perm α → R) :
    ∑ f ∈ perms (insert m s), F f = ∑ z ∈ tails s, F (z.2 * (m::z.1).formPerm) := by
  symm
  apply sum_bij (fun (z : List α × Perm α) _ => z.2 * (m::z.1).formPerm)
  · rintro ⟨a,f⟩ h; exact mem_perms.mpr (root_data hm h).2.2.2
  · rintro ⟨a,f⟩ ha ⟨b,g⟩ hb e
    obtain ⟨hna,hda,hfa,_⟩ := root_data hm ha
    obtain ⟨hnb,hdb,hgb,_⟩ := root_data hm hb
    have eqc := congrArg (fun p : Perm α => p.cycleOf m) e
    dsimp only at eqc e
    rw [hda.commute.eq,cycleOf_mul_of_apply_right_eq_self hda.symm.commute m hfa,cycle_root hna,
      hdb.commute.eq,cycleOf_mul_of_apply_right_eq_self hdb.symm.commute m hgb,cycle_root hnb] at eqc
    have eqw := congrArg (fun p : Perm α => (p.toList m).tail) eqc
    simp only [cycle_tail hna,cycle_tail hnb] at eqw
    subst b
    exact Prod.ext rfl (mul_right_cancel e)
  · intro f hf
    have hf' := mem_perms.mp hf
    by_cases hfm : f m=m
    · refine ⟨([],f),mem_tails.mpr ⟨by simp,by simp,?_⟩,by simp⟩
      simp only [List.toFinset_nil,sdiff_empty]
      intro x hx
      rcases mem_insert.mp (hf' hx) with rfl|h
      · exact False.elim ((mem_support.mp hx) hfm)
      · exact h
    have hm' := mem_support.mpr hfm
    have hpos := length_toList_pos_of_mem_support f m hm'
    obtain ⟨w,hw⟩ : ∃ w, f.toList m = m::w := by
      have hh := f.toList_getElem_zero m hm'
      cases he : f.toList m with
      | nil => simp [he] at hpos
      | cons x w =>
        refine ⟨w,?_⟩
        simp_all
    have hn := f.nodup_toList m
    rw [hw] at hn
    have hwne : w ≠ [] := by rintro rfl; exact f.toList_ne_singleton m m hw
    let c := (m::w).formPerm
    have hc : c = f.cycleOf m := by rw [← formPerm_toList,hw]
    let g := f*c⁻¹
    have hd : g.Disjoint c := disjoint_mul_inv_of_mem_cycleFactorsFinset
      (hc ▸ cycleOf_mem_cycleFactorsFinset_iff.mpr hm')
    have hprod : g*c=f := inv_mul_cancel_right f c
    have hs : c.support = insert m w.toFinset := cycle_supp hn hwne
    have hsub : g.support ∪ c.support ⊆ insert m s := by rwa [← hd.support_mul,hprod]
    have hwsub : w.toFinset ⊆ s := by
      intro x hx
      have h' : x ∈ c.support := hs ▸ mem_insert_of_mem hx
      rcases mem_insert.mp (hsub (mem_union_right _ h')) with rfl | h
      · exact False.elim ((List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hx))
      · exact h
    refine ⟨(w,g),mem_tails.mpr ⟨(List.nodup_cons.mp hn).2,hwsub,?_⟩,hprod⟩
    intro x hx
    have hc' : x ∉ c.support := (Finset.disjoint_left.mp hd.disjoint_support) hx
    rw [hs,mem_insert,not_or] at hc'
    exact mem_sdiff.mpr ⟨(mem_insert.mp (hsub (mem_union_left _ hx))).resolve_left hc'.1,hc'.2⟩
  · intros; rfl

def down (f : Perm α) := (f.support.filter (fun x => f x < x)).card
def up (f : Perm α) := (f.support.filter (fun x => x < f x)).card
def mass (f : Perm α) := ∑ c ∈ f.cycleFactorsFinset, min (up c) (down c)

lemma up_down (f : Perm α) : up f + down f = f.support.card := by
  have h := card_filter_add_card_filter_not (s:=f.support) (fun x => x < f x)
  rw [up,down,← h]; congr 2
  apply filter_congr; intro x hx; have h := mem_support.mp hx
  exact ⟨fun hl => not_lt.mpr hl.le, fun hn => lt_of_le_of_ne (not_lt.mp hn) h⟩

@[simp] lemma mass_one : mass (1 : Perm α) = 0 := by simp [mass]
lemma mass_mul {f g : Perm α} (h : f.Disjoint g) : mass (f*g) = mass f + mass g := by
  simp [mass,h.cycleFactorsFinset_mul_eq_union,sum_union h.disjoint_cycleFactorsFinset]

lemma odd_mul_perm {β : Type*} {f g : Perm β} (h : f.Disjoint g) :
    Odd (orderOf (f*g)) ↔ Odd (orderOf f) ∧ Odd (orderOf g) := by
  rw [h.orderOf]
  exact ⟨fun h => ⟨h.of_dvd_nat (Nat.dvd_lcm_left ..), h.of_dvd_nat (Nat.dvd_lcm_right ..)⟩,
    fun ⟨a,b⟩ => (a.mul b).of_dvd_nat (Nat.lcm_dvd_mul ..)⟩

lemma mass_bound (f : Perm α) : 2*mass f ≤ f.support.card ∧
    (Odd (orderOf f) → f ≠ 1 → 2*mass f < f.support.card) := by
  induction f using cycle_induction_on with
  | base_one => simp
  | base_cycles c hc =>
    simp only [mass,hc.cycleFactorsFinset_eq_singleton,sum_singleton,hc.orderOf]
    have := up_down c
    constructor
    · omega
    · rintro ⟨k,hk⟩ _; omega
  | induction_disjoint c f hd hc ic hf =>
    rw [mass_mul hd, hd.card_support_mul, odd_mul_perm hd]
    refine ⟨by omega, fun h _ => ?_⟩
    have h' := ic.2 h.1 hc.ne_one; omega

def weightDegree (flip : Bool) (k d : ℕ) := if flip then k-d else d

def oddPerms (t : R) (flip : Bool) : Family α R := fun s =>
  ∑ f ∈ perms s, if Odd f.cycleType.lcm then t ^ weightDegree flip s.card (mass f) else 0

lemma oddPerms_val (t : R) (flip : Bool) (s : Finset α) :
    oddPerms t flip s = ∑ f ∈ perms s, if Odd (orderOf f) then t ^ weightDegree flip s.card (mass f) else 0 := by
  simp only [oddPerms,lcm_cycleType]

@[simp] lemma oddPerms_empty (t : R) (flip : Bool) : oddPerms t flip (∅ : Finset α) = 1 := by
  simp [oddPerms,weightDegree]

variable [Inhabited α]

lemma down_root {m : α} {w : List α} (hn : (m::w).Nodup) (hw : w ≠ [])
    (hm : ∀ x ∈ w, x < m) :
    down (m::w).formPerm = desc (m::w) := by
  let l := m::w
  have hs : l.formPerm.support = l.toFinset := by simpa only [l,List.toFinset_cons] using cycle_supp hn hw
  change down l.formPerm = desc l
  rw [down,hs,desc,count]
  unfold step
  rw [← card_filter]
  symm
  apply card_bij (fun i _ => l[i]!)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have h₁ : i+1 < l.length := by omega
    have h₀ : i < l.length := by omega
    apply mem_filter.mpr
    rw [get_at l h₀]
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.formPerm_apply_getElem l hn i h₀, Nat.mod_eq_of_lt h₁]
    simpa [get_at l h₀,get_at l h₁] using he
  · intro i hi j hj e
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hj).1
    rw [get_at l (show i < l.length by omega),get_at l (show j < l.length by omega)] at e
    exact hn.getElem_inj_iff.mp e
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    rw [List.formPerm_apply_getElem l hn i hi] at he
    have h₁ : i+1 < l.length := by
      by_contra! hh
      simp only [show i+1=l.length by omega, Nat.mod_self] at he
      have hle : ∀ x ∈ l, x ≤ m := by
        intro x hx; rcases List.mem_cons.mp hx with rfl|h
        · rfl
        · exact (hm x h).le
      exact (hle _ (List.getElem_mem hi)).not_gt he
    simp only [Nat.mod_eq_of_lt h₁] at he
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,get_at l hi⟩
    simpa [get_at l h₁,get_at l hi] using he

/-- In a nontrivial cycle starting at its maximum, the first edge descends and the
closing edge ascends. This leaves the ordinary comparisons of the tail. -/
def cycleMin (w : List α) := if w=[] then 0 else min (1 + desc w) (w.length - desc w)
lemma root_mass_order {m : α} {w : List α} (hn : (m::w).Nodup) (hm : ∀ x ∈ w, x < m) :
    mass (m::w).formPerm = cycleMin w ∧ orderOf (m::w).formPerm = w.length+1 := by
  by_cases h : w=[]
  · subst w; simp [cycleMin]
  have hlen : 2 ≤ (m::w).length := by cases w <;> simp_all
  have hc := List.isCycle_formPerm hn hlen
  have hs := cycle_supp hn h
  have hnm : m ∉ w.toFinset := by simpa using (List.nodup_cons.mp hn).1
  have hcard : (m::w).formPerm.support.card = w.length+1 := by
    rw [hs,card_insert_of_notMem hnm,List.toFinset_card_of_nodup (List.nodup_cons.mp hn).2]
  have hd := down_root hn h hm
  have hmax := desc_max ([] : List α) w (m:=m) (by simpa using hm)
  simp [h] at hmax
  have hh := up_down (m::w).formPerm
  simp only [mass,hc.cycleFactorsFinset_eq_singleton,sum_singleton,hc.orderOf,hcard,and_true,
    cycleMin,if_neg h]
  omega

def cycleWeights (t : R) (flip : Bool) : Family α R := fun u =>
  ∑ w ∈ words u, if Even w.length then t^(weightDegree flip (w.length+1) (cycleMin w)) else 0

lemma deriv_oddPerms (t : R) (flip : Bool) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (oddPerms t flip) = clip s (cycleWeights t flip * oddPerms t flip) := by
  apply clip_ext; intro v hv
  have hnm : m ∉ v := fun h => (hm m (hv h)).false
  change oddPerms t flip (insert m v) = conv _ _ v
  rw [oddPerms_val]
  rw [sum_perms_insert hnm, tail_sum v (fun w f => if Odd (orderOf (f*(m::w).formPerm)) then
    t^weightDegree flip (insert m v).card (mass (f*(m::w).formPerm)) else 0)]
  apply sum_congr rfl; intro u hu
  have hus := mem_powerset.mp hu
  rw [oddPerms_val]
  change _ = (∑ w ∈ words u, _) * (∑ f ∈ perms (v\u), _)
  rw [sum_mul]; apply sum_congr rfl; intro w hw
  rw [mul_sum]; apply sum_congr rfl; intro f hf
  obtain ⟨hn,hd,_,_⟩ := root_data hnm (w:=w) (f:=f) (by
    unfold tails; exact mem_biUnion.mpr ⟨_,hu,mem_product.mpr ⟨hw,hf⟩⟩)
  have hlt : ∀ x ∈ w, x < m := fun x hx => hm x (hv (hus
    ((mem_words.mp hw).2 ▸ List.mem_toFinset.mpr hx)))
  obtain ⟨hma,ho⟩ := root_mass_order hn hlt
  simp only [mass_mul hd, hma, odd_mul_perm hd, ho, Nat.odd_add_one]
  by_cases he : Even w.length <;> by_cases hf' : Odd (orderOf f) <;> simp [he,hf']
  rw [← pow_add]
  congr 1
  have h₁ := (mass_bound f).1
  have h₂ := card_le_card (mem_perms.mp hf)
  have h₃ := length_word hw
  have h₄ := card_le_card hus
  have h₅ : cycleMin w ≤ w.length + 1 := by
    unfold cycleMin; split <;> omega
  rw [card_insert_of_notMem hnm,card_sdiff_of_subset hus]
  rw [card_sdiff_of_subset hus] at h₂
  cases flip <;> simp [weightDegree] <;> omega

lemma small_pair {β : Type*} [LinearOrder β] [Inhabited β] (t : R) (w : List β) (hn : w.Nodup) (hw : w ≠ []) :
    t^(weightDegree false (w.length+1) (cycleMin w)) + t^(weightDegree true (w.length+1) (cycleMin w)) =
      t*t^desc w + t*t^desc w.reverse := by
  have hpos : 0<w.length := List.length_pos_iff.mpr hw
  have hr := rev_count w hn hpos
  simp only [weightDegree, Bool.false_eq_true, if_false, if_true, cycleMin, if_neg hw]
  rw [← pow_succ', ← pow_succ']
  by_cases h : 1 + desc w ≤ w.length - desc w
  · rw [min_eq_left h, Nat.add_comm 1, show w.length+1-(desc w+1)=desc w.reverse+1 by omega]
  · rw [min_eq_right (by omega), show w.length-desc w = desc w.reverse+1 by omega,
      show w.length+1-(desc w.reverse+1)=desc w+1 by omega, add_comm]

/-- Reversing the tail exchanges the two cyclic counts, so their combined weight
on a nonempty even tail is twice its Eulerian weight times t. -/
lemma cycle_pair {α : Type*} [LinearOrder α] [Inhabited α] (t : R) : (cycleWeights t true + cycleWeights t false : Family α R) =
    oddKernel t (euler t) := by
  funext u
  change (∑ w ∈ words u, _) + (∑ w ∈ words u, _) =
    ((scalar t * (euler t + signed (euler t))) : Family α R) u + _
  rw [sc_mul]
  change _ = t*(euler t u + (-1:R)^u.card * euler t u) + delta (1-t) u
  by_cases h : u=∅
  · subst u; simp [delta,euler,cycleMin,weightDegree]; ring
  rw [delta,if_neg h, add_zero, ← sum_add_distrib]
  by_cases he : Even u.card
  · rw [he.neg_one_pow, one_mul]
    calc
      _ = ∑ w ∈ words u, (t*t^desc w.reverse + t*t^desc w) := by
        apply sum_congr rfl; intro w hw
        have hh : Even w.length := length_word hw ▸ he
        have hne : w ≠ [] := by rintro rfl; exact h (mem_words.mp hw).2.symm
        simp only [if_pos hh]
        rw [add_comm,small_pair t w (mem_words.mp hw).1 hne,add_comm]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_word_rev u (fun w => t^desc w)]
        unfold euler; ring
  · have ho := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow, neg_one_mul, add_neg_cancel, mul_zero]
    apply sum_eq_zero; intro w hw; simp [length_word hw, he]

lemma equal_products (t : R) :
    (ballots t true * ballots t false : Family α R) = oddPerms t true * oddPerms t false := by
  rw [ballot_product]
  symm
  apply prod_unique t _ _ (oddPerms_empty t true) (oddPerms_empty t false)
    (fun _ => cycleWeights t true) (fun _ => cycleWeights t false)
  · exact fun _ _ h => deriv_oddPerms t true h
  · exact fun _ _ h => deriv_oddPerms t false h
  · intro s m h; rw [cycle_pair]

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset Equiv Equiv.Perm Polynomial
variable {α : Type*} [LinearOrder α] [Inhabited α]

lemma ballot_bound {s : Finset α} (hs : s.Nonempty) {l : List α} (hl : l ∈ words s)
    (hb : ballot l) : 2*desc l < s.card := by
  have len := length_word hl
  have hpos := card_pos.mpr hs
  have hh := hb (l.length-1) (by omega)
  unfold height at hh; unfold desc; omega

lemma perm_bound {β : Type*} [LinearOrder β] [Fintype β] {s : Finset β} (hs : s.Nonempty) {f : Perm β} (hf : f ∈ perms s)
    (ho : Odd (orderOf f)) : 2*mass f < s.card := by
  by_cases h : f=1
  · subst f; simpa using card_pos.mpr hs
  exact lt_of_lt_of_le ((mass_bound f).2 ho h) (card_le_card (mem_perms.mp hf))

lemma enumer_coeff {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p]
    (a : β → ℕ) (d : ℕ) :
    (∑ i ∈ s, if p i then (X : ℤ[X])^a i else 0).coeff d =
      ((s.filter fun i => p i ∧ a i = d).card : ℤ) := by
  rw [finsetSum_coeff,card_filter]
  push_cast
  apply sum_congr rfl; intro i hi
  by_cases h : p i <;> by_cases he : a i=d <;> simp_all [coeff_X_pow, eq_comm]

lemma zero_enum {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p]
    (a : β → ℕ) (d : ℕ) (h : ∀ i ∈ s, p i → a i ≠ d) :
    (∑ i ∈ s, if p i then (X : ℤ[X])^a i else 0).coeff d = 0 := by
  rw [enumer_coeff]; simp only [Int.natCast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun i hi ⟨hp,ha⟩ => h i hi hp ha

@[simp] lemma ballots_empty {R : Type*} [CommRing R] (t : R) (flip : Bool) :
    ballots t flip (∅ : Finset α) = 1 := by
  have hh : ballot ([] : List α) := by simp [ballot]
  simp [ballots,hh]

lemma conv_ends {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] {s : Finset α} (hs : s ≠ ∅)
    (a b c d : Finset α → R) (ha : a ∅=1) (hb : b ∅=1) (hc : c ∅=1) (hd : d ∅=1)
    (ih : ∀ p ⊂ s, a p=c p ∧ b p=d p) (h : conv a b s = conv c d s) :
    a s + b s = c s + d s := by
  have e : (∑ p ∈ s.powerset, (a p*b (s\p) - c p*d (s\p))) = 0 := by
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr h
  have hh : (∑ p ∈ s.powerset, (a p*b (s\p) - c p*d (s\p))) =
      ∑ p ∈ s.powerset, ((if p=s then a s-c s else 0)+(if p=∅ then b s-d s else 0)) := by
    apply sum_congr rfl; intro p hp
    by_cases h₁ : p=s
    · subst p; simp [hs,hb,hd]
    by_cases h₂ : p=∅
    · subst p; simp [Ne.symm hs,ha,hc]
    have hp' : p ⊂ s := ssubset_of_subset_of_ne (mem_powerset.mp hp) h₁
    have hsub : s\p ⊂ s := by
      apply ssubset_of_subset_of_ne sdiff_subset; intro eq
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h₂
      have hx' := mem_powerset.mp hp hx
      exact (mem_sdiff.mp (eq ▸ hx')).2 hx
    simp [h₁,h₂,(ih _ hp').1,(ih _ hsub).2]
  rw [hh,sum_add_distrib] at e
  simp at e
  linear_combination e

/-- Proper subset contributions agree by induction. The two end terms give the
ordinary and complementary polynomials, whose degrees lie on opposite sides of half the size. -/
lemma weights_eq [Fintype α] (s : Finset α) :
    ballots (X : ℤ[X]) true s = oddPerms X true s ∧
    ballots (X : ℤ[X]) false s = oddPerms X false s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s=∅
    · subst s; simp
    have hs := nonempty_iff_ne_empty.mpr h
    have he := conv_ends h (ballots (X : ℤ[X]) true) (ballots X false)
      (oddPerms X true) (oddPerms X false) (ballots_empty ..) (ballots_empty ..)
      (oddPerms_empty ..) (oddPerms_empty ..) ih (congrFun (equal_products (α:=α) X) s)
    have hl : ballots (X : ℤ[X]) false s = oddPerms X false s := by
      ext d
      by_cases hd : 2*d < s.card
      · have hb : (ballots (X : ℤ[X]) true s).coeff d = 0 := by
          apply zero_enum
          intro l hl hh; have := ballot_bound hs hl hh; simp; omega
        have hp : (oddPerms (X : ℤ[X]) true s).coeff d = 0 := by
          rw [oddPerms_val]; apply zero_enum
          intro f hf hh; have := perm_bound hs hf hh; simp [weightDegree]; omega
        simpa only [coeff_add,hb,hp,zero_add] using congrArg (fun p : ℤ[X] => p.coeff d) he
      · trans 0
        · apply zero_enum; intro l hl hh; have := ballot_bound hs hl hh; simp; omega
        · symm; rw [oddPerms_val]; apply zero_enum
          intro f hf hh; have := perm_bound hs hf hh; simp [weightDegree]; omega
    exact ⟨add_right_cancel (hl ▸ he),hl⟩

open OMA.S_arxiv_1810_00993

def letters {n : ℕ} (f : Perm (Fin n)) := List.ofFn fun i => f i

lemma letters_mem {n : ℕ} [NeZero n] (f : Perm (Fin n)) : letters f ∈ words univ := by
  rw [mem_words]
  exact ⟨List.nodup_ofFn.mpr f.injective, Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (List.mem_ofFn.mpr (f.surjective x))⟩

lemma letters_onto {n : ℕ} [NeZero n] {l : List (Fin n)} (hl : l ∈ words univ) :
    ∃ f : Perm (Fin n), letters f = l := by
  have hlen : l.length = n := by simpa using length_word hl
  let f (i : Fin n) := l[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j h; exact Fin.ext ((mem_words.mp hl).1.getElem_inj_iff.mp h)
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  refine ⟨p,List.ext_getElem (by simp [letters,hlen]) ?_⟩
  intro i h₁ h₂
  simp only [letters,List.getElem_ofFn]; rfl

lemma count_letters {n : ℕ} [NeZero n] (f : Perm (Fin n)) {k : ℕ} (hk : k < n) :
    count (letters f) k = descCount f k := by
  unfold count descCount
  rw [card_filter]
  apply sum_congr rfl; intro j hj
  have h₁ : j+1<n := by have := mem_range.mp hj; omega
  have h₀ : j<n := by omega
  have h₁' : j+1 < (letters f).length := by simpa [letters]
  have h₀' : j < (letters f).length := by simpa [letters]
  unfold step
  rw [get_at (letters f) h₁', get_at (letters f) h₀']
  simp only [letters,List.getElem_ofFn, word,
    dif_pos h₁, dif_pos h₀, Fin.lt_def]

lemma asc_desc_count {n : ℕ} (f : Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ascCount f k + descCount f k = k := by
  unfold ascCount descCount
  have h := card_filter_add_card_filter_not (s:=range k) (fun i => word f i < word f (i+1))
  apply Eq.trans _ (h.trans (card_range k))
  congr 2
  apply filter_congr; intro i hi
  have h₁ : i+1<n := by have := mem_range.mp hi; omega
  have h₀ : i<n := by omega
  have hne : word f (i+1) ≠ word f i := by
    simp only [word,dif_pos h₁,dif_pos h₀]
    intro eq
    have e := f.injective (Fin.ext eq)
    have e' := congrArg Fin.val e
    dsimp only at e'
    omega
  exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne⟩

lemma ballot_letters {n : ℕ} [NeZero n] (f : Perm (Fin n)) :
    ballot (letters f) ↔ IsBallot f := by
  simp only [ballot,letters,List.length_ofFn,IsBallot]
  constructor
  · intro h k hk
    have hh : 0 ≤ height (letters f) k := h k (by omega)
    have ha := asc_desc_count f (k:=k) (by omega)
    rw [height,count_letters _ (by omega)] at hh
    omega
  · intro h k hk
    change 0 ≤ height (letters f) k
    rw [height,count_letters _ hk]
    have ha := asc_desc_count f hk
    have hh := h k (by omega)
    omega

lemma desc_letters {n : ℕ} [NeZero n] (f : Perm (Fin n)) : desc (letters f) = des f := by
  have len : (letters f).length = n := List.length_ofFn
  rw [desc,len,des,count_letters]
  have := NeZero.pos n; omega

lemma word_card {n : ℕ} [NeZero n] (d : ℕ) :
    Set.ncard {π : Perm (Fin n) | IsBallot π ∧ des π = d} =
    ((words (univ : Finset (Fin n))).filter fun l => ballot l ∧ desc l=d).card := by
  classical
  let s := univ.filter fun π : Perm (Fin n) => IsBallot π ∧ des π = d
  have heq : {π : Perm (Fin n) | IsBallot π ∧ des π=d} = (s : Set _) := by ext; simp [s]
  rw [heq,Set.ncard_coe_finset]
  apply card_bij (fun f _ => letters f)
  · intro f hf; simpa [s,letters_mem,ballot_letters,desc_letters] using hf
  · intro f hf g hg e; exact Equiv.ext (congrFun (List.ofFn_injective e))
  · intro l hl
    obtain ⟨f,rfl⟩ := letters_onto (mem_filter.mp hl).1
    refine ⟨f,?_,rfl⟩
    simpa [s,letters_mem,ballot_letters,desc_letters] using hl

lemma main_positive {n : ℕ} [NeZero n] (d : ℕ) :
    Set.ncard {π : Perm (Fin n) | IsBallot π ∧ des π = d} =
    Set.ncard {π : Perm (Fin n) | Odd (orderOf π) ∧ M π = d} := by
  classical
  let s : Finset (Fin n) := univ
  have eq := congrArg (fun p : ℤ[X] => p.coeff d) (weights_eq s).2
  rw [oddPerms_val] at eq
  change (∑ l ∈ words s, if ballot l then (X : ℤ[X])^desc l else 0).coeff d =
    (∑ f ∈ perms s, if Odd (orderOf f) then (X : ℤ[X])^mass f else 0).coeff d at eq
  rw [enumer_coeff,enumer_coeff] at eq
  have he : {π : Perm (Fin n) | Odd (orderOf π) ∧ M π = d} =
      (↑((perms s).filter fun f => Odd (orderOf f) ∧ mass f=d) : Set _) := by
    ext x
    change Odd (orderOf x) ∧ mass x = d ↔ x ∈ (perms s).filter _
    exact ⟨fun h => mem_filter.mpr ⟨mem_perms.mpr (subset_univ _),h⟩,fun h => (mem_filter.mp h).2⟩
  rw [word_card,he,Set.ncard_coe_finset]
  exact_mod_cast eq

end OMA.S_arxiv_1810_00993.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00993.main := by
  intro n d
  cases n with
  | zero =>
    congr 1; ext f
    obtain rfl : f = 1 := Subsingleton.elim ..
    simp [OMA.S_arxiv_1810_00993.IsBallot,OMA.S_arxiv_1810_00993.des,
      OMA.S_arxiv_1810_00993.descCount,OMA.S_arxiv_1810_00993.M]
  | succ n => exact OMA.S_arxiv_1810_00993.Proof.main_positive d
