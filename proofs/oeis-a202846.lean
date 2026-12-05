import OMAStatements.S_oeis_a202846
import Mathlib

namespace Proof_S_oeis_a202846

open Finset
open OMA.S_oeis_a202846

/-!
The first-vertex decomposition gives three formal power series identities.
A polynomial calculation with the Euler derivative then gives the claimed
coefficient recurrence. All coefficients and identities are over the integers.
-/

abbrev Edge := ℕ × ℕ
abbrev Struct := Finset Edge

/-- A matching lies in an interval of length n when all its right endpoints lie there. -/
def good (n : ℕ) (s : Struct) : Prop :=
  valid s ∧ ∀ e ∈ s, e.2 < n

noncomputable def family (n : ℕ) : Finset Struct := by
  classical
  exact ((range n).product (range n)).powerset.filter valid

@[simp] lemma mem_family {n : ℕ} {s : Struct} : s ∈ family n ↔ good n s := by
  simp only [family, mem_filter, mem_powerset, good]
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨hv, fun e he => mem_range.mp (mem_product.mp (hs he)).2⟩
  · rintro ⟨hv, hs⟩
    exact ⟨fun e he => mem_product.mpr ⟨mem_range.mpr (by have := hv.1 e he; have := hs e he; omega),
      mem_range.mpr (hs e he)⟩, hv⟩

def push (d : ℕ) (e : Edge) : Edge := (e.1+d,e.2+d)

def pull (d : ℕ) (e : Edge) : Edge := (e.1-d,e.2-d)

def shift (d : ℕ) (s : Struct) : Struct := s.image (push d)

@[simp] lemma push_inj {d : ℕ} {e f : Edge} : push d e = push d f ↔ e = f := by
  simp [push, Prod.ext_iff]

@[simp] lemma mem_shift {d : ℕ} {s : Struct} {e : Edge} :
    e ∈ shift d s ↔ d ≤ e.1 ∧ d ≤ e.2 ∧ pull d e ∈ s := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨by simp [push], by simp [push], by simpa [push,pull] using hf⟩
  · rintro ⟨h1,h2,h⟩
    exact ⟨pull d e,h,by simp [push,pull,Nat.sub_add_cancel,h1,h2]⟩

@[simp] lemma push_mem_shift {d : ℕ} {s : Struct} {e : Edge} :
    push d e ∈ shift d s ↔ e ∈ s := by
  simp [shift]

/-- Join a matching inside the first arc to a matching following that arc. -/
def pair (i : ℕ) (s t : Struct) : Struct :=
  insert (0,i+1) (shift 1 s ∪ shift (i+2) t)

lemma mem_pair {i : ℕ} {s t : Struct} {e : Edge} :
    e ∈ pair i s t ↔
      e = (0,i+1) ∨ (∃ f ∈ s, e = push 1 f) ∨ ∃ f ∈ t, e = push (i+2) f := by
  simp only [pair, shift, mem_insert, mem_union, mem_image]
  aesop

lemma push_valid {d : ℕ} {s : Struct} (hs : valid s) : valid (shift d s) := by
  simp only [valid, shift, mem_image, forall_exists_index, and_imp]
  constructor
  · rintro _ e he rfl
    have := hs.1 e he
    simp only [push]
    omega
  · rintro _ e he rfl _ f hf rfl hn
    rw [ne_eq, push_inj] at hn
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs.2 e he f hf hn
    simp only [push]
    omega

lemma shift_spec {d n : ℕ} {s : Struct} (hs : good n s) : good (n+d) (shift d s) := by
  refine ⟨push_valid hs.1, ?_⟩
  simp only [shift, mem_image, forall_exists_index, and_imp]
  rintro _ e he rfl
  have := hs.2 e he
  simp [push, this]

lemma pair_spec {i j : ℕ} {s t : Struct} (hi : 0 < i)
    (hs : good i s) (ht : good j t) : good (i+j+2) (pair i s t) := by
  have hs' := push_valid (d := 1) hs.1
  have ht' := push_valid (d := i+2) ht.1
  have bounds : ∀ e ∈ pair i s t, e.1 + 1 < e.2 ∧ e.2 < i+j+2 := by
    intro e he
    rcases mem_pair.mp he with (rfl | ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩)
    · simp
      omega
    · have := hs.1.1 f hf
      have := hs.2 f hf
      simp only [push]
      omega
    · have := ht.1.1 f hf
      have := ht.2 f hf
      simp only [push]
      omega
  refine ⟨⟨fun e he => (bounds e he).1, ?_⟩, fun e he => (bounds e he).2⟩
  intro e he f hf hn
  rcases mem_pair.mp he with (rfl | ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) <;>
    rcases mem_pair.mp hf with (hh | ⟨b,hb,hh⟩ | ⟨b,hb,hh⟩) <;> subst f
  · exact (hn rfl).elim
  · have := hs.1.1 b hb
    have := hs.2 b hb
    simp only [push]
    omega
  · have := ht.1.1 b hb
    simp only [push]
    omega
  · have := hs.1.1 a ha
    have := hs.2 a ha
    simp only [push]
    omega
  · exact hs'.2 _ (push_mem_shift.mpr ha) _ (push_mem_shift.mpr hb) hn
  · have := hs.1.1 a ha
    have := hs.2 a ha
    have := ht.1.1 b hb
    simp only [push]
    omega
  · have := ht.1.1 a ha
    simp only [push]
    omega
  · have := ht.1.1 a ha
    have := hs.1.1 b hb
    have := hs.2 b hb
    simp only [push]
    omega
  · exact ht'.2 _ (push_mem_shift.mpr ha) _ (push_mem_shift.mpr hb) hn

def block (lo hi : ℕ) (s : Struct) : Struct :=
  (s.filter fun e => lo ≤ e.1 ∧ e.2 < lo+hi).image (pull lo)

lemma block_mem {lo hi : ℕ} {s : Struct} (hs : valid s) {e : Edge} :
    e ∈ block lo hi s ↔ push lo e ∈ s ∧ e.2 < hi := by
  simp only [block, mem_image, mem_filter]
  constructor
  · rintro ⟨f,⟨hf,h1,h2⟩,rfl⟩
    have hv := hs.1 f hf
    have he : push lo (pull lo f) = f := by
      apply Prod.ext <;> simp only [push,pull] <;> omega
    rw [he]
    exact ⟨hf, by simp only [pull]; omega⟩
  · rintro ⟨he,h2⟩
    exact ⟨push lo e, ⟨he, by simp [push], by simp [push]; omega⟩,
      by simp [pull,push]⟩

lemma block_good {lo hi : ℕ} {s : Struct} (hs : valid s) :
    good hi (block lo hi s) := by
  refine ⟨⟨?_,?_⟩, fun e he => ((block_mem hs).mp he).2⟩
  · intro e he
    have := hs.1 _ ((block_mem hs).mp he).1
    simp only [push] at this
    omega
  · intro e he f hf hn
    have := hs.2 _ ((block_mem hs).mp he).1 _ ((block_mem hs).mp hf).1
      (fun h => hn (push_inj.mp h))
    simp only [push] at this
    omega

lemma shift_block_mem {lo hi : ℕ} {s : Struct} (hs : valid s) {e : Edge} :
    e ∈ shift lo (block lo hi s) ↔ e ∈ s ∧ lo ≤ e.1 ∧ e.2 < lo+hi := by
  rw [mem_shift, block_mem hs]
  constructor
  · rintro ⟨h1,h2,h,h3⟩
    have he : push lo (pull lo e) = e := by
      apply Prod.ext <;> simp only [push,pull] <;> omega
    exact ⟨he ▸ h, h1, by simp only [pull] at h3; omega⟩
  · rintro ⟨h,h1,h3⟩
    have := hs.1 e h
    have h2 : lo ≤ e.2 := by omega
    have he : push lo (pull lo e) = e := by
      apply Prod.ext <;> simp only [push,pull] <;> omega
    exact ⟨h1,h2,he.symm ▸ h,by simp only [pull]; omega⟩

lemma free_split {n : ℕ} {s : Struct} (hs : good (n+1) s)
    (h0 : ∀ e ∈ s, 0 < e.1) :
    shift 1 (block 1 n s) = s := by
  ext e
  rw [shift_block_mem hs.1]
  exact ⟨And.left, fun he => ⟨he,h0 e he,by have := hs.2 e he; omega⟩⟩

lemma pair_split {i j : ℕ} {u : Struct} (hu : good (i+j+2) u)
    (hr : (0,i+1) ∈ u) :
    pair i (block 1 i u) (block (i+2) j u) = u := by
  ext e
  simp only [pair, mem_insert, mem_union, shift_block_mem hu.1]
  constructor
  · rintro (rfl | h | h)
    · exact hr
    · exact h.1
    · exact h.1
  · intro he
    by_cases hn : e = (0,i+1)
    · exact Or.inl hn
    have h := hu.1.2 _ hr e he (Ne.symm hn)
    have h' := hu.1.1 e he
    have h'' := hu.2 e he
    simp only at h
    exact Or.inr (by
      by_cases hle : e.1 < i+1
      · exact Or.inl ⟨he,by omega,by omega⟩
      · exact Or.inr ⟨he,by omega,by omega⟩)

lemma inside_mem {i : ℕ} {s t : Struct} {e : Edge} (he : e.2 < i) :
    push 1 e ∈ pair i s t ↔ e ∈ s := by
  simp only [pair, mem_insert, mem_union, push_mem_shift, mem_shift (d := i+2)]
  simp [push, Prod.ext_iff, show ¬ i+2 ≤ e.2+1 by omega]

lemma outside_mem {i : ℕ} {s t : Struct} {e : Edge}
    (hs : good i s) : push (i+2) e ∈ pair i s t ↔ e ∈ t := by
  have hno : pull 1 (push (i+2) e) ∉ s := by
    intro hm
    have := hs.2 _ hm
    simp [pull,push] at this
    omega
  simp only [pair, mem_insert, mem_union, push_mem_shift, mem_shift (d := 1),
    hno, and_false, false_or]
  have hn : push (i+2) e ≠ (0,i+1) := by
    intro h
    have := congrArg Prod.fst h
    simp [push] at this
  simp [hn]

lemma pair_inj {i k : ℕ} {s t u v : Struct}
    (hs : good i s) (hu : good k u)
    (h : pair i s t = pair k u v) : i = k ∧ s = u ∧ t = v := by
  have hr : (0,i+1) ∈ pair k u v := h ▸ mem_insert_self _ _
  have hik : i = k := by
    rcases mem_pair.mp hr with (hr | ⟨e,he,hr⟩ | ⟨e,he,hr⟩)
    · simpa using congrArg Prod.snd hr
    · have := congrArg Prod.fst hr
      simp [push] at this
    · have := congrArg Prod.fst hr
      simp [push] at this
  subst k
  refine ⟨rfl, Finset.ext fun e => ?_, Finset.ext fun e => ?_⟩
  · by_cases he : e.2 < i
    · rw [← inside_mem (t := t) he, ← inside_mem (t := v) he, h]
    · exact ⟨fun hm => (he (hs.2 _ hm)).elim,fun hm => (he (hu.2 _ hm)).elim⟩
  · calc
      e ∈ t ↔ push (i+2) e ∈ pair i s t := (outside_mem hs).symm
      _ ↔ push (i+2) e ∈ pair i u v := by rw [h]
      _ ↔ e ∈ v := outside_mem hu

def child (e : Edge) : Edge := (e.1+1, e.2-1)

def step (e : Edge) (t : ℕ) : Edge := (e.1+t,e.2-t)

def chain (s : Struct) (e : Edge) (k : ℕ) : Prop :=
  ∀ t ≤ k, step e t ∈ s

noncomputable def len (n : ℕ) (s : Struct) (e : Edge) : ℕ := by
  classical
  exact ((range n).filter (chain s e)).card

noncomputable def par (s : Struct) (e : Edge) : ℤ :=
  (len (e.2+1) s e % 2 : ℕ)

def top (s : Struct) (e : Edge) : Prop :=
  ¬ ∃ f ∈ s, f.1+1 = e.1 ∧ e.2+1 = f.2

lemma chain_first {s : Struct} {e : Edge} {k : ℕ} (h : chain s e k) : e ∈ s := by
  simpa [step] using h 0 (Nat.zero_le k)

lemma len_eq {n m : ℕ} {s u : Struct} {e f : Edge}
    (h : ∀ k, chain s e k ↔ chain u f k)
    (hn : ∀ k, chain s e k → k < n) (hm : ∀ k, chain u f k → k < m) :
    len n s e = len m u f := by
  classical
  unfold len
  congr 1
  ext k
  simp only [mem_filter,mem_range]
  exact ⟨fun hk => ⟨hm _ ((h _).mp hk.2), (h _).mp hk.2⟩,
    fun hk => ⟨hn _ ((h _).mpr hk.2), (h _).mpr hk.2⟩⟩

lemma bound_chain {s : Struct} (hv : valid s) {e : Edge} {k : ℕ}
    (hk : chain s e k) : k < e.2+1 := by
  have := hv.1 _ (hk k le_rfl)
  simp only [step] at this
  omega

lemma len_bound {s : Struct} {e : Edge} {n : ℕ}
    (hv : valid s) (he : e.2 < n) : len n s e = len (e.2+1) s e :=
  len_eq (fun _ => Iff.rfl) (fun _ hk => Nat.lt_of_lt_of_le (bound_chain hv hk) he)
    (fun _ => bound_chain hv)

@[simp] lemma step_zero (e : Edge) : step e 0 = e := by
  simp [step]

lemma step_succ (e : Edge) (k : ℕ) : step e (k+1) = step (child e) k := by
  apply Prod.ext <;> simp only [step,child,Nat.sub_sub] <;> omega

lemma chain_succ {s : Struct} {e : Edge} {k : ℕ} :
    chain s e (k+1) ↔ e ∈ s ∧ chain s (child e) k := by
  constructor
  · intro h
    exact ⟨chain_first h,fun t ht => step_succ e t ▸ h (t+1) (by omega)⟩
  · rintro ⟨he,h⟩ (t|t) ht
    · simpa using he
    · rw [step_succ]
      exact h t (by omega)

lemma len_succ {n : ℕ} {s : Struct} {e : Edge} :
    len (n+1) s e = if e ∈ s then 1 + len n s (child e) else 0 := by
  classical
  have expand (m : ℕ) (f : Edge) :
      len m s f = ∑ k ∈ range m, if chain s f k then 1 else 0 := by
    simp [len]
  by_cases he : e ∈ s
  · have hc : chain s e 0 := by
      intro t ht
      obtain rfl : t = 0 := by omega
      simpa using he
    rw [if_pos he, expand, expand, sum_range_succ']
    simp only [chain_succ, he, true_and, hc, if_true, Nat.add_comm]
  · rw [if_neg he, expand]
    exact sum_eq_zero fun k hk => if_neg (fun h => he (chain_first h))

lemma par_absent {s : Struct} {e : Edge} (h : e ∉ s) : par s e = 0 := by
  simp [par,len_succ,h]

lemma par_child {s : Struct} (hv : valid s) {e : Edge} (he : e ∈ s) :
    par s e + par s (child e) = 1 := by
  have hpos := hv.1 e he
  have h : (child e).2+1 = e.2 := by simp only [child]; omega
  simp only [par, len_succ, he, if_true, h, Int.natCast_emod, Int.natCast_add,
    Int.natCast_one]
  omega

lemma par_push {d : ℕ} {s u : Struct} {e : Edge} (hs : valid s) (hu : valid u)
    (h : ∀ f : Edge, e.1 ≤ f.1 → f.2 ≤ e.2 → (push d f ∈ u ↔ f ∈ s)) :
    par u (push d e) = par s e := by
  have hstep (t : ℕ) : step (push d e) t ∈ u ↔ step e t ∈ s := by
    by_cases ht : t ≤ e.2
    · have heq : step (push d e) t = push d (step e t) := by
        apply Prod.ext <;> simp only [step,push] <;> omega
      rw [heq,h] <;> simp [step]
    · have hn1 : step (push d e) t ∉ u := by
        intro hm
        have := hu.1 _ hm
        simp only [push,step] at this
        omega
      have hn2 : step e t ∉ s := by
        intro hm
        have := hs.1 _ hm
        simp only [step] at this
        omega
      simp [hn1,hn2]
  have hchain (k : ℕ) : chain u (push d e) k ↔ chain s e k := by
    simp only [chain,hstep]
  unfold par
  rw [len_eq hchain (fun _ => bound_chain hu) (fun _ => bound_chain hs)]

/-- On each stack, the signs assigned from its innermost arc outward are
alternately +1 and -1. Their sum is one precisely when the stack length is odd. -/
noncomputable def weight (s : Struct) : ℤ :=
  ∑ e ∈ s, (2 * par s e - 1)

lemma odd_eq_weight {n : ℕ} {s : Struct} (hs : good n s) :
    (oddStacks n s : ℤ) = weight s := by
  classical
  have hc : (∑ e ∈ s, par s (child e)) = ∑ e ∈ s.filter (fun e => ¬ top s e), par s e := by
    rw [← sum_subset (filter_subset (fun e => child e ∈ s) s)
      (fun e he hf => par_absent (by simpa [he] using hf))]
    refine sum_bij (fun e _ => child e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      obtain ⟨he,hm⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hm, fun ht => ht ⟨e,he,rfl,by
        have := hs.1.1 e he
        simp only [child]
        omega⟩⟩
    · intro e he f hf hef
      have he' := hs.1.1 e (mem_filter.mp he).1
      have hf' := hs.1.1 f (mem_filter.mp hf).1
      simp only [child,Prod.ext_iff] at hef
      exact Prod.ext (by omega) (by omega)
    · intro e he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      obtain ⟨f,hf,h1,h2⟩ := not_not.mp ht
      have h : child f = e := Prod.ext h1 (by simp only [child]; omega)
      exact ⟨f,mem_filter.mpr ⟨hf,h.symm ▸ he⟩,h⟩
  have ht : (oddStacks n s : ℤ) = ∑ e ∈ s.filter (top s), par s e := by
    unfold oddStacks
    simp only [par,top]
    rw [sum_filter]
    push_cast
    have hf (e : Edge) :
        (∀ k, (∀ t ∈ range (k+1), (e.1+t,e.2-t) ∈ s) ↔ chain s e k) := by
      simp only [chain, step, mem_range, Nat.lt_succ_iff, implies_true]
    simp only [hf]
    rw [← sum_boole]
    apply sum_congr rfl
    intro e he
    rw [if_congr (and_congr Iff.rfl (by
      change len n s e % 2 = 1 ↔ _
      rw [len_bound hs.1 (hs.2 e he)])) rfl rfl]
    by_cases hp : top s e
    · have hp' : ¬∃ f ∈ s, f.1+1 = e.1 ∧ e.2+1 = f.2 := hp
      by_cases hq : len (e.2+1) s e % 2 = 1
      · rw [if_pos ⟨hp',hq⟩,if_pos hp]
        omega
      · have hzero : len (e.2+1) s e % 2 = 0 := by omega
        rw [if_neg (fun h => hq h.2),if_pos hp]
        omega
    · rw [if_neg (fun h => hp h.1),if_neg hp]
  have hw : weight s = ∑ e ∈ s, (par s e - par s (child e)) := by
    apply sum_congr rfl
    intro e he
    have := par_child hs.1 he
    omega
  rw [hw, sum_sub_distrib, hc, ht]
  have he := sum_filter_add_sum_filter_not s (top s) (par s)
  exact eq_sub_of_add_eq he

lemma weight_shift {d : ℕ} {s : Struct} (hs : valid s) : weight (shift d s) = weight s := by
  unfold weight shift
  rw [sum_image (fun x _ y _ h => push_inj.mp h)]
  apply sum_congr rfl
  intro e he
  change 2 * par (shift d s) (push d e) - 1 = _
  rw [par_push hs (push_valid hs) (fun _ _ _ => push_mem_shift)]

noncomputable def root (n : ℕ) (s : Struct) : ℤ := par s (0,n-1)

lemma par_pair {i j : ℕ} {s t : Struct} (hi : 0 < i)
    (hs : good i s) (ht : good j t) :
    par (pair i s t) (0,i+1) = 1 - root i s := by
  have hv := (pair_spec hi hs ht).1
  have hp := par_child hv (show (0,i+1) ∈ pair i s t from mem_insert_self _ _)
  have he : child (0,i+1) = push 1 (0,i-1) := by
    apply Prod.ext <;> simp only [child,push]
    all_goals omega
  rw [he, par_push hs.1 hv (fun f _ hf => inside_mem (t := t) (by simp only at hf; omega))] at hp
  unfold root
  omega

lemma weight_pair {i j : ℕ} {s t : Struct} (hi : 0 < i)
    (hs : good i s) (ht : good j t) :
    weight (pair i s t) = weight s + weight t + (1 - 2 * root i s) := by
  have hn : (0,i+1) ∉ shift 1 s ∪ shift (i+2) t := by
    simp [mem_shift]
  have hd : Disjoint (shift 1 s) (shift (i+2) t) := by
    apply disjoint_left.mpr
    intro e he hf
    have h1 := (shift_spec (d := 1) hs).2 e he
    have h2 := (mem_shift.mp hf).2.1
    omega
  have hv := (pair_spec hi hs ht).1
  have he (e : Edge) (h : e ∈ s) : par (pair i s t) (push 1 e) = par s e :=
    par_push hs.1 hv (fun f _ hf => inside_mem (by have := hs.2 e h; omega))
  have hf (f : Edge) : par (pair i s t) (push (i+2) f) = par t f :=
    par_push ht.1 hv (fun _ _ _ => outside_mem hs)
  unfold weight
  rw [pair, sum_insert hn, sum_union hd]
  change (2 * par (pair i s t) (0,i+1) - 1) + _ = _
  rw [par_pair hi hs ht]
  unfold shift
  rw [sum_image (fun x _ y _ h => push_inj.mp h),sum_image (fun x _ y _ h => push_inj.mp h)]
  have eq1 : ∑ e ∈ s, (2 * par (pair i s t) (push 1 e) - 1) =
      ∑ e ∈ s, (2 * par s e - 1) := sum_congr rfl (fun e h => by rw [he e h])
  have eq2 : ∑ e ∈ t, (2 * par (pair i s t) (push (i+2) e) - 1) =
      ∑ e ∈ t, (2 * par t e - 1) := sum_congr rfl (fun e _ => by rw [hf e])
  change (2 * (1-root i s) - 1) +
    ((∑ e ∈ s, (2 * par (pair i s t) (push 1 e) - 1)) +
      ∑ e ∈ t, (2 * par (pair i s t) (push (i+2) e) - 1)) = _
  rw [eq1,eq2]
  ring

lemma root_shift (n : ℕ) (s : Struct) : root n (shift 1 s) = 0 := by
  apply par_absent
  simp [mem_shift]

lemma root_pair {i j : ℕ} {s t : Struct} (hi : 0 < i)
    (hs : good i s) (ht : good j t) :
    root (i+j+2) (pair i s t) = if j = 0 then 1-root i s else 0 := by
  by_cases hj : j = 0
  · subst j
    simp only [if_true,root]
    change par (pair i s t) (0,i+1) = _
    exact par_pair hi hs ht
  · rw [if_neg hj]
    apply par_absent
    simp only [mem_pair, Prod.ext_iff, push, true_and]
    omega

lemma a_eq_weight (n : ℕ) : a n = ∑ s ∈ family n, weight s := by
  unfold a
  change ∑ s ∈ family n, (oddStacks n s : ℤ) = _
  exact sum_congr rfl (fun s hs => odd_eq_weight (mem_family.mp hs))

lemma family_small {n : ℕ} (hn : n ≤ 2) : family n = {∅} := by
  ext s
  rw [mem_family,mem_singleton]
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have := hs.1.1 e he
    have := hs.2 e he
    omega
  · rintro rfl
    simp [good,valid]

def hasZero (s : Struct) : Prop := ∃ e ∈ s, e.1 = 0

lemma notHasZero_shift (s : Struct) : ¬ hasZero (shift 1 s) := by
  rintro ⟨e,he,he'⟩
  have := (mem_shift.mp he).1
  omega

lemma hasZero_pair (i : ℕ) (s t : Struct) : hasZero (pair i s t) :=
  ⟨(0,i+1),mem_insert_self _ _,rfl⟩

/-- The first vertex is either free or paired. In the second case the arc
separates a nonempty interior from the suffix. -/
lemma sum_decompose (n : ℕ) (f : Struct → ℤ) :
    ∑ s ∈ family (n+2), f s =
      (∑ s ∈ family (n+1), f (shift 1 s)) +
      ∑ ij ∈ (antidiagonal n).filter (fun ij : ℕ × ℕ => 0 < ij.1),
        ∑ s ∈ family ij.1, ∑ t ∈ family ij.2, f (pair ij.1 s t) := by
  classical
  have h0 : ∑ s ∈ family (n+1), f (shift 1 s) =
      ∑ s ∈ (family (n+2)).filter (fun s => ¬ hasZero s), f s := by
    refine sum_bij (fun s _ => shift 1 s) ?_ ?_ ?_ (fun s hs => rfl)
    · intro s hs
      exact mem_filter.mpr ⟨mem_family.mpr (shift_spec (mem_family.mp hs)), notHasZero_shift _⟩
    · intro s hs t ht h
      ext e
      calc
        e ∈ s ↔ push 1 e ∈ shift 1 s := push_mem_shift.symm
        _ ↔ push 1 e ∈ shift 1 t := by rw [h]
        _ ↔ e ∈ t := push_mem_shift
    · intro s hs
      obtain ⟨hs,hz⟩ := mem_filter.mp hs
      have hv := mem_family.mp hs
      exact ⟨block 1 (n+1) s, mem_family.mpr (block_good hv.1),
        free_split hv (fun e he => Nat.pos_of_ne_zero (fun h => hz ⟨e,he,h⟩))⟩
  let inds : Finset (ℕ × ℕ) := (antidiagonal n).filter (fun ij : ℕ × ℕ => 0 < ij.1)
  have mem_inds (i j : ℕ) (s t : Struct) :
      (⟨(i,j),(s,t)⟩ : Σ _ : ℕ × ℕ, Struct × Struct) ∈
        inds.sigma (fun ij => (family ij.1).product (family ij.2)) ↔
        (i+j = n ∧ 0 < i) ∧ good i s ∧ good j t := by
    rw [mem_sigma]
    change ((i,j) ∈ inds ∧ (s,t) ∈ (family i).product (family j)) ↔ _
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨ha,hi⟩ := mem_filter.mp ha
      obtain ⟨hs,ht⟩ := mem_product.mp hb
      exact ⟨⟨Finset.HasAntidiagonal.mem_antidiagonal.mp ha,hi⟩,mem_family.mp hs,mem_family.mp ht⟩
    · rintro ⟨⟨ha,hi⟩,hs,ht⟩
      exact ⟨mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ha,hi⟩,
        mem_product.mpr ⟨mem_family.mpr hs,mem_family.mpr ht⟩⟩
  have h1 :
      ∑ q ∈ inds.sigma (fun ij => (family ij.1).product (family ij.2)),
        f (pair q.1.1 q.2.1 q.2.2) =
      ∑ s ∈ (family (n+2)).filter hasZero, f s := by
    refine sum_bij (fun q _ => pair q.1.1 q.2.1 q.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨i,j⟩,s,t⟩ h
      rw [mem_inds] at h
      obtain ⟨⟨rfl,hi⟩,hs,ht⟩ := h
      exact mem_filter.mpr ⟨mem_family.mpr (pair_spec hi hs ht),hasZero_pair i s t⟩
    · rintro ⟨⟨i,j⟩,s,t⟩ h ⟨⟨k,l⟩,u,v⟩ h' eq
      rw [mem_inds] at h h'
      obtain ⟨rfl,rfl,rfl⟩ := pair_inj h.2.1 h'.2.1 eq
      obtain rfl : j = l := by omega
      rfl
    · intro s hs
      obtain ⟨hs,⟨e,he,hz⟩⟩ := mem_filter.mp hs
      have hv := mem_family.mp hs
      let i := e.2-1
      let j := n-i
      have ha := hv.1.1 e he
      have hb := hv.2 e he
      have hij : i+j = n := by dsimp [i,j]; omega
      have hi : 0 < i := by dsimp [i]; omega
      have hr : (0,i+1) ∈ s := by
        convert he using 1
        apply Prod.ext <;> dsimp [i] <;> omega
      have hspec : good (i+j+2) s := by rwa [hij]
      refine ⟨⟨(i,j), block 1 i s, block (i+2) j s⟩, ?_, pair_split hspec hr⟩
      rw [mem_inds]
      exact ⟨⟨hij,hi⟩,block_good hv.1,block_good hv.1⟩
  rw [sum_sigma] at h1
  have hprod (ij : ℕ × ℕ) :
      ∑ q ∈ (family ij.1).product (family ij.2), f (pair ij.1 q.1 q.2) =
      ∑ s ∈ family ij.1, ∑ t ∈ family ij.2, f (pair ij.1 s t) :=
    sum_product _ _ _
  change (∑ ij ∈ inds, ∑ q ∈ (family ij.1).product (family ij.2),
    f (pair ij.1 q.1 q.2)) = _ at h1
  simp only [hprod] at h1
  rw [← sum_filter_add_sum_filter_not (family (n+2)) hasZero f, ← h0, ← h1]
  exact add_comm _ _

section Series

open PowerSeries

abbrev Series := PowerSeries ℤ

noncomputable def sc (n : ℕ) : ℤ := ∑ _s ∈ family n, 1
noncomputable def ac (n : ℕ) : ℤ := ∑ s ∈ family n, weight s
noncomputable def rc (n : ℕ) : ℤ := ∑ s ∈ family n, root n s

-- S counts structures, A counts odd stacks, and R counts odd stacks whose
-- outermost arc spans the whole structure.
noncomputable def S : Series := PowerSeries.mk sc
noncomputable def A : Series := PowerSeries.mk ac
noncomputable def R : Series := PowerSeries.mk rc

@[simp] lemma coeff_S (n : ℕ) : coeff n S = sc n := coeff_mk ..
@[simp] lemma coeff_A (n : ℕ) : coeff n A = ac n := coeff_mk ..
@[simp] lemma coeff_R (n : ℕ) : coeff n R = rc n := coeff_mk ..

@[simp] lemma small_sc {n : ℕ} (hn : n ≤ 2) : sc n = 1 := by
  simp [sc,family_small hn]
@[simp] lemma small_ac {n : ℕ} (hn : n ≤ 2) : ac n = 0 := by
  simp [ac,family_small hn,weight]
@[simp] lemma small_rc {n : ℕ} (hn : n ≤ 2) : rc n = 0 := by
  simp [rc,family_small hn,root,par_absent]

@[simp] lemma constant_S : constantCoeff S = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_S,small_sc (by decide : 0 ≤ 2)]

@[simp] lemma constant_R : constantCoeff R = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_R,small_rc (by decide : 0 ≤ 2)]

lemma sum_mul_pair (i j : ℕ) (f g : Struct → ℤ) :
    ∑ s ∈ family i, ∑ t ∈ family j, f s * g t =
      (∑ s ∈ family i, f s) * (∑ t ∈ family j, g t) := by
  rw [sum_mul]
  exact sum_congr rfl (fun s _ => (mul_sum ..).symm)

lemma pair_terms (i j : ℕ) (hi : 0 < i) :
    ∑ s ∈ family i, ∑ t ∈ family j, weight (pair i s t) =
      ac i * sc j + sc i * ac j + (sc i - 2 * rc i) * sc j := by
  have h : ∀ s ∈ family i, ∀ t ∈ family j,
      weight (pair i s t) = weight s * 1 + 1 * weight t + (1 - 2 * root i s) * 1 := by
    intro s hs t ht
    simpa using weight_pair hi (mem_family.mp hs) (mem_family.mp ht)
  simp only [ac,sc,rc]
  calc
    _ = ∑ s ∈ family i, ∑ t ∈ family j,
        (weight s * 1 + 1 * weight t + (1 - 2 * root i s) * 1) :=
      sum_congr rfl (fun s hs => sum_congr rfl (h s hs))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_mul_pair i j weight (fun _ => 1),
        sum_mul_pair i j (fun _ => 1) weight,
        sum_mul_pair i j (fun s => 1 - 2 * root i s) (fun _ => 1)]
      simp only [sum_sub_distrib,← mul_sum]

lemma root_terms (i j : ℕ) (hi : 0 < i) :
    ∑ s ∈ family i, ∑ t ∈ family j, root (i+j+2) (pair i s t) =
      (sc i - rc i) * (if j = 0 then 1 else 0) := by
  classical
  calc
    _ = ∑ s ∈ family i, ∑ t ∈ family j, (1 - root i s) * (if j = 0 then 1 else 0) := by
      refine sum_congr rfl (fun s hs => sum_congr rfl (fun t ht => ?_))
      rw [root_pair hi (mem_family.mp hs) (mem_family.mp ht)]
      split_ifs <;> simp
    _ = _ := by
      simp only [sum_mul_pair, sum_sub_distrib,sc,rc]
      split_ifs with h
      · subst j
        simp [family_small (n := 0) (by decide)]
      · simp

lemma full_sum (n : ℕ) (f g : ℕ × ℕ → ℤ)
    (h : ∀ ij ∈ antidiagonal n, 0 < ij.1 → f ij = g ij)
    (hz : ∀ ij, ij.1 = 0 → g ij = 0) :
    ∑ ij ∈ (antidiagonal n).filter (fun ij : ℕ × ℕ => 0 < ij.1), f ij =
      ∑ ij ∈ antidiagonal n, g ij := by
  trans ∑ ij ∈ (antidiagonal n).filter (fun ij : ℕ × ℕ => 0 < ij.1), g ij
  · exact sum_congr rfl (fun ij hij => h ij (mem_filter.mp hij).1 (mem_filter.mp hij).2)
  · exact sum_subset (filter_subset _ _) (fun ij hij hns =>
      hz ij (by by_contra hne; exact hns (mem_filter.mpr ⟨hij,Nat.pos_of_ne_zero hne⟩)))

lemma coeff_Xmul (f : Series) (n : ℕ) : coeff (n+1) (X*f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

@[simp] lemma coeff_Xmul_zero (f : Series) : coeff 0 (X*f) = 0 := by
  simpa only [pow_one,if_neg (by decide : ¬ 1 ≤ 0)] using coeff_X_pow_mul' f 1 0

lemma S_eq : S = 1 + X*S + X^2*((S-1)*S) := by
  ext n
  cases n with
  | zero => norm_num [coeff_X_pow_mul', coeff_Xmul, coeff_Xmul_zero, small_sc (by decide : 0 ≤ 2)]
  | succ n =>
    cases n with
    | zero => norm_num [coeff_X_pow_mul', coeff_Xmul, coeff_Xmul_zero, small_sc (by decide : 0 ≤ 2),
        small_sc (by decide : 1 ≤ 2)]
    | succ n =>
      change coeff (n+2) S = _
      simp only [map_add, coeff_one, coeff_S, if_neg (by omega : n+2 ≠ 0),zero_add]
      rw [coeff_Xmul]
      change _ = coeff (n+1) S + coeff (n+2) (X^2*((S-1)*S))
      rw [coeff_X_pow_mul,coeff_S,coeff_mul]
      change (∑ s ∈ family (n+2), (1 : ℤ)) = _
      rw [sum_decompose]
      apply congrArg (sc (n+1) + ·)
      apply full_sum
      · intro ij _ hi
        simp [sc,coeff_S,coeff_one,ne_of_gt hi]
      · intro ij hi
        simp [coeff_S,hi]

lemma A_eq : A = X*A + X^2*(A*S + (S-1)*A + ((S-1)-(R+R))*S) := by
  ext n
  cases n with
  | zero => norm_num [coeff_X_pow_mul', coeff_Xmul, coeff_Xmul_zero, small_ac (by decide : 0 ≤ 2)]
  | succ n =>
    cases n with
    | zero => norm_num [coeff_X_pow_mul', coeff_Xmul, coeff_Xmul_zero, small_ac (by decide : 0 ≤ 2),
        small_ac (by decide : 1 ≤ 2)]
    | succ n =>
      change coeff (n+2) A = _
      simp only [map_add, coeff_A]
      rw [coeff_Xmul]
      change _ = coeff (n+1) A + coeff (n+2) (X^2*(A*S + (S-1)*A + ((S-1)-(R+R))*S))
      rw [coeff_X_pow_mul,coeff_A]
      simp only [map_add,coeff_mul, ← sum_add_distrib]
      change (∑ s ∈ family (n+2), weight s) = _
      rw [sum_decompose]
      have hu : ∑ s ∈ family (n+1), weight (shift 1 s) = ac (n+1) :=
        sum_congr rfl (fun s hs => weight_shift (mem_family.mp hs).1)
      rw [hu]
      apply congrArg (ac (n+1) + ·)
      apply full_sum
      · intro ij _ hi
        rw [pair_terms _ _ hi]
        simp only [map_add,map_sub,coeff_S,coeff_R,coeff_A,coeff_one,if_neg (ne_of_gt hi),sub_zero]
        ring
      · intro ij hi
        simp [coeff_S,coeff_A,hi]

lemma R_eq : R = X^2*((S-1)-R) := by
  ext n
  cases n with
  | zero => simp [coeff_X_pow_mul']
  | succ n =>
    cases n with
    | zero => simp [coeff_X_pow_mul']
    | succ n =>
      change coeff (n+2) R = coeff (n+2) (X^2*((S-1)-R))
      rw [coeff_R, coeff_X_pow_mul]
      change (∑ s ∈ family (n+2), root (n+2) s) = _
      rw [sum_decompose]
      simp only [root_shift,sum_const_zero,zero_add]
      have hq : coeff n ((S-1)-R) = coeff n (((S-1)-R)*1) := by rw [mul_one]
      rw [hq,coeff_mul]
      apply full_sum
      · intro ij hij hi
        have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        simp only [map_sub]
        rw [show (∑ s ∈ family ij.1, ∑ t ∈ family ij.2, root (n+2) (pair ij.1 s t)) =
          (sc ij.1 - rc ij.1) * (if ij.2 = 0 then 1 else 0) by
            rw [← he]; exact root_terms _ _ hi]
        simp [coeff_S,coeff_R,coeff_one,ne_of_gt hi]
      · intro ij hi
        simp [coeff_one,hi]

end Series
section Differential

open PowerSeries

noncomputable def euler (f : Series) : Series := X * derivative ℤ f

@[simp] lemma euler_add (a b : Series) : euler (a+b) = euler a + euler b := by
  simp [euler,mul_add]

@[simp] lemma euler_sub (a b : Series) : euler (a-b) = euler a - euler b := by
  simp [euler,mul_sub]

@[simp] lemma euler_mul (a b : Series) : euler (a*b) = a*euler b + b*euler a := by
  simp [euler,Derivation.leibniz,smul_eq_mul]
  ring

@[simp] lemma euler_neg (a : Series) : euler (-a) = -euler a := by simp [euler]
@[simp] lemma euler_X : euler (X : Series) = X := by simp [euler]
@[simp] lemma euler_one : euler (1 : Series) = 0 := by simp [euler]
lemma euler_nat (n : ℕ) : euler (n : Series) = 0 := by simp [euler]
@[simp] lemma euler_pow (a : Series) (n : ℕ) :
    euler (a^n) = (n : Series) * a^(n-1) * euler a := by
  simp only [euler,derivative_pow]
  ring

-- After multiplying by the common denominator, one Euler derivative acts
-- on the two polynomial numerators by the product rule.
lemma numerator_step (c m d den ell j h y : Series)
    (hd : c * euler d = m*d) (he : c * euler den = ell*den)
    (hy : d*den*y = d*j+h) :
    d*(den*c)*euler y = d*(c*euler j-ell*j)+(c*euler h-(ell+m)*h) := by
  have hh := congrArg euler hy
  simp only [euler_add,euler_mul] at hh
  linear_combination c * hh - (ell+m) * hy - (den*y-j) * hd - d*y * he

noncomputable def x : Series := X
noncomputable def b : Series := 1+x^2
noncomputable def t : Series := 1-x+x^2
noncomputable def q : Series := t^2-4*x^2
noncomputable def c : Series := 2*b*q
noncomputable def m : Series := b*euler q
noncomputable def ell (k : ℕ) : Series := 2*q*euler b + (k : Series)*euler c
noncomputable def d : Series := t-2*x^2*S
noncomputable def y : Series := 2*x^2*A

lemma d_sq : d*d = q := by
  unfold d q t x
  linear_combination -4*(X : Series)^2 * S_eq

lemma d_nonzero : d ≠ 0 := by
  intro h
  simpa [d,t,x,PowerSeries.constantCoeff_X] using congrArg (constantCoeff (R := ℤ)) h

lemma b_nonzero : b ≠ 0 := by
  intro h
  simpa [b,x,PowerSeries.constantCoeff_X] using congrArg (constantCoeff (R := ℤ)) h

lemma c_nonzero : c ≠ 0 := by
  intro h
  simpa [c,b,q,t,x,PowerSeries.constantCoeff_X,show (2:Series) = 1+1 by ring] using congrArg (constantCoeff (R := ℤ)) h

lemma d_diff : c*euler d = m*d := by
  apply mul_left_cancel₀ d_nonzero
  have h := congrArg euler d_sq
  simp only [euler_mul] at h
  unfold c m
  linear_combination b*q*h - b*euler q*d_sq

lemma den_diff (k : ℕ) : c * euler (b*c^k) = ell k * (b*c^k) := by
  cases k with
  | zero => simp [ell,c]; ring
  | succ k =>
    simp only [euler_mul,euler_pow,Nat.succ_sub_one,ell,c]
    ring

lemma ba_relation : b*d*A = x^2*(1-x^2)*((S-1)*S) := by
  unfold b d t x
  linear_combination (1+(X : Series)^2)*A_eq - 2*(X : Series)^2*S*R_eq

lemma y_relation :
    d*(b*c^0)*y = d*(-(1-x^2)*(1-x)) + (1-x^2)*((1-x)*t-2*x^2) := by
  have h := ba_relation
  unfold b d t x at h ⊢
  simp only [pow_zero,mul_one,y,x]
  linear_combination 2*(X : Series)^2*h - 2*(X : Series)^2*(1-(X : Series)^2)*S_eq

-- For each k these polynomials represent the numerator of the k-th Euler
-- derivative of y with denominator d * b * c^k.
noncomputable def j0 : Series := -1 + x + x ^ 2 - x ^ 3
noncomputable def h0 : Series := 1 - 2 * x - x ^ 2 + x ^ 3 + x ^ 5
noncomputable def j1 : Series :=
  2 * x + 4 * x ^ 2 - 26 * x ^ 3 + 4 * x ^ 4 - 8 * x ^ 5 + 28 * x ^ 6 - 6 * x ^ 7 + 4 * x ^ 8
    - 2 * x ^ 9
noncomputable def h1 : Series :=
  -2 * x - 2 * x ^ 2 + 32 * x ^ 3 - 22 * x ^ 4 + 18 * x ^ 5 - 56 * x ^ 6 + 6 * x ^ 7 - 18 * x ^ 8
    - 6 * x ^ 10 + 2 * x ^ 11
noncomputable def j2 : Series :=
  4 * x + 16 * x ^ 2 - 180 * x ^ 3 + 272 * x ^ 4 + 48 * x ^ 5 + 304 * x ^ 6 - 664 * x ^ 7
    - 288 * x ^ 8 - 296 * x ^ 9 + 208 * x ^ 10 + 16 * x ^ 11 - 16 * x ^ 12 - 12 * x ^ 13
    + 16 * x ^ 14 - 4 * x ^ 15
noncomputable def h2 : Series :=
  -4 * x - 12 * x ^ 2 + 200 * x ^ 3 - 428 * x ^ 4 + 284 * x ^ 5 - 432 * x ^ 6 + 928 * x ^ 7
    + 384 * x ^ 8 + 96 * x ^ 9 + 224 * x ^ 10 - 48 * x ^ 11 + 384 * x ^ 12 + 164 * x ^ 13
    - 36 * x ^ 14 + 40 * x ^ 15 - 20 * x ^ 16 + 4 * x ^ 17
noncomputable def j3 : Series :=
  8 * x + 80 * x ^ 2 - 1096 * x ^ 3 + 3024 * x ^ 4 - 320 * x ^ 5 - 3536 * x ^ 6 - 8008 * x ^ 7
    + 2448 * x ^ 8 + 19528 * x ^ 9 + 10720 * x ^ 10 + 960 * x ^ 11 - 16352 * x ^ 12 - 1224 * x ^ 13
    + 1264 * x ^ 14 + 4488 * x ^ 15 - 944 * x ^ 16 - 1024 * x ^ 17 + 432 * x ^ 18 - 120 * x ^ 19
    + 48 * x ^ 20 - 8 * x ^ 21
noncomputable def h3 : Series :=
  -8 * x - 72 * x ^ 2 + 1184 * x ^ 3 - 4024 * x ^ 4 + 4424 * x ^ 5 + 608 * x ^ 6 + 4744 * x ^ 7
    + 5000 * x ^ 8 - 36384 * x ^ 9 + 27704 * x ^ 10 - 25320 * x ^ 11 + 43168 * x ^ 12
    - 21880 * x ^ 13 - 11480 * x ^ 14 - 8064 * x ^ 15 - 11528 * x ^ 16 + 5976 * x ^ 17
    - 5248 * x ^ 18 + 440 * x ^ 19 - 424 * x ^ 20 + 128 * x ^ 21 - 56 * x ^ 22 + 8 * x ^ 23
noncomputable def residual : Series := 4*x^5*(72710*x^2-13107*x-59075)
-- Column j contains the coefficients in v of p j (v+j-2).
def bp (k j : ℕ) : ℤ :=
  match k, j with
  | 0, 0 => 0
  | 0, 1 => 256974
  | 0, 2 => 247200
  | 0, 3 => -628368
  | 0, 4 => 502716
  | 0, 5 => -57712
  | 0, 6 => -242586
  | 0, 7 => 145420
  | 1, 0 => 393275
  | 1, 1 => -979621
  | 1, 2 => 462374
  | 1, 3 => 344406
  | 1, 4 => -224078
  | 1, 5 => 150788
  | 1, 6 => -107629
  | 1, 7 => -36347
  | 2, 0 => -149531
  | 2, 1 => 425521
  | 2, 2 => -283258
  | 2, 3 => 157018
  | 2, 4 => -215794
  | 2, 5 => -40402
  | 2, 6 => 156073
  | 2, 7 => -91327
  | 3, 0 => 13230
  | 3, 1 => -44206
  | 3, 2 => 35492
  | 3, 3 => -52920
  | 3, 4 => 70984
  | 3, 5 => -26460
  | 3, 6 => 48722
  | 3, 7 => -17746
  | _, _ => 0
noncomputable def l0 : Series :=
  256974 * x + 247200 * x ^ 2 - 628368 * x ^ 3 + 502716 * x ^ 4 - 57712 * x ^ 5 - 242586 * x ^ 6
    + 145420 * x ^ 7
noncomputable def l1 : Series :=
  393275 - 979621 * x + 462374 * x ^ 2 + 344406 * x ^ 3 - 224078 * x ^ 4 + 150788 * x ^ 5
    - 107629 * x ^ 6 - 36347 * x ^ 7
noncomputable def l2 : Series :=
  -149531 + 425521 * x - 283258 * x ^ 2 + 157018 * x ^ 3 - 215794 * x ^ 4 - 40402 * x ^ 5
    + 156073 * x ^ 6 - 91327 * x ^ 7
noncomputable def l3 : Series :=
  13230 - 44206 * x + 35492 * x ^ 2 - 52920 * x ^ 3 + 70984 * x ^ 4 - 26460 * x ^ 5 + 48722 * x ^ 6
    - 17746 * x ^ 7
lemma j_step0 : c*euler j0 - ell 0*j0 = j1 := by
  simp [j0,j1,ell,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4]
  ring
lemma h_step0 : c*euler h0 - (ell 0+m)*h0 = h1 := by
  simp [h0,h1,ell,m,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4]
  ring
lemma j_step1 : c*euler j1 - ell 1*j1 = j2 := by
  simp [j1,j2,ell,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4,
    show euler (6:Series) = 0 from euler_nat 6, show euler (8:Series) = 0 from euler_nat 8,
    show euler (26:Series) = 0 from euler_nat 26, show euler (28:Series) = 0 from euler_nat 28]
  ring
lemma h_step1 : c*euler h1 - (ell 1+m)*h1 = h2 := by
  simp [h1,h2,ell,m,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4,
    show euler (6:Series) = 0 from euler_nat 6, show euler (18:Series) = 0 from euler_nat 18,
    show euler (22:Series) = 0 from euler_nat 22, show euler (32:Series) = 0 from euler_nat 32,
    show euler (56:Series) = 0 from euler_nat 56]
  ring
lemma j_step2 : c*euler j2 - ell 2*j2 = j3 := by
  simp [j2,j3,ell,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4,
    show euler (12:Series) = 0 from euler_nat 12, show euler (16:Series) = 0 from euler_nat 16,
    show euler (48:Series) = 0 from euler_nat 48, show euler (180:Series) = 0 from euler_nat 180,
    show euler (208:Series) = 0 from euler_nat 208, show euler (272:Series) = 0 from euler_nat 272,
    show euler (288:Series) = 0 from euler_nat 288, show euler (296:Series) = 0 from euler_nat 296,
    show euler (304:Series) = 0 from euler_nat 304, show euler (664:Series) = 0 from euler_nat 664]
  ring
lemma h_step2 : c*euler h2 - (ell 2+m)*h2 = h3 := by
  simp [h2,h3,ell,m,c,q,b,t,x,
    show euler (2:Series) = 0 from euler_nat 2, show euler (4:Series) = 0 from euler_nat 4,
    show euler (12:Series) = 0 from euler_nat 12, show euler (20:Series) = 0 from euler_nat 20,
    show euler (36:Series) = 0 from euler_nat 36, show euler (40:Series) = 0 from euler_nat 40,
    show euler (48:Series) = 0 from euler_nat 48, show euler (96:Series) = 0 from euler_nat 96,
    show euler (164:Series) = 0 from euler_nat 164, show euler (200:Series) = 0 from euler_nat 200,
    show euler (224:Series) = 0 from euler_nat 224, show euler (284:Series) = 0 from euler_nat 284,
    show euler (384:Series) = 0 from euler_nat 384, show euler (428:Series) = 0 from euler_nat 428,
    show euler (432:Series) = 0 from euler_nat 432, show euler (928:Series) = 0 from euler_nat 928]
  ring

lemma scaled_euler :
    l3*euler (euler (euler y)) + l2*euler (euler y) + l1*euler y + l0*y = residual := by
  have hinit : d*(b*c^0)*y = d*j0+h0 := by
    have hj : j0 = -(1-x^2)*(1-x) := by unfold j0; ring
    have hh : h0 = (1-x^2)*((1-x)*t-2*x^2) := by unfold h0 t; ring
    rw [hj,hh]
    exact y_relation
  have hh1 := numerator_step c m d (b*c^0) (ell 0) j0 h0 y d_diff (den_diff 0) hinit
  rw [j_step0,h_step0,show b*c^0*c = b*c^1 by ring] at hh1
  have hh2 := numerator_step c m d (b*c^1) (ell 1) j1 h1 (euler y) d_diff (den_diff 1) hh1
  rw [j_step1,h_step1,show b*c^1*c = b*c^2 by ring] at hh2
  have hh3 := numerator_step c m d (b*c^2) (ell 2) j2 h2 (euler (euler y)) d_diff (den_diff 2) hh2
  rw [j_step2,h_step2,show b*c^2*c = b*c^3 by ring] at hh3
  have hjs : l3*j3 + l2*c*j2 + l1*c^2*j1 + l0*c^3*j0 = b*c^3*residual := by
    unfold l3 l2 l1 l0 j3 j2 j1 j0 c b q t residual
    ring
  have hhs : l3*h3 + l2*c*h2 + l1*c^2*h1 + l0*c^3*h0 = 0 := by
    unfold l3 l2 l1 l0 h3 h2 h1 h0 c b q t
    ring
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d_nonzero b_nonzero) (pow_ne_zero 3 c_nonzero))
  linear_combination l3*hh3+l2*c*hh2+l1*c^2*hh1+l0*c^3*hinit+d*hjs+hhs

end Differential
section Coefficients

open PowerSeries

lemma coeff_euler (f : Series) (k : ℕ) :
    coeff k (euler f) = (k : ℤ) * coeff k f := by
  cases k with
  | zero => simp [euler]
  | succ k =>
    unfold euler
    rw [coeff_Xmul,coeff_derivative]
    push_cast
    ring

lemma coeff_int_mul (z : ℤ) (f : Series) (k : ℕ) :
    coeff k ((z : Series)*f) = z*coeff k f := by
  rw [← map_intCast (PowerSeries.C : ℤ →+* Series),coeff_C_mul]
  rfl

noncomputable def row (j : ℕ) (f : Series) : Series :=
  (bp 3 j : Series)*euler (euler (euler f)) + (bp 2 j : Series)*euler (euler f) +
    (bp 1 j : Series)*euler f + (bp 0 j : Series)*f

def evalRow (j : ℕ) (v : ℤ) : ℤ :=
  bp 3 j*v^3 + bp 2 j*v^2 + bp 1 j*v + bp 0 j

lemma coeff_row (j k : ℕ) (f : Series) : coeff k (row j f) = evalRow j k * coeff k f := by
  simp only [row, evalRow, map_add, coeff_int_mul, coeff_euler]
  ring

lemma row_matches (j n : ℕ) (hj : j < 8) :
    evalRow j ((n : ℤ)+2-j) = p j n := by
  interval_cases j <;> norm_num [evalRow,bp,p] <;> ring

lemma rows_expand :
    ∑ j ∈ range 8, x^j*row j y =
      l3*euler (euler (euler y)) + l2*euler (euler y) + l1*euler y + l0*y := by
  norm_num [sum_range_succ,row,bp,l3,l2,l1,l0]
  ring

lemma coeff_residual (n : ℕ) (hn : 7 ≤ n) : coeff (n+2) residual = 0 := by
  have h : residual = X^7 * C 290840 + X^6 * C (-52428) + X^5 * C (-236300) := by
    simp only [map_neg, map_ofNat, residual,x]
    ring
  rw [h]
  simp only [map_add,coeff_X_pow_mul',if_pos (show 7 ≤ n+2 by omega),
    if_pos (show 6 ≤ n+2 by omega),if_pos (show 5 ≤ n+2 by omega),
    coeff_C,if_neg (show n+2-7 ≠ 0 by omega),if_neg (show n+2-6 ≠ 0 by omega),
    if_neg (show n+2-5 ≠ 0 by omega),add_zero]

lemma coeff_y (k : ℕ) : coeff (k+2) y = 2*a k := by
  rw [show y = X^2 * ((2 : ℤ) : Series)*A by unfold y x; ring]
  rw [show X^2 * ((2 : ℤ) : Series)*A = X^2*(((2 : ℤ) : Series)*A) by ring,
    coeff_X_pow_mul,coeff_int_mul,coeff_A,a_eq_weight]
  rfl

lemma recurrence (n : ℕ) (hn : 7 ≤ n) :
    ∑ j ∈ range 8, p j n * a (n-j) = 0 := by
  have h := congrArg (coeff (n+2)) (rows_expand.trans scaled_euler)
  rw [map_sum,coeff_residual n hn] at h
  have term (j : ℕ) (hj : j ∈ range 8) :
      coeff (n+2) (x^j*row j y) = 2*(p j n*a (n-j)) := by
    have hj' := mem_range.mp hj
    rw [x,coeff_X_pow_mul',if_pos (by omega : j ≤ n+2),coeff_row]
    have harg : ((n+2-j : ℕ) : ℤ) = (n : ℤ)+2-j := by omega
    rw [harg,row_matches _ _ hj',show n+2-j = n-j+2 by omega,coeff_y]
    ring
  rw [sum_congr rfl term,← mul_sum] at h
  omega

end Coefficients

end Proof_S_oeis_a202846

theorem OMA.solution : type_of% @OMA.S_oeis_a202846.main := by
  exact Proof_S_oeis_a202846.recurrence
