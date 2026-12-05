import OMAStatements.S_oeis_a094913
import Mathlib

-- Credit: @jsnider3

namespace OMAa094913
open List
open OMA.S_oeis_a094913 (σ w)

def zeros (k : ℕ) : List Bool := List.replicate k false

def block : ℕ → List Bool
  | 0 => [true]
  | k + 1 => block k ++ block k ++ [false]

theorem map_append (u v : List Bool) : σ (u ++ v) = σ u ++ σ v := by
  simp [σ, List.flatMap_append]

theorem step_block (k : ℕ) : σ (block k) = block (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [block, map_append, ih]
    rfl

theorem iterate_block (k : ℕ) : σ^[k] [true] = block k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_block]

theorem block_prefix_succ (k : ℕ) : block k <+: block (k+1) :=
  ⟨block k ++ [false], by simp [block, List.append_assoc]⟩

theorem block_prefix {k j : ℕ} (h : k ≤ j) : block k <+: block j :=
  Nat.le_induction (by simp : block k <+: block k) (fun j _ hj => hj.trans (block_prefix_succ j)) j h

theorem block_length (k : ℕ) : (block k).length + 1 = 2 ^ (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = (k+1)+1 by rfl, pow_succ]
    simp only [block, List.length_append, List.length_singleton]
    omega

theorem block_long (k : ℕ) : k < (block k).length := by
  induction k with
  | zero => decide
  | succ k ih => simp only [block, List.length_append, List.length_singleton]; omega

theorem block_first (k : ℕ) : ∃ t, block k = true :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ block k ++ [false], by simp only [block, ht, List.cons_append]⟩

theorem occurrence_append {a : Bool} {pre post u v : List Bool}
    (h : pre ++ (a :: post) = u ++ v) :
      (∃ r, u = pre ++ (a :: r) ∧ post = r ++ v) ∨
      (∃ l, pre = u ++ l ∧ v = l ++ (a :: post)) := by
  induction pre generalizing u with
  | nil =>
    cases u with
    | nil => exact Or.inr ⟨[], rfl, h.symm⟩
    | cons x u =>
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      exact Or.inl ⟨u, rfl, htail⟩
  | cons x pre ih =>
    cases u with
    | nil => exact Or.inr ⟨x::pre, rfl, h.symm⟩
    | cons y u =>
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      rcases ih htail with ⟨r, hr, he⟩ | ⟨l, hl, he⟩
      · exact Or.inl ⟨r, congrArg (List.cons x) hr, he⟩
      · exact Or.inr ⟨l, congrArg (List.cons x) hl, he⟩

theorem zeros_end (k : ℕ) : zeros k ++ [false] = zeros (k+1) := by
  simp [zeros, List.replicate_succ']

theorem block_gap {k : ℕ} {pre post : List Bool}
    (h : block k = pre ++ true :: post) :
    post = zeros k ∨ ∃ j < k, ∃ r, post = zeros j ++ true :: r := by
  induction k generalizing pre post with
  | zero =>
    cases pre with
    | nil => simpa [block, zeros] using h.symm
    | cons a pre =>
      have := congrArg List.length h
      simp [block] at this
  | succ k ih =>
    have hs : pre ++ true :: post = block k ++ (block k ++ [false]) := by
      simpa only [block, List.append_assoc] using h.symm
    rcases occurrence_append hs with ⟨r, hr, hp⟩ | ⟨l, hl, ht⟩
    · rcases ih hr with he | ⟨j, hj, r', hj'⟩
      · obtain ⟨tail, ht⟩ := block_first k
        exact Or.inr ⟨k, by omega, tail ++ [false], by simp [hp, he, ht]⟩
      · exact Or.inr ⟨j, by omega, r' ++ block k ++ [false], by
          simp [hp, hj', List.append_assoc]⟩
    · rcases occurrence_append ht.symm with ⟨r, hr, hp⟩ | ⟨l', hl', he⟩
      · rcases ih hr with he | ⟨j, hj, r', hj'⟩
        · exact Or.inl (by rw [hp, he, zeros_end])
        · exact Or.inr ⟨j, by omega, r' ++ [false], by simp [hp, hj', List.append_assoc]⟩
      · cases l' <;> simp at he

theorem block_tail (k : ℕ) : ∃ pre, block k = pre ++ true :: zeros k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨pre, hp⟩ := ih
    refine ⟨block k ++ pre, ?_⟩
    conv_lhs =>
      rw [block]
      arg 1
      arg 2
      rw [hp]
    simp only [List.append_assoc, List.cons_append, zeros_end]

def chunk (k : ℕ) (b : Bool) : List Bool :=
  if b then block k ++ block k ++ [false] else [false]

def expand (k : ℕ) (l : List Bool) : List Bool := l.flatMap (chunk k)

theorem chunk_block (k s : ℕ) : expand k (block s) = block (k + 1 + s) := by
  induction s with
  | zero => simp [expand, block, chunk]
  | succ s ih =>
    change expand k (block s ++ block s ++ [false]) =
      block (k+1+s) ++ block (k+1+s) ++ [false]
    simp only [expand, List.flatMap_append] at ih ⊢
    rw [ih]
    rfl

theorem occurrence_expand (k : ℕ) {l pre post : List Bool}
    (h : pre ++ true :: post = expand k l) :
    ∃ l₁ l₂ u v, l = l₁ ++ true :: l₂ ∧
      chunk k true = u ++ true :: v ∧ pre = expand k l₁ ++ u ∧ post = v ++ expand k l₂ := by
  induction l generalizing pre post with
  | nil => cases pre <;> simp [expand] at h
  | cons b l ih =>
    change pre ++ true :: post = chunk k b ++ expand k l at h
    rcases occurrence_append h with ⟨r, hr, hp⟩ | ⟨p, hp, ht⟩
    · cases b
      · cases pre <;> simp [chunk] at hr
      · exact ⟨[], l, pre, r, rfl, hr, rfl, hp⟩
    · obtain ⟨l₁, l₂, u, v, hl, hc, hp', ht'⟩ := ih ht.symm
      refine ⟨b::l₁, l₂, u, v, congrArg (List.cons b) hl, hc, ?_, ht'⟩
      rw [hp, hp']
      simp [expand, List.append_assoc]

theorem zeros_len (k : ℕ) : (zeros k).length = k := by simp [zeros]

theorem zeros_no_true (k : ℕ) : true ∉ zeros k := by simp [zeros]

theorem zeros_split {j k : ℕ} (h : j ≤ k) : zeros k = zeros j ++ zeros (k-j) := by
  unfold zeros
  rw [← List.replicate_add, Nat.add_sub_of_le h]

theorem short_gap {r s : List Bool} {j k : ℕ} {b : Bool} (hj : j < k) :
    zeros k ++ b :: s ≠ zeros j ++ true :: r := by
  intro h
  have h1 : zeros (j+1) <+: zeros k ++ b :: s := by
    conv_rhs => rw [zeros_split (show j+1 ≤ k by omega)]
    exact ⟨zeros (k-(j+1)) ++ b::s, by simp [List.append_assoc]⟩
  have h2 : zeros j ++ [true] <+: zeros k ++ b :: s := ⟨r, by simpa [List.append_assoc] using h.symm⟩
  have he := (List.prefix_of_prefix_length_le h2 h1 (by simp [zeros])).eq_of_length (by simp [zeros])
  exact zeros_no_true (j+1) (he ▸ (by simp : true ∈ zeros j ++ [true]))

theorem parsed_history (k : ℕ) {l pre post : List Bool} {b : Bool}
    (h : pre ++ true :: (zeros k ++ b :: post) = expand k l) :
    ∃ s : List Bool, pre ++ true :: zeros k =
      if b then expand k s ++ block k else expand k s ++ block k ++ block k := by
  obtain ⟨s, t, u, v, _, hc, hp, ht⟩ := occurrence_expand k h
  have hcv : u ++ true :: v = block k ++ (block k ++ [false]) := by
    simpa [chunk, List.append_assoc] using hc.symm
  rcases occurrence_append hcv with ⟨r, hr, hv⟩ | ⟨l', hu, hv⟩
  · have ht' : zeros k ++ b :: post = r ++ (block k ++ [false]) ++ expand k t := by
      rw [ht, hv]
    rcases block_gap hr with he | ⟨j, hj, r', hshort⟩
    · have hb : b = true := by
        obtain ⟨tail, hhead⟩ := block_first k
        rw [he, hhead, List.append_assoc, List.append_assoc] at ht'
        exact (List.cons.inj (List.append_cancel_left ht')).1
      rw [he] at hr
      refine ⟨s, ?_⟩
      rw [hp, hb, hr]
      simp [List.append_assoc]
    · exfalso
      apply short_gap (b := b) hj
      simpa [hshort, List.append_assoc] using ht'
  · rcases occurrence_append hv.symm with ⟨r, hr, ht''⟩ | ⟨x, _, hx⟩
    · have ht' : zeros k ++ b :: post = r ++ [false] ++ expand k t := by rw [ht, ht'']
      rcases block_gap hr with he | ⟨j, hj, r', hshort⟩
      · have hb : b = false := by
          rw [he, List.append_assoc] at ht'
          exact (List.cons.inj (List.append_cancel_left ht')).1
        rw [he] at hr
        refine ⟨s, ?_⟩
        rw [hp, hu, hb, hr]
        simp [List.append_assoc]
      · exfalso
        apply short_gap (b := b) hj
        simpa [hshort, List.append_assoc] using ht'
    · cases x <;> simp at hx

theorem block_zero_suffix (k : ℕ) : zeros k <:+ block k := by
  obtain ⟨s, h⟩ := block_tail k
  exact ⟨s ++ [true], by simpa [List.append_assoc] using h.symm⟩

theorem chunk_zero_suffix (k : ℕ) : zeros (k+1) <:+ chunk k true := by
  obtain ⟨p, hp⟩ := block_zero_suffix k
  refine ⟨block k ++ p, ?_⟩
  simpa [← zeros_end, chunk, List.append_assoc] using congrArg (fun x => block k ++ x ++ [false]) hp

theorem expand_zero_suffix (k : ℕ) (s : List Bool) (j : ℕ)
    (hj : j ≤ k+1) (hlen : j ≤ (expand k s).length) : zeros j <:+ expand k s := by
  induction s using List.reverseRecOn generalizing j with
  | nil => simp [expand] at hlen; subst j; simp [zeros]
  | append_singleton s b ih =>
    have hex : expand k (s ++ [b]) = expand k s ++ chunk k b := by
      simp [expand, List.flatMap_append]
    rw [hex] at hlen ⊢
    cases b with
    | true =>
      have hz : zeros j <:+ zeros (k+1) := by
        refine ⟨zeros (k+1-j), ?_⟩
        unfold zeros
        rw [← replicate_add, show k+1-j+j=k+1 by omega]
      exact hz.trans ((chunk_zero_suffix k).trans (List.suffix_append _ _))
    | false =>
      change j ≤ (expand k s ++ [false]).length at hlen
      change zeros j <:+ expand k s ++ [false]
      cases j with
      | zero => simp [zeros]
      | succ j =>
        have h' : j ≤ (expand k s).length := by simp at hlen; omega
        obtain ⟨p, hp⟩ := ih j (by omega) h'
        exact ⟨p, by rw [← zeros_end, ← List.append_assoc, ← hp]⟩

def factor (u : List Bool) : Prop := ∃ k, u <:+: block k

def special (u : List Bool) : Prop := factor (u++[true]) ∧ factor (u++[false])

theorem factor_extend (u : List Bool) (h : factor u) : ∃ b, factor (u++[b]) := by
  obtain ⟨k, l, r, hr⟩ := h
  cases r with
  | nil =>
    obtain ⟨tail, ht⟩ := block_first k
    refine ⟨true, k+1, l, tail ++ [false], ?_⟩
    simp only [List.append_nil] at hr
    rw [block]
    calc
      _ = (l ++ u) ++ (true :: tail) ++ [false] := by simp [List.append_assoc]
      _ = _ := by rw [hr, ← ht]
  | cons b r =>
    exact ⟨b, k, l, r, by simpa [List.append_assoc] using hr⟩

theorem special_suffix {u v : List Bool} (h : special v) (hs : u <:+ v) : special u := by
  obtain ⟨l, rfl⟩ := hs
  constructor
  · obtain ⟨k, p, q, he⟩ := h.1
    exact ⟨k, p++l, q, by simpa [List.append_assoc] using he⟩
  · obtain ⟨k, p, q, he⟩ := h.2
    exact ⟨k, p++l, q, by simpa [List.append_assoc] using he⟩

def common (k : ℕ) := zeros k ++ block k

theorem common_special (k : ℕ) : special (common k) := by
  obtain ⟨l, ht⟩ := block_zero_suffix k
  obtain ⟨r, hr⟩ := block_first k
  constructor
  · refine ⟨k+2, ?_⟩
    have hblock : block (k+2) = chunk k true ++ chunk k true ++ [false] := by
      simp only [block, chunk, if_true]
    have hzero : zeros k <:+ zeros (k+1) := ⟨[false], by simp [zeros, List.replicate_succ]⟩
    obtain ⟨s, hs⟩ := hzero.trans (chunk_zero_suffix k)
    refine ⟨s, r ++ [false] ++ [false], ?_⟩
    calc
      _ = (s ++ zeros k) ++ (block k ++ (true :: r) ++ [false]) ++ [false] := by
        simp [common, List.append_assoc]
      _ = chunk k true ++ chunk k true ++ [false] := by rw [hs, ← hr]; rfl
      _ = _ := hblock.symm
  · refine ⟨k+1, l, [], ?_⟩
    calc
      _ = (l ++ zeros k) ++ block k ++ [false] := by simp [common, List.append_assoc]
      _ = _ := by rw [ht]; rfl

theorem marker_history {p : List Bool} {k : ℕ} {b : Bool}
    (h : factor ((p ++ true :: zeros k) ++ [b])) :
    ∃ s, p ++ true :: zeros k <:+
      (if b then expand k s ++ block k else expand k s ++ block k ++ block k) := by
  obtain ⟨m,l,r,hr⟩ := h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ max m (k+1) by omega)
  have hinf : ((p ++ true :: zeros k) ++ [b]) <:+: block (k+1+t) := by
    rw [← ht]
    exact (show ((p ++ true :: zeros k) ++ [b]) <:+: block m from ⟨l,r,hr⟩).trans
      ((block_prefix (show m ≤ max m (k+1) by omega)).isInfix)
  obtain ⟨l',r',h'⟩ := hinf
  have h'' : (l' ++ p) ++ true :: (zeros k ++ b :: r') = expand k (block t) := by
    rw [chunk_block]
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h'
  obtain ⟨s, hs⟩ := parsed_history k h''
  exact ⟨s, ⟨l', by simpa [List.append_assoc] using hs⟩⟩

/-- The longest common suffix permitting both next letters for a fixed zero-run length. -/
theorem special_criterion (p : List Bool) (k : ℕ) :
    special (p ++ true :: zeros k) ↔ p ++ true :: zeros k <:+ common k := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := marker_history h.1
    obtain ⟨t, ht⟩ := marker_history h.2
    simp only [if_true, if_false, Bool.false_eq_true] at hs ht
    let u := p ++ true :: zeros k
    have hcomm : common k <:+ expand k t ++ block k ++ block k := by
      obtain ⟨v, hv⟩ := block_zero_suffix k
      refine ⟨expand k t ++ v, ?_⟩
      rw [show expand k t ++ block k ++ block k =
        (expand k t ++ (v ++ zeros k)) ++ block k by rw [← hv]]
      simp [common, List.append_assoc]
    by_cases hlen : u.length ≤ (common k).length
    · exact List.suffix_of_suffix_length_le ht hcomm hlen
    · exfalso
      have htrue : (true :: common k) <:+ expand k t ++ block k ++ block k := by
        obtain ⟨v, hv⟩ := block_tail k
        refine ⟨expand k t ++ v, ?_⟩
        simpa only [common, List.append_assoc, List.cons_append] using
          congrArg (fun x => expand k t ++ x ++ block k) hv.symm
      have hlarge : (true :: common k) <:+ u :=
        List.suffix_of_suffix_length_le htrue ht (by simp; omega)
      have hwrong := hlarge.trans hs
      have hsize : k+1 ≤ (expand k s).length := by
        have hl := hwrong.length_le
        simp [common, zeros] at hl
        omega
      obtain ⟨v, hv⟩ := expand_zero_suffix k s (k+1) (by omega) hsize
      have hfalse : (false :: common k) <:+ expand k s ++ block k := by
        refine ⟨v, ?_⟩
        rw [← hv]
        simp [common, zeros, List.replicate_succ, List.append_assoc]
      have he := (List.suffix_of_suffix_length_le hwrong hfalse (by simp)).eq_of_length (by simp)
      simp at he
  · exact special_suffix (common_special k)

theorem w_at_block {i k : ℕ} (h : i < (block k).length) : w i = (block k)[i] := by
  have h' : i < (block (i+1)).length := by have := block_long (i+1); omega
  have hw : w i = (block (i+1))[i] := by
    simp [w, iterate_block, List.getD_eq_getElem?_getD, h']
  rcases le_total k (i+1) with hk | hk
  · exact hw.trans ((block_prefix hk).getElem h).symm
  · exact hw.trans ((block_prefix hk).getElem h')

theorem factor_iff (u : List Bool) :
    factor u ↔ ∃ i : ℕ, ∀ j : Fin u.length, w (i+j) = u[j] := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi, hh⟩ := List.infix_iff_getElem?.mp hk
    refine ⟨i, fun j => ?_⟩
    rw [Nat.add_comm i, w_at_block (show (j:ℕ)+i < (block k).length by omega)]
    exact (List.getElem?_eq_some_iff.mp (hh j j.isLt)).2
  · rintro ⟨i, hi⟩
    let k := i+u.length
    have hk := block_long k
    refine ⟨k, List.infix_iff_getElem?.mpr ⟨i, by omega, fun j hj => ?_⟩⟩
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨by omega, (w_at_block (show j+i < (block k).length by omega)).symm.trans
      (by simpa [Nat.add_comm] using hi ⟨j,hj⟩)⟩

def language (n : ℕ) : Set (List Bool) := {l | l.length = n ∧ factor l}

def extensions (n : ℕ) (b : Bool) : Set (List Bool) :=
  {l | l.length = n ∧ factor (l++[b])}

def specials (n : ℕ) : Set (List Bool) := {l | l.length = n ∧ special l}

theorem occurrence_count (n : ℕ) :
    OMA.S_oeis_a094913.A006697 n = (language n).ncard := by
  unfold OMA.S_oeis_a094913.A006697
  refine Set.ncard_congr (fun u _ => List.ofFn u) ?_ ?_ ?_
  · intro u hu
    refine ⟨by simp, (factor_iff _).mpr ?_⟩
    rcases hu with ⟨i, hi⟩
    refine ⟨i, fun j => ?_⟩
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact hi ⟨j.val, by simpa using j.isLt⟩
  · intro _ _ _ _ h
    exact List.ofFn_injective h
  · intro u hu
    obtain ⟨hlen, hfactor⟩ := hu
    subst n
    refine ⟨fun i => u[i], (factor_iff _).mp hfactor, List.ofFn_getElem⟩

theorem finite_words (n : ℕ) : {l : List Bool | l.length = n}.Finite := by
  apply (Set.finite_range (List.ofFn : (Fin n → Bool) → List Bool)).subset
  intro l hl
  change l.length = n at hl
  subst n
  exact ⟨fun i => l[i], List.ofFn_getElem⟩

theorem factor_prefix {u v : List Bool} (h : factor (u++v)) : factor u :=
  h.imp (fun _ hw => (List.infix_append_left : u <:+: u++v).trans hw)

/-- Every factor has at least one extension, and a special factor contributes one extra extension. -/
theorem language_difference (n : ℕ) :
    (language (n+1)).ncard = (language n).ncard+(specials n).ncard := by
  have hfinite (b) : (extensions n b).Finite := (finite_words n).subset fun _ h => h.1
  have hleft : language n = extensions n true ∪ extensions n false := by
    ext l
    change (l.length=n ∧ factor l) ↔
      (l.length=n ∧ factor (l++[true])) ∨ (l.length=n ∧ factor (l++[false]))
    constructor
    · rintro ⟨hl, hf⟩
      obtain ⟨b, hb⟩ := factor_extend l hf
      cases b
      · exact Or.inr ⟨hl,hb⟩
      · exact Or.inl ⟨hl,hb⟩
    · rintro (⟨hl,hf⟩ | ⟨hl,hf⟩) <;> exact ⟨hl,factor_prefix hf⟩
  have hright : language (n+1) =
      (fun l => l++[true]) '' extensions n true ∪
      (fun l => l++[false]) '' extensions n false := by
    ext l
    constructor
    · intro hl
      have hlen : l.length=n+1 := hl.1
      have hne : l ≠ [] := by intro he; simp [he] at hlen
      obtain ⟨p,b,rfl⟩ : ∃ p b, p ++ [b] = l :=
        ⟨l.dropLast, l.getLast hne, List.dropLast_append_getLast hne⟩
      have hp : p.length = n := by simpa using hlen
      cases b
      · exact Or.inr ⟨p,⟨hp,hl.2⟩,rfl⟩
      · exact Or.inl ⟨p,⟨hp,hl.2⟩,rfl⟩
    · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) <;> exact ⟨by simp [hp.1],hp.2⟩
  have hinter : extensions n true ∩ extensions n false = specials n := by
    ext l
    change ((l.length=n ∧ factor (l++[true])) ∧
      (l.length=n ∧ factor (l++[false]))) ↔ l.length=n ∧ special l
    unfold special
    tauto
  have hf (b : Bool) : Function.Injective (fun l : List Bool => l++[b]) :=
    fun _ _ he => List.append_cancel_right he
  have hdis : Disjoint ((fun l => l++[true]) '' extensions n true)
      ((fun l => l++[false]) '' extensions n false) := by
    rw [Set.disjoint_left]
    rintro l ⟨p,_,rfl⟩ ⟨q,_,hq⟩
    have he := congrArg List.reverse hq
    simp at he
  rw [hright, Set.ncard_union_eq hdis ((hfinite true).image _) ((hfinite false).image _),
    Set.ncard_image_of_injective _ (hf true), Set.ncard_image_of_injective _ (hf false)]
  have h := Set.ncard_union_add_ncard_inter (extensions n true) (extensions n false) (hfinite true) (hfinite false)
  simpa only [← hleft, hinter] using h.symm

theorem split_last (l : List Bool) : l = zeros l.length ∨
    ∃ p k, l = p ++ true :: zeros k := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l b ih =>
    cases b
    · rcases ih with ih | ⟨p,k,ih⟩
      · exact Or.inl (by rw [List.length_append, List.length_singleton, ← zeros_end, ← ih])
      · exact Or.inr ⟨p,k+1,by rw [ih, List.append_assoc, List.cons_append, zeros_end]⟩
    · exact Or.inr ⟨l,0,rfl⟩

theorem zeros_count_after (k : ℕ) (r : List Bool) :
    ((zeros k ++ true :: r).takeWhile (!·)).length = k := by
  induction k with
  | zero => simp [zeros]
  | succ k ih => simp [zeros, List.replicate_succ] at ih ⊢

theorem marker_unique {p q : List Bool} {i j : ℕ}
    (h : p ++ true :: zeros i = q ++ true :: zeros j) : i = j := by
  have hr := congrArg (fun l : List Bool => (l.reverse.takeWhile (!·)).length) h
  simpa only [List.reverse_append, List.reverse_cons, show ∀ k, (zeros k).reverse=zeros k
    from fun k => by simp [zeros], List.append_assoc, List.singleton_append, zeros_count_after] using hr

def specialIndex (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k => n ≤ (common k).length

def suffixWord (n k : ℕ) : List Bool :=
  (common k).drop ((common k).length-n)

theorem suffixWord_length {n k : ℕ} (h : k ∈ specialIndex n) :
    (suffixWord n k).length=n := by
  have hlen := (Finset.mem_filter.mp h).2
  simp [suffixWord]
  omega

theorem suffixWord_marker {n k : ℕ} (h : k ∈ specialIndex n) :
    ∃ p, suffixWord n k = p ++ true :: zeros k := by
  obtain ⟨p,hp⟩ := block_tail k
  have hs : true :: zeros k <:+ common k := ⟨zeros k ++ p,by
    simp only [common, hp, List.append_assoc]⟩
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hlen : (true :: zeros k).length ≤ (suffixWord n k).length := by
    rw [suffixWord_length h]
    simp [zeros]
    omega
  obtain ⟨p', hp'⟩ := List.suffix_of_suffix_length_le hs
    (show suffixWord n k <:+ common k from List.drop_suffix _ _) hlen
  exact ⟨p', hp'.symm⟩

theorem specials_count (n : ℕ) : (specials n).ncard = 1 + (specialIndex n).card := by
  classical
  let s : Set (List Bool) := {zeros n}
  let t : Set (List Bool) := suffixWord n '' (↑(specialIndex n) : Set ℕ)
  have hst : specials n = s ∪ t := by
    ext u
    constructor
    · intro hu
      have hlen : u.length = n := hu.1
      rcases split_last u with hu' | ⟨p,k,hu'⟩
      · exact Or.inl (by simpa only [s, Set.mem_singleton_iff, hlen] using hu')
      · have hs : u <:+ common k := by
          rw [hu']
          exact (special_criterion p k).mp (hu' ▸ hu.2)
        have hk : k ∈ specialIndex n := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlen ▸ hs.length_le⟩
          have h := congrArg List.length hu'
          simp [hlen, zeros] at h
          omega
        have hsu := List.suffix_of_suffix_length_le hs
          (show suffixWord n k <:+ common k from List.drop_suffix _ _)
          (by rw [suffixWord_length hk, hlen])
        exact Or.inr ⟨k,hk,(hsu.eq_of_length (by rw [hlen,suffixWord_length hk])).symm⟩
    · rintro (hs | ⟨k,hk,rfl⟩)
      · change u = zeros n at hs
        subst u
        exact ⟨zeros_len n,special_suffix (common_special n)
          ((block_zero_suffix n).trans (List.suffix_append _ _))⟩
      · exact ⟨suffixWord_length hk, special_suffix (common_special k) (List.drop_suffix _ _)⟩
  have hdis : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro u hu ⟨k,hk,rfl⟩
    change suffixWord n k = zeros n at hu
    obtain ⟨p,hp⟩ := suffixWord_marker hk
    exact zeros_no_true n (hu ▸ (hp.symm ▸ (by simp : true ∈ p ++ true :: zeros k)))
  have hcount : t.ncard = (specialIndex n).card := by
    change (suffixWord n '' (↑(specialIndex n) : Set ℕ)).ncard = _
    rw [Set.InjOn.ncard_image]
    · exact Set.ncard_coe_finset _
    · intro i hi j hj hij
      obtain ⟨p,hp⟩ := suffixWord_marker hi
      obtain ⟨q,hq⟩ := suffixWord_marker hj
      exact marker_unique (hp.symm.trans (hij.trans hq))
  rw [hst, Set.ncard_union_eq hdis (Set.finite_singleton _) ((specialIndex n).finite_toSet.image _),
    hcount]
  simp [s]

def formula (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), min (2^i) (n-i+1)

theorem formula_difference (n : ℕ) : formula (n+1) = formula n + 1 + (specialIndex n).card := by
  unfold formula
  rw [Finset.sum_range_succ (fun i => min (2^i) (n+1-i+1)) (n+1)]
  have hp : (0:ℕ) < 2^(n+1) := by positivity
  simp only [Nat.sub_self, Nat.zero_add, Nat.min_eq_right (show 1 ≤ (2:ℕ)^(n+1) by omega)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum (k : ℕ) (hk : k ∈ Finset.range n) :
      min (2 ^ (k+1)) (n+1-(k+1)+1) =
        min (2^(k+1)) (n-(k+1)+1) + if n ≤ (common k).length then 1 else 0 := by
    have hk' := Finset.mem_range.mp hk
    have h := block_length k
    simp only [common, List.length_append, zeros_len]
    split_ifs with h' <;> omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  have hc : (∑ k ∈ Finset.range n, if n ≤ (common k).length then 1 else 0) =
      (specialIndex n).card := by
    simp [specialIndex]
  rw [hc]
  simp
  have hp : (0:ℕ) < 2^n := by positivity
  omega

theorem complexity (n : ℕ) : OMA.S_oeis_a094913.A006697 n = formula n := by
  induction n with
  | zero =>
    have h : language 0 = {[]} := by
      ext l
      cases l <;> simp [language, factor]
    rw [occurrence_count, h]
    simp [formula]
  | succ n ih =>
    rw [occurrence_count, language_difference, specials_count, ← occurrence_count,
      ih, formula_difference]
    omega

abbrev Word := List Bool

def words : ℕ → List Word
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

@[simp] theorem mem_words (v : Word) (k : ℕ) : v ∈ words k ↔ v.length = k := by
  induction k generalizing v with
  | zero => simp [words]
  | succ k ih =>
    cases v with
    | nil => simp [words]
    | cons b v => cases b <;> simp [words, ih]

@[simp] theorem length_words (k : ℕ) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, pow_succ, Nat.mul_two]

theorem words_nodup (k : ℕ) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.nodup_append]
    exact ⟨ih.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), by
      intro x hx y hy hxy
      subst y
      simp at hx hy
      grind⟩

theorem snoc_inj (b : Bool) : Function.Injective (fun v : Word => v ++ [b]) := by
  intro v w h
  simpa using congrArg List.dropLast h

theorem words_balance (k : ℕ) :
    ((words (k+1)).map List.dropLast).Perm ((words (k+1)).map List.tail) := by
  let l := (words k).map (· ++ [false]) ++ (words k).map (· ++ [true])
  have hn : l.Nodup := by
    refine List.nodup_append.mpr ⟨(words_nodup k).map (snoc_inj _),
      (words_nodup k).map (snoc_inj _), ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, _, h⟩ := List.mem_map.mp hy
    have := congrArg List.getLast? h
    simp at this
  have hp : (words (k+1)).Perm l := by
    apply List.perm_ext_iff_of_nodup (words_nodup _) hn |>.mpr
    intro x
    constructor
    · intro hx
      have hl := (mem_words _ _).mp hx
      have hne : x ≠ [] := by rintro rfl; simp at hl
      have he := x.dropLast_concat_getLast hne
      have hm : x.dropLast ∈ words k := by simp [hl]
      cases hb : x.getLast hne <;> rw [hb] at he
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, he⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, he⟩)
    · simp only [l, List.mem_append, List.mem_map, mem_words]
      rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
  apply (hp.map List.dropLast).trans
  simp [l, words, List.map_map, Function.comp_def]

inductive Walk : Word → List Word → Word → Prop
  | nil (s) : Walk s [] s
  | step (e) {es t} : Walk e.tail es t → Walk e.dropLast (e :: es) t

theorem Walk.append {s m t p q} (h : Walk s p m) (g : Walk m q t) : Walk s (p++q) t := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

theorem Walk.cut {s t p q} (h : Walk s (p++q) t) :
    ∃ m, Walk s p m ∧ Walk m q t := by
  induction p generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons e p ih =>
    cases h with
    | step _ h =>
      obtain ⟨m, h₁, h₂⟩ := ih h
      exact ⟨m, .step _ h₁, h₂⟩

theorem Walk.balance {s p t} (h : Walk s p t) (v : Word) :
    (p.map List.dropLast).count v + (if t = v then 1 else 0) =
    (p.map List.tail).count v + (if s = v then 1 else 0) := by
  induction h with
  | nil => simp
  | step e _ ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

theorem Walk.rotateAt {s p v} (h : Walk s p s) (hv : v ∈ p.map List.dropLast) :
    ∃ q, Walk v q v ∧ q.Perm p := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨l, r, rfl⟩ := List.append_of_mem he
  obtain ⟨m, hl, hr⟩ := h.cut
  cases hr with
  | step _ hrest =>
    exact ⟨_, (Walk.step e hrest).append hl, List.perm_append_comm⟩

def Trail (k m : ℕ) : Prop := ∃ s p t r, Walk s p t ∧ p.length = m ∧
  (p ++ r).Perm (words (k+1)) ∧ words k ⊆ p.map List.dropLast

theorem remaining_balance {k s p t r} (h : Walk s p t)
    (hp : (p ++ r).Perm (words (k+1))) (ht : t ∉ r.map List.dropLast) : s = t := by
  have h₁ := ((hp.map List.dropLast).trans ((words_balance k).trans (hp.map List.tail).symm)).count_eq t
  have h₂ := h.balance t
  simp [List.count_eq_zero_of_not_mem ht] at h₁
  by_contra hn
  simp [hn] at h₂
  omega

theorem grow {k m} (h : Trail k m) (hm : m < 2^(k+1)) : Trail k (m+1) := by
  obtain ⟨s,p,t,r, hw, hl, hp, hc⟩ := h
  have hr : r ≠ [] := by
    intro h
    have := hp.length_eq
    simp [hl, h] at this
    omega
  have next : ∃ s' p' e, Walk s' p' e.dropLast ∧ p'.Perm p ∧ e ∈ r := by
    by_cases ht : t ∈ r.map List.dropLast
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, _, _, hw, .refl _, he⟩
    · obtain rfl := remaining_balance hw hp ht
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil r hr
      have hew := hp.subset (List.mem_append_right p he)
      have hd : e.dropLast ∈ words k := by
        have := (mem_words _ _).mp hew
        simp [this]
      obtain ⟨q, hq, hperm⟩ := hw.rotateAt (hc hd)
      exact ⟨_, _, _, hq, hperm, he⟩
  obtain ⟨s',q,e,hq,hperm,he⟩ := next
  obtain ⟨l, r', rfl⟩ := List.append_of_mem he
  refine ⟨s', q ++ [e], e.tail, l++r', hq.append (.step _ (.nil _)), by simp [hperm.length_eq, hl], ?_, ?_⟩
  · simp only [List.append_assoc, List.singleton_append]
    exact (hperm.append (List.perm_cons_append_cons e (.refl _))).trans hp
  · intro v hv
    rw [List.map_append]
    exact List.mem_append_left _ ((hperm.map List.dropLast).symm.subset (hc hv))

def Hamilton (k : ℕ) : Prop := ∃ s p, Walk s p s ∧ (p.map List.dropLast).Perm (words k) ∧
  p ⊆ words (k+1)

theorem trails {k} (h : Hamilton k) {m} (hlo : 2^k ≤ m) (hhi : m ≤ 2^(k+1)) : Trail k m := by
  induction m, hlo using Nat.le_induction with
  | base =>
    obtain ⟨s,p,hw,hp,hs⟩ := h
    have hn := (hp.nodup_iff.mpr (words_nodup _)).of_map
    have hsub := hn.subperm hs
    exact ⟨s,p,s,_,hw,by simpa using hp.length_eq,
      List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hsub), hp.symm.subset⟩
  | succ m _ ih => exact grow (ih (by omega)) (by omega)

theorem Walk.head_src {s p t} (h : Walk s p t) (z : Word) (hz : z.dropLast = t) :
    (p.headD z).dropLast = s := by cases h <;> simp_all

theorem Walk.lift {s p t} (hw : Walk s p t) {z : Word} (hz : z.dropLast = t)
    (hne : z ≠ []) (hn : ∀ e ∈ p, e ≠ []) :
    ∃ q, Walk (p.headD z) q z ∧ q.map List.dropLast = p ∧
      ∀ e ∈ q, ∃ v ∈ p, e.length = v.length + 1 := by
  induction hw with
  | nil => exact ⟨[], .nil _, rfl, by simp⟩
  | @step e es t h ih =>
    obtain ⟨q, hq, hm, hl⟩ := ih hz (fun v hv => hn _ (.tail _ hv))
    let d := es.headD z
    have hd : d.dropLast = e.tail := h.head_src z hz
    have hdne : d ≠ [] := by cases es <;> simp_all [d]
    let a := d.getLast hdne
    have he : e ≠ [] := hn _ (.head _)
    have ht : (e ++ [a]).tail = d := by
      rw [List.tail_append_of_ne_nil he, ← hd]
      exact d.dropLast_concat_getLast hdne
    refine ⟨(e++[a])::q, ?_, by simp [hm], ?_⟩
    · have hstep := Walk.step (e++[a]) (show Walk (e++[a]).tail q z by rw [ht]; exact hq)
      simpa using hstep
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, by simp⟩
      · obtain ⟨v,hv,hv'⟩ := hl x hx
        exact ⟨_, .tail _ hv, hv'⟩

theorem hamilton (k : ℕ) : Hamilton k := by
  induction k with
  | zero =>
    exact ⟨[], [[false]], .step [false] (.nil _), .refl _, by simp [words]⟩
  | succ k ih =>
    obtain ⟨s,p,t,r,hw,hl,hp,_⟩ := trails ih (m := 2^(k+1)) (by simp [pow_succ]) le_rfl
    have hr : r = [] := by
      have := hp.length_eq
      simp [hl] at this
      simpa using this
    subst r
    obtain rfl := remaining_balance hw hp (by simp)
    simp only [List.append_nil] at hp
    cases p with
    | nil => have : 0 < (2:ℕ)^(k+1) := by positivity
             simp at hl
             omega
    | cons e es =>
      have hd : e.dropLast = s := by cases hw; rfl
      have he (x) (hx : x ∈ e::es) : x.length = k+1 := (mem_words _ _).mp (hp.subset hx)
      have hn (x) (hx : x ∈ e::es) : x ≠ [] := by have := he x hx; rintro rfl; simp at this
      obtain ⟨q,hq,hm,hql⟩ := hw.lift hd (hn e (.head _)) hn
      refine ⟨e, q, hq, hm ▸ hp, ?_⟩
      intro x hx
      obtain ⟨v,hv,hh⟩ := hql x hx
      simp [hh, he _ hv]

def windows (k : ℕ) (u : Word) : List Word :=
  (List.range (u.length + 1 - k)).map (fun i => (u.drop i).take k)

theorem windows_cons (k : ℕ) (b : Bool) (u : Word) (h : k ≤ u.length + 1) :
    windows k (b::u) = (b::u).take k :: windows k u := by
  unfold windows
  rw [List.length_cons, show u.length + 1 + 1 - k = (u.length + 1 - k) + 1 by omega,
    List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem Walk.spell {s p t} (hw : Walk s p t) (k : ℕ) (ht : t.length = k)
    (hp : p ⊆ words (k+1)) :
    ∃ u : Word, u.length = k+p.length ∧ u.take k = s ∧ windows (k+1) u = p ∧
      windows k u = p.map List.dropLast ++ [t] := by
  induction hw with
  | nil s => exact ⟨s, by simp [ht], by simp [← ht], by simp [windows, ht],
      by subst k; simp [windows, show s.length + 1 - s.length = 1 by omega]⟩
  | @step e es t hw ih =>
    obtain ⟨u,hu,hv,he,hk⟩ := ih ht (fun _ hx => hp (.tail _ hx))
    have hl := (mem_words _ _).mp (hp (.head _))
    cases e with
    | nil => simp at hl
    | cons b v =>
      have htake : (b::u).take (k+1) = b::v := by simpa using congrArg (b::·) hv
      have hshort : (b::u).take k = (b::v).dropLast := by
        rw [List.dropLast_eq_take, hl, Nat.add_sub_cancel, ← htake, List.take_take, Nat.min_eq_left (by omega)]
      refine ⟨b::u, by simp [hu, Nat.add_assoc], hshort, ?_, ?_⟩
      · rw [windows_cons _ _ _ (by omega), htake, he]
      · rw [windows_cons _ _ _ (by omega), hshort, hk]
        rfl

theorem Walk.end_length {s p t} (hw : Walk s p t) {k} (hs : s.length = k)
    (hp : p ⊆ words (k+1)) : t.length = k := by
  induction hw with
  | nil => exact hs
  | step e _ ih =>
    apply ih _ (fun _ hx => hp (.tail _ hx))
    have hl := (mem_words _ _).mp (hp (.head _))
    simp [hl]

theorem good_word (k m : ℕ) (hlo : 2^k ≤ m+1) (hhi : m ≤ 2^(k+1)) :
    ∃ u : Word, u.length = k+m ∧ words k ⊆ windows k u ∧ (windows (k+1) u).Nodup := by
  obtain hh := hamilton k
  by_cases hm : 2^k ≤ m
  · obtain ⟨s,p,t,r,hw,hl,hp,hc⟩ := trails hh hm hhi
    have hs : p ⊆ words (k+1) := fun _ h => hp.subset (List.mem_append_left _ h)
    have hne : p ≠ [] := by
      have : 0 < (2:ℕ)^k := by positivity
      rintro rfl
      simp at hl
      omega
    have hstart : s.length = k := by
      cases p with
      | nil => contradiction
      | cons e es =>
        have he := (mem_words _ _).mp (hs (.head _))
        cases hw
        simp [he]
    obtain ⟨u,hu,_,he,hv⟩ := hw.spell k (hw.end_length hstart hs) hs
    refine ⟨u, by simpa [hl] using hu, ?_, ?_⟩
    · rw [hv]
      exact fun _ h => List.mem_append_left _ (hc h)
    · rw [he]
      exact (List.nodup_append.mp (hp.nodup_iff.mpr (words_nodup _))).1
  · obtain ⟨s,p,hw,hp,hs⟩ := hh
    have hl : p.length = 2^k := by simpa using hp.length_eq
    cases p with
    | nil => have : 0 < (2:ℕ)^k := by positivity
             simp at hl
             omega
    | cons e es =>
      have he := (mem_words _ _).mp (hs (.head _))
      have hd : e.dropLast = s := by cases hw; rfl
      have hs' : es ⊆ words (k+1) := fun _ h => hs (.tail _ h)
      have hw' : Walk e.tail es s := by cases hw; assumption
      obtain ⟨u,hu,_,hwins,hv⟩ := hw'.spell k (by simp [← hd, he]) hs'
      refine ⟨u, by simp at hl; omega, ?_, ?_⟩
      · intro v h
        have hv' := hp.symm.subset h
        simpa [hv, hd, or_comm] using hv'
      · rw [hwins]
        exact (List.nodup_cons.mp (hp.nodup_iff.mpr (words_nodup _)).of_map).2

theorem cutoff (n : ℕ) : ∃ k m : ℕ, n = k+m ∧ 2^k ≤ m+1 ∧ m ≤ 2^(k+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,m,rfl,hl,hh⟩ := ih
    by_cases h : m < 2^(k+1)
    · exact ⟨k,m+1,by omega,by omega,by omega⟩
    · exact ⟨k+1,m,by omega,by omega,by rw [pow_succ (n := k+1)]; omega⟩

theorem mem_windows (u v : Word) (j : ℕ) :
    v ∈ windows j u ↔ v.length = j ∧ v <:+: u := by
  simp only [windows, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by simp only [List.length_take, List.length_drop]; omega,
      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  · rintro ⟨rfl, p, q, rfl⟩
    exact ⟨p.length, by simp; omega, by simp [List.append_assoc]⟩

def countAt (u : Word) (j : ℕ) := (windows j u).toFinset.card

theorem countAt_le (u : Word) {j : ℕ} (hj : j ≤ u.length) :
    countAt u j ≤ min (2^j) (u.length-j+1) := by
  apply le_min
  · rw [← length_words, ← List.toFinset_card_of_nodup (words_nodup j)]
    apply Finset.card_le_card
    intro v hv
    exact List.mem_toFinset.mpr ((mem_words _ _).mpr ((mem_windows _ _ _).mp (List.mem_toFinset.mp hv)).1)
  · have h := (windows j u).toFinset_card_le
    simp only [windows, List.length_map, List.length_range] at h
    unfold countAt
    unfold windows
    omega

theorem countAt_good {u : Word} {k j : ℕ} (hj : j ≤ u.length)
    (hc : words k ⊆ windows k u) (hn : (windows (k+1) u).Nodup) :
    countAt u j = min (2^j) (u.length-j+1) := by
  apply le_antisymm (countAt_le _ hj)
  by_cases h : j ≤ k
  · apply le_trans (min_le_left _ _)
    rw [← length_words, ← List.toFinset_card_of_nodup (words_nodup j)]
    apply Finset.card_le_card
    intro v hv
    have hl := (mem_words _ _).mp (List.mem_toFinset.mp hv)
    let x := v ++ List.replicate (k-j) false
    have hx : x ∈ words k := by simp [x, hl]; omega
    have hi := ((mem_windows _ _ _).mp (hc hx)).2
    exact List.mem_toFinset.mpr ((mem_windows _ _ _).mpr ⟨hl, List.infix_append_left.trans hi⟩)
  · apply le_trans (min_le_right _ _)
    have hnd : (windows j u).Nodup := by
      apply List.nodup_range.map_on
      intro i hi t ht he
      apply List.inj_on_of_nodup_map hn
      · apply List.mem_range.mpr
        have := List.mem_range.mp hi
        omega
      · apply List.mem_range.mpr
        have := List.mem_range.mp ht
        omega
      · have he' := congrArg (List.take (k+1)) he
        simpa only [List.take_take, Nat.min_eq_left (show k+1 ≤ j by omega)] using he'
    rw [countAt, List.toFinset_card_of_nodup hnd]
    simp only [windows, List.length_map, List.length_range]
    omega

theorem total_count (u : Word) :
    Set.ncard {v : Word | v ≠ [] ∧ v <:+: u} =
    ∑ i ∈ Finset.range u.length, countAt u (i+1) := by
  let f := fun i => (windows (i+1) u).toFinset
  have hs : {v : Word | v ≠ [] ∧ v <:+: u} =
      ↑((Finset.range u.length).biUnion f) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, f, List.mem_toFinset,
      mem_windows, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn,hi⟩
      have hp : 0 < v.length := List.length_pos_iff.mpr hn
      have := hi.length_le
      exact ⟨v.length-1,by omega,by omega,hi⟩
    · rintro ⟨i,_,hl,hi⟩
      exact ⟨by rintro rfl; simp at hl,hi⟩
  rw [hs, Set.ncard_coe_finset, Finset.card_biUnion]
  · rfl
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    have h₁ := ((mem_windows _ _ _).mp (List.mem_toFinset.mp hi)).1
    have h₂ := ((mem_windows _ _ _).mp (List.mem_toFinset.mp hj)).1
    omega

def bound (n : ℕ) := ∑ i ∈ Finset.range n, min (2^(i+1)) (n-(i+1)+1)

theorem maximum_count (n : ℕ) : OMA.S_oeis_a094913.a n = bound n := by
  classical
  unfold OMA.S_oeis_a094913.a
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [total_count, List.length_ofFn]
    apply Finset.sum_le_sum
    intro j hj
    have h := Finset.mem_range.mp hj
    simpa using countAt_le (List.ofFn v) (j := j+1) (by simp; omega)
  · obtain ⟨k,m,hm,hlo,hhi⟩ := cutoff n
    obtain ⟨u,hu,hc,hn⟩ := good_word k m hlo hhi
    have hul : u.length = n := hu.trans hm.symm
    rw [← hul]
    let v : Fin u.length → Bool := fun i => u[i]
    apply le_trans _ (Finset.le_sup (f := fun w => Set.ncard {x : Word | x ≠ [] ∧ x <:+: List.ofFn w})
      (Finset.mem_univ v))
    rw [show List.ofFn v = u from List.ofFn_getElem, total_count]
    apply Finset.sum_le_sum
    intro i hi
    have := Finset.mem_range.mp hi
    exact (countAt_good (j := i+1) (by omega) hc hn).ge

end OMAa094913

theorem OMA.solution : type_of% @OMA.S_oeis_a094913.main := by
  intro n
  rw [OMAa094913.complexity, OMAa094913.maximum_count]
  unfold OMAa094913.formula OMAa094913.bound
  rw [Finset.sum_range_succ']
  simp
