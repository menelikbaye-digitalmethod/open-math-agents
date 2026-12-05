import OMAStatements.S_oeis_a086853
import Mathlib

/-!
# Permutations with precisely two rising or falling successions (OEIS A086853)

This formalizes Mathar's June 2013 recurrence for the registered permutation count.
Riordan's 1965 paper treats the full distribution of successions. Kotěšovec's
shorter August 2013 recurrence appears in both A086853 and A000349. The proof
below counts marked adjacent pairs by oriented contiguous blocks, derives the
distribution recurrence by formal series, and eliminates its auxiliary coefficients.

https://oeis.org/A086853 · https://oeis.org/A000349 · https://doi.org/10.1214/aoms/1177700181
-/

namespace SuccessionBlocks
open Finset OMA.S_oeis_a086853

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Edge (n : ℕ) := Fin (n-1)

def good {n} (σ : Perm n) : Finset (Edge n) := univ.filter fun i =>
  Int.natAbs (((σ ⟨i.val+1,by omega⟩).val : ℤ) - ((σ ⟨i.val,by omega⟩).val : ℤ))=1

def realizers {n} (M : Finset (Edge n)) := (univ : Finset (Perm n)).filter fun σ => M ⊆ good σ

theorem marked_transform {R : Type*} [CommSemiring R] (n : ℕ) (u : R) :
    ∑ σ : Perm n, (1+u)^successions σ =
    ∑ M : Finset (Edge n), ((realizers M).card : R) * u^M.card := by
  classical
  have expand (σ : Perm n) : (1+u)^successions σ =
      ∑ M : Finset (Edge n), if M ⊆ good σ then u^M.card else 0 := by
    rw [←sum_filter]
    have ep : univ.filter (fun M : Finset (Edge n) => M ⊆ good σ) = (good σ).powerset := by
      ext; simp
    rw [ep]
    simpa [successions,good] using prod_one_add (f:=fun _ => u) (good σ)
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro M hM
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem at_two (n : ℕ) :
    (∑ σ : Perm n, (Polynomial.X : Polynomial ℤ) ^ successions σ).coeff 2 = a n := by
  classical
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, a]
  simp [eq_comm]

end SuccessionBlocks

namespace SuccessionBlocks

theorem unit_displacement {a b : ℤ} (h : (b-a).natAbs = 1) :
    b=a+1 ∨ b=a-1 := by omega

/-- An injective integral walk with unit steps along a block has a single orientation. -/
theorem rigid_interval (k : ℕ) (f : ℕ → ℤ)
    (hinj : ∀ i<k, ∀ j<k, f i=f j → i=j)
    (hstep : ∀ i, i+1<k → (f (i+1)-f i).natAbs=1) :
    (∀ i<k, f i = f 0+i) ∨ (1<k ∧ ∀ i<k, f i = f 0-i) := by
  by_cases hk : 1<k
  · have inc (i : ℕ) (hi : i+1<k) : f (i+1)-f i = f 1-f 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have ih' := ih (by omega)
        have h1 := unit_displacement (hstep i (by omega))
        have h2 := unit_displacement (hstep (i+1) hi)
        have h3 : f (i+1+1) ≠ f i := fun e => by
          have := hinj (i+1+1) hi i (by omega) e
          omega
        change f (i+1+1)-f (i+1)=f 1-f 0
        omega
    rcases unit_displacement (hstep 0 hk) with ha|ha
    all_goals simp only [zero_add] at ha
    · left
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have := inc i hi
        have := ih (by omega)
        push_cast
        omega
    · right
      refine ⟨hk,?_⟩
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have := inc i hi
        have := ih (by omega)
        push_cast
        omega
  · left
    intro i hi
    obtain rfl : i=0 := by omega
    simp

end SuccessionBlocks

namespace SuccessionBlocks
open Finset
def cutsEquiv (n : ℕ) : Composition n ≃ Finset (Edge n) :=
  (compositionEquiv n).trans (compositionAsSetEquiv n)

def inner (n : ℕ) (j : Edge n) : Fin (n+1) := ⟨j.val+1,by omega⟩

theorem mem_cuts {n : ℕ} (c : Composition n) (j : Edge n) :
    j ∈ cutsEquiv n c ↔ inner n j ∈ c.boundaries := by
  simp [cutsEquiv,compositionEquiv,compositionAsSetEquiv,inner,add_comm, Composition.toCompositionAsSet]

def marksEquiv (n : ℕ) : Composition n ≃ Finset (Edge n) :=
  (cutsEquiv n).trans ⟨fun M => Mᶜ, fun M => Mᶜ,compl_compl,compl_compl⟩

theorem card_marks {n : ℕ} (c : Composition n) : (marksEquiv n c).card=n-c.length := by
  classical
  change (cutsEquiv n c)ᶜ.card = _
  rw [card_compl,Fintype.card_fin]
  by_cases hn : n=0
  · subst n; simp
  · let f : Edge n ↪ Fin (n+1) := ⟨inner n, fun a b e => Fin.ext (by
          have := congrArg Fin.val e; dsimp [inner] at this; omega)⟩
    have em : (cutsEquiv n c).map f = (c.boundaries.erase 0).erase (Fin.last n) := by
      ext t
      simp only [mem_map, mem_erase]
      constructor
      · rintro ⟨j,hj,rfl⟩
        have hj' := (mem_cuts c j).mp hj
        refine ⟨?_,?_,hj'⟩
        · intro e
          have he : j.val+1=n := congrArg Fin.val e
          omega
        · intro e
          have he : j.val+1=0 := congrArg Fin.val e
          omega
      · rintro ⟨hl,hz,hm⟩
        have hz' : (t:ℕ) ≠ 0 := fun h => hz (Fin.ext h)
        have hl' : (t:ℕ) ≠ n := fun h => hl (Fin.ext h)
        let j : Edge n := ⟨t.val-1,by omega⟩
        have ej : f j=t := Fin.ext (by change (t.val-1)+1=t.val; omega)
        exact ⟨j,(mem_cuts c j).mpr (show f j ∈ c.boundaries from ej.symm ▸ hm),ej⟩
    have hz : (0 : Fin (n+1))∈c.boundaries := c.toCompositionAsSet.zero_mem
    have hl : Fin.last n ∈c.boundaries.erase 0 := mem_erase.mpr
      ⟨fun he => hn (congrArg Fin.val he), c.toCompositionAsSet.getLast_mem⟩
    have e := congrArg Finset.card em
    simp only [card_map,card_erase_of_mem hl,card_erase_of_mem hz,c.card_boundaries_eq_succ_length] at e
    have hlen := c.length_le
    have hp : 0 < c.length := by
      by_contra! h
      have ee := c.sizeUpTo_ofLength_le 0 h
      simp at ee; omega
    omega

end SuccessionBlocks

namespace SuccessionBlocks
open Finset

def EdgesIn {n : ℕ} (c : Composition n) (σ : Perm n) : Prop :=
  ∀ (i : Fin c.length) (j : ℕ) (hj : j+1<c.blocksFun i),
    (((σ (c.embedding i ⟨j+1,hj⟩)).val : ℤ) -
     ((σ (c.embedding i ⟨j,by omega⟩)).val : ℤ)).natAbs = 1

private theorem no_cut_between {n : ℕ} (c : Composition n) (i : Fin c.length)
    {j : Edge n} (ha : c.sizeUpTo i ≤ j.val)
    (hb : j.val+1 < c.sizeUpTo (i.val+1)) : j ∈ marksEquiv n c := by
  change j ∈ (cutsEquiv n c)ᶜ
  rw [mem_compl,mem_cuts]
  rintro hj
  obtain ⟨v,-,hv⟩ := mem_map.mp hj
  have hv' : c.sizeUpTo v.val=j.val+1 := congrArg Fin.val hv
  rcases le_or_gt v.val i.val with hi|hi
  · have := c.monotone_sizeUpTo hi; omega
  · have hm : c.sizeUpTo (i.val+1) ≤ c.sizeUpTo v.val := c.monotone_sizeUpTo (Nat.succ_le_of_lt hi)
    omega

private theorem cut_at_start {n : ℕ} (c : Composition n) (i : Fin c.length)
    {j : Edge n} (h : j.val+1 = c.sizeUpTo i) : j ∉ marksEquiv n c := by
  change j ∉ (cutsEquiv n c)ᶜ
  simp only [mem_compl,not_not,mem_cuts]
  exact mem_map.mpr ⟨i.castSucc,mem_univ _,Fin.ext h.symm⟩

theorem marks_realized_iff {n : ℕ} (c : Composition n) (σ : Perm n) :
    marksEquiv n c ⊆ good σ ↔ EdgesIn c σ := by
  constructor
  · intro h i j hj
    let l := c.sizeUpTo i
    have bound : l+c.blocksFun i ≤ n := by
      dsimp [l]; rw [←c.sizeUpTo_succ']; exact c.sizeUpTo_le _
    let e : Edge n := ⟨l+j,by omega⟩
    have hm := no_cut_between c i (j:=e) (by dsimp [e,l]; omega)
      (by rw [c.sizeUpTo_succ']; dsimp [e,l]; omega)
    exact (mem_filter.mp (h hm)).2
  · intro h e he
    let y : Fin n := ⟨e.val+1,by omega⟩
    let i := c.index y
    have low : c.sizeUpTo i ≤ e.val+1 := c.sizeUpTo_index_le y
    have neq : e.val+1≠c.sizeUpTo i := fun eq => cut_at_start c i eq he
    let j := e.val-c.sizeUpTo i
    have ej : c.sizeUpTo i+j=e.val := by dsimp [j];omega
    have high : e.val+1 < c.sizeUpTo (i.val+1) := c.lt_sizeUpTo_index_succ y
    rw [c.sizeUpTo_succ'] at high
    have hj : j+1<c.blocksFun i := by omega
    have hp := h i j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have e0 : c.embedding i ⟨j,by omega⟩ = (⟨e.val,by omega⟩ : Fin n) := Fin.ext ej
    have e1 : c.embedding i ⟨j+1,hj⟩ = (⟨e.val+1,by omega⟩ : Fin n) :=
      Fin.ext (show c.sizeUpTo i+(j+1)=e.val+1 by omega)
    simpa only [e0,e1] using hp

end SuccessionBlocks

namespace SuccessionBlocks
open Finset OMA.S_oeis_a086853 Polynomial

def longCount {n : ℕ} (c : Composition n) : ℕ :=
  (univ.filter (fun i : Fin c.length => 1<c.blocksFun i)).card

noncomputable def blockPerms {n : ℕ} (c : Composition n) : Finset (Perm n) := by
  classical exact univ.filter (EdgesIn c)

theorem marked_as_compositions {R : Type*} [CommSemiring R] (n : ℕ) (u : R) :
    ∑ σ : Perm n, (1+u)^successions σ =
    ∑ c : Composition n, ((blockPerms c).card : R) * u^(n-c.length) := by
  classical
  rw [marked_transform]
  symm
  apply Fintype.sum_equiv (marksEquiv n)
  intro c
  have he : realizers (marksEquiv n c) = blockPerms c := by
    ext σ
    simp only [realizers,blockPerms,mem_filter,mem_univ,true_and,marks_realized_iff]
  rw [he,card_marks]

/-- The sole fixed-composition count needed from a layout argument. -/
def BlockCount : Prop := ∀ {n : ℕ} (c : Composition n),
  (blockPerms c).card = c.length.factorial * 2^(longCount c)

theorem block_formula {R : Type*} [CommSemiring R] (h : BlockCount) (n : ℕ) (u : R) :
    ∑ σ : Perm n, (1+u)^successions σ =
    ∑ c : Composition n, ((c.length.factorial * 2^(longCount c) : ℕ) : R) * u^(n-c.length) := by
  rw [marked_as_compositions]; apply sum_congr rfl; intro c _; rw [h c]

theorem source_of_blocks (h : BlockCount) (n : ℕ) : a n =
    (∑ c : Composition n, ((c.length.factorial * 2^(longCount c) : ℕ) : ℤ[X]) *
       (X-1)^(n-c.length)).coeff 2 := by
  have e := block_formula h n ((X:ℤ[X])-1)
  rw [show (1:ℤ[X])+(X-1)=X by ring] at e
  rw [←e,at_two]
end SuccessionBlocks

namespace SuccessionBlocks
open Finset

/-- The rank permutation of an injectively labelled tuple. -/
noncomputable def rankOrder {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α) :
    Equiv.Perm (Fin k) := (Tuple.sort f).symm

theorem rankOrder_lt_iff {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) (i j : Fin k) :
    rankOrder f i < rankOrder f j ↔ f i < f j := by
  have h := (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  simpa [rankOrder] using (h.lt_iff_lt (a:=(Tuple.sort f).symm i) (b:=(Tuple.sort f).symm j)).symm

theorem perm_ext_by_lt {k : ℕ} (p q : Perm k) (h : ∀ x y, p x < p y ↔ q x < q y) : p=q := by
  have mo : Monotone (p.symm.trans q) := by
    apply monotone_iff_forall_lt.mpr
    intro x y hxy
    exact ((h (p.symm x) (p.symm y)).mp (by simpa)).le
  have he := (Equiv.Perm.monotone_iff (p.symm.trans q)).mp mo
  exact Equiv.ext fun i => by simpa using (Equiv.congr_fun he (p i)).symm

abbrev Large {n : ℕ} (c : Composition n) := {i : Fin c.length // 1<c.blocksFun i}
abbrev Flips {n : ℕ} (c : Composition n) := Large c → Bool
abbrev Layout {n : ℕ} (c : Composition n) := Perm c.length × Flips c

theorem card_layout {n : ℕ} (c : Composition n) :
    Fintype.card (Layout c)=c.length.factorial * 2^longCount c := by
  classical
  simp [Layout,Perm,Flips,Large,longCount,Fintype.card_subtype,Fintype.card_perm]

def reversed {n} {c : Composition n} (v : Flips c) (i : Fin c.length) : Bool :=
  if h : 1<c.blocksFun i then v ⟨i,h⟩ else false

def orient {k : ℕ} (v : Bool) (j : Fin k) : Fin k := if v then Fin.rev j else j

private theorem orient_inj {k : ℕ} (v : Bool) : Function.Injective (orient (k:=k) v) := by
  cases v <;> simp [orient,Function.Injective]

/-- A packed integer comparison key for a position. The block rank is the high digit. -/
def key {n} {c : Composition n} (l : Layout c) (x : Fin n) : ℕ :=
  (l.1 (c.index x)).val*(n+1) + (orient (reversed l.2 (c.index x)) (c.invEmbedding x)).val

theorem key_on_block {n} {c : Composition n} (l : Layout c) (i : Fin c.length)
    (j : Fin (c.blocksFun i)) :
    key l (c.embedding i j) = (l.1 i).val*(n+1) + (orient (reversed l.2 i) j).val := by
  simp only [key,c.index_embedding,orient]
  split <;> simp_all [Fin.rev]

theorem key_inj {n} {c : Composition n} (l : Layout c) : Function.Injective (key l) := by
  intro x y he
  obtain ⟨⟨i,a⟩,rfl⟩ := c.blocksFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := c.blocksFinEquiv.surjective y
  change key l (c.embedding i a) = key l (c.embedding j b) at he
  rw [key_on_block,key_on_block] at he
  have hb (i : Fin c.length) (x : Fin (c.blocksFun i)) :
      (orient (reversed l.2 i) x).val < n+1 := by
    have := (orient (reversed l.2 i) x).isLt
    have := c.blocksFun_le i
    omega
  have hi := congrArg (·/(n+1)) he
  rw [Nat.mul_comm _ (n+1), Nat.mul_comm _ (n+1), Nat.mul_add_div (Nat.succ_pos n),
    Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (hb i a), Nat.div_eq_of_lt (hb j b)] at hi
  simp only [Nat.add_zero] at hi
  have eij : i=j := l.1.injective (Fin.ext hi)
  subst j
  have e := orient_inj (reversed l.2 i) (Fin.ext (Nat.add_left_cancel he))
  subst b
  rfl

noncomputable def decode {n} {c : Composition n} (l : Layout c) : Perm n := rankOrder (key l)

end SuccessionBlocks

namespace SuccessionBlocks

theorem rankOrder_adj {k : ℕ} {f : Fin k → ℕ} (hf : Function.Injective f) {x y : Fin k}
    (h : f y = f x+1) : (rankOrder f y).val=(rankOrder f x).val+1 := by
  have hh : (rankOrder f x).val < (rankOrder f y).val :=
    (rankOrder_lt_iff hf x y).mpr (by omega)
  by_contra! bad
  let middle : Fin k := ⟨(rankOrder f x).val+1,by have := (rankOrder f y).isLt; omega⟩
  obtain ⟨a,ha⟩ := (rankOrder f).surjective middle
  have lx := (rankOrder_lt_iff hf x a).mp (by rw [ha]; exact Nat.lt_succ_self _)
  have uy := (rankOrder_lt_iff hf a y).mp (by rw [ha]; change (rankOrder f x).val+1 < _; omega)
  omega

theorem decode_edges {n} {c : Composition n} (l : Layout c) : EdgesIn c (decode l) := by
  intro i j hj
  let a : Fin (c.blocksFun i) := ⟨j,by omega⟩
  let b : Fin (c.blocksFun i) := ⟨j+1,hj⟩
  change (((rankOrder (key l) (c.embedding i b)).val : ℤ) -
      ((rankOrder (key l) (c.embedding i a)).val : ℤ)).natAbs=1
  by_cases hd : reversed l.2 i = true
  · have he : key l (c.embedding i a) = key l (c.embedding i b)+1 := by
      simp only [key_on_block,orient,hd,if_true,Fin.val_rev, a, b]
      omega
    have := rankOrder_adj (key_inj l) he
    omega
  · have he : key l (c.embedding i b) = key l (c.embedding i a)+1 := by
      simp [key_on_block,orient,hd,a,b,Nat.add_assoc]
    have := rankOrder_adj (key_inj l) he
    omega

theorem key_blocks_lt {n} {c : Composition n} (l : Layout c) {i j : Fin c.length}
    (h : l.1 i < l.1 j) (a : Fin (c.blocksFun i)) (b : Fin (c.blocksFun j)) :
    key l (c.embedding i a) < key l (c.embedding j b) := by
  rw [key_on_block,key_on_block]
  have hb := (orient (reversed l.2 i) a).isLt
  have hn := c.blocksFun_le i
  have hi := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hi
  omega

theorem decode_blocks_lt {n} {c : Composition n} (l : Layout c) {i j : Fin c.length} (hd:i≠j)
    (a : Fin (c.blocksFun i)) (b : Fin (c.blocksFun j)) :
    decode l (c.embedding i a) < decode l (c.embedding j b) ↔ l.1 i < l.1 j := by
  rw [decode,rankOrder_lt_iff (key_inj l)]
  constructor
  · intro hh
    rcases lt_or_gt_of_ne (l.1.injective.ne hd) with h|h
    · exact h
    · exact False.elim ((key_blocks_lt l h b a).not_gt hh)
  · intro h; exact key_blocks_lt l h a b

theorem decode_orientation {n} {c : Composition n} (l : Layout c) (i : Large c) :
    decode l (c.embedding i.1 ⟨1,i.2⟩) < decode l (c.embedding i.1 ⟨0,by omega⟩) ↔ l.2 i := by
  rw [decode,rankOrder_lt_iff (key_inj l),key_on_block,key_on_block]
  simp only [Nat.add_lt_add_iff_left,reversed,dif_pos i.2]
  cases he : l.2 i <;> simp [orient,Fin.rev]
  omega

theorem decode_inj {n} {c : Composition n} : Function.Injective (decode (c:=c)) := by
  intro p q he
  apply Prod.ext
  · apply perm_ext_by_lt
    intro i j
    by_cases hi : i=j
    · simp [hi]
    have ha : 0<c.blocksFun i := c.one_le_blocksFun i
    have hb : 0<c.blocksFun j := c.one_le_blocksFun j
    rw [←decode_blocks_lt p hi ⟨0,ha⟩ ⟨0,hb⟩,he,decode_blocks_lt]
    exact hi
  · funext i
    have hh := (decode_orientation p i).symm
    rw [he,decode_orientation] at hh
    exact Bool.eq_iff_iff.mpr hh

end SuccessionBlocks

namespace SuccessionBlocks

theorem orient_invol {k : ℕ} (v : Bool) (a : Fin k) : orient v (orient v a) = a := by
  cases v <;> simp [orient]

/-- The lower endpoint and canonical orientation of every contiguous block in an actual word. -/
theorem describe_block {n : ℕ} {c : Composition n} {σ : Perm n} (h : EdgesIn c σ)
    (i : Fin c.length) : ∃ (b : ℕ) (d : Bool), (d=true → 1<c.blocksFun i) ∧
    ∀ j : Fin (c.blocksFun i), (σ (c.embedding i j)).val = b+(orient d j).val := by
  let k := c.blocksFun i
  have hk : 0<k := c.one_le_blocksFun i
  let f : ℕ → ℤ := fun j => if h : j<k then ((σ (c.embedding i ⟨j,h⟩)).val : ℤ) else 0
  have ff (j : ℕ) (hj : j<k) : f j = (σ (c.embedding i ⟨j,hj⟩)).val := by simp [f,hj]
  have inj : ∀ x<k, ∀ y<k, f x=f y → x=y := by
    intro x hx y hy e
    rw [ff x hx,ff y hy] at e
    exact congrArg Fin.val ((c.embedding i).injective (σ.injective (Fin.ext (Int.ofNat_inj.mp e))))
  have steps : ∀ j, j+1<k → (f (j+1)-f j).natAbs=1 := by
    intro j hj; rw [ff _ hj,ff _ (by omega)]; exact h i j hj
  rcases rigid_interval k f inj steps with pos|⟨hl,neg⟩
  · refine ⟨(σ (c.embedding i ⟨0,hk⟩)).val,false,by simp,?_⟩
    intro j
    have e := pos j.val j.2
    rw [ff _ j.2,ff _ hk] at e
    exact_mod_cast e
  · let a : Fin k := ⟨k-1,by omega⟩
    refine ⟨(σ (c.embedding i a)).val,true,fun _ => hl,?_⟩
    intro j
    have e := neg j.val j.2
    have last := neg a.val a.2
    rw [ff _ j.2,ff _ hk] at e
    rw [ff _ a.2,ff _ hk] at last
    simp only [orient,if_true,Fin.val_rev]
    change ((σ (c.embedding i a)).val : ℤ) =
      ((σ (c.embedding i ⟨0,hk⟩)).val : ℤ)-(a.val:ℤ) at last
    change ((σ (c.embedding i j)).val : ℤ) =
      ((σ (c.embedding i ⟨0,hk⟩)).val : ℤ)-(j.val:ℤ) at e
    change (σ (c.embedding i j)).val = (σ (c.embedding i a)).val + (k-(j.val+1))
    have jj : j.val<k := j.isLt
    have ha : a.val=k-1 := rfl
    omega

end SuccessionBlocks

namespace SuccessionBlocks
open Finset

private theorem blocks_apart {n} {c : Composition n} {σ : Perm n}
    {b : Fin c.length → ℕ} {d : Fin c.length → Bool}
    (val : ∀ i (j : Fin (c.blocksFun i)), (σ (c.embedding i j)).val = b i + (orient (d i) j).val)
    {i j : Fin c.length} (hd : i≠j) (h : b i ≤ b j) : b i+c.blocksFun i ≤ b j := by
  by_contra! fail
  let u : Fin (c.blocksFun i) := ⟨b j-b i, by omega⟩
  let v : Fin (c.blocksFun j) := ⟨0,c.one_le_blocksFun j⟩
  have eq : σ (c.embedding i (orient (d i) u)) = σ (c.embedding j (orient (d j) v)) := by
    apply Fin.ext
    simp only [val,orient_invol]
    change b i+(b j-b i)=b j+0
    omega
  have ee := congrArg c.index (σ.injective eq)
  exact hd (by simpa only [c.index_embedding] using ee)

theorem decode_surj {n} (c : Composition n) (σ : Perm n) (h : EdgesIn c σ) :
    ∃ l : Layout c, decode l = σ := by
  classical
  choose b d hv val using describe_block h
  have binj : Function.Injective b := by
    intro i j eq
    by_contra ne
    have := blocks_apart val ne eq.le
    have := c.one_le_blocksFun i
    omega
  let l : Layout c := (rankOrder b, fun i => d i.1)
  have dr (i : Fin c.length) : reversed l.2 i = d i := by
    by_cases hi : 1<c.blocksFun i
    · simp [reversed,l,hi]
    · simp [reversed,hi]; cases e : d i with
      | false => rfl
      | true => exact (hi (hv i e)).elim
  refine ⟨l,perm_ext_by_lt _ _ ?_⟩
  intro x y
  obtain ⟨⟨i,a⟩,rfl⟩ := c.blocksFinEquiv.surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := c.blocksFinEquiv.surjective y
  change decode l (c.embedding i a) < decode l (c.embedding j v) ↔
    σ (c.embedding i a) < σ (c.embedding j v)
  by_cases same : i=j
  · subst j
    rw [decode,rankOrder_lt_iff (key_inj l),key_on_block,key_on_block,dr]
    change _ ↔ (σ (c.embedding i a)).val < (σ (c.embedding i v)).val
    simp only [val,Nat.add_lt_add_iff_left]
  · rw [decode_blocks_lt l same]
    change rankOrder b i < rankOrder b j ↔ (σ (c.embedding i a)).val < (σ (c.embedding j v)).val
    rw [rankOrder_lt_iff binj,val,val]
    rcases lt_or_gt_of_ne (binj.ne same) with lt|gt
    · have := blocks_apart val same lt.le
      have := (orient (d i) a).isLt
      omega
    · have := blocks_apart val (Ne.symm same) gt.le
      have := (orient (d j) v).isLt
      omega

theorem blockCount : BlockCount := by
  intro n c
  classical
  let f : Layout c → ↥(blockPerms c) := fun l => ⟨decode l,mem_filter.mpr ⟨mem_univ _,decode_edges l⟩⟩
  have inj : Function.Injective f := fun i j e => decode_inj (congrArg Subtype.val e)
  have surj : Function.Surjective f := by
    intro σ
    obtain ⟨l,hl⟩ := decode_surj c σ.1 (mem_filter.mp σ.2).2
    exact ⟨l,Subtype.ext hl⟩
  simpa only [Fintype.card_coe,card_layout] using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm


end SuccessionBlocks

namespace SuccElim

private def L (a : ℕ → ℤ) (k : ℕ) :=
  (k+5 : ℤ) * a (k+3) - (k+2 : ℤ) * a (k+2) + (1-(k:ℤ))*a (k+1) + (k+1:ℤ)*a k
private def M (a : ℕ → ℤ) (k : ℕ) :=
  -a (k+3) + ((k:ℤ)-1)*a (k+2) + (2*(k:ℤ)-3)*a (k+1) - 3*(k+1:ℤ)*a k
private def N (a : ℕ → ℤ) (k : ℕ) :=
  3*a (k+2) + (3-(k:ℤ))*a (k+1) + 3*(k+1:ℤ)*a k
private def invariant (a b c : ℕ → ℤ) (k : ℕ) : Prop :=
    b k = (-(k : ℤ) - 1) * a k + (1) * a (k + 1) + (-(k : ℤ) - 3) * a (k + 2) + (1) * a (k + 3) ∧
    c k = (-2 * (k : ℤ)) * a (k + 1) + ((k : ℤ) ^ 2 + 2 * (k : ℤ) - 1) * a (k + 2) + (1 - (k : ℤ)) * a (k + 3) ∧
    b (k + 1) = ((k : ℤ) + 1) * a k + (-2 * (k : ℤ) - 1) * a (k + 1) + (-(k : ℤ) - 1) * a (k + 2) + (1) * a (k + 3) ∧
    c (k + 1) = (-(k : ℤ) * ((k : ℤ) + 1)) * a k + ((k : ℤ) * ((k : ℤ) - 1)) * a (k + 1) + ((k : ℤ) ^ 2 - 2) * a (k + 2) + (2 - (k : ℤ)) * a (k + 3) ∧
    b (k + 2) = ((k : ℤ) + 1) * a k + (3) * a (k + 1) + (-3 * (k : ℤ) - 5) * a (k + 2) + (3) * a (k + 3) ∧
    c (k + 2) = (-((k : ℤ) - 1) * ((k : ℤ) + 1)) * a k + (-5 * (k : ℤ) - 1) * a (k + 1) + (2 * ((k : ℤ) ^ 2 + (k : ℤ) - 1)) * a (k + 2) + (-2 * ((k : ℤ) - 2)) * a (k + 3) ∧
    b (k + 3) = (3 * ((k : ℤ) + 1)) * a k + (5 - 2 * (k : ℤ)) * a (k + 1) + (-3 * ((k : ℤ) + 1)) * a (k + 2) + (7) * a (k + 3) ∧
    c (k + 3) = (-2 * ((k : ℤ) - 1) * ((k : ℤ) + 1)) * a k + ((k : ℤ) ^ 2 - 6 * (k : ℤ) + 2) * a (k + 1) + (2 * (k : ℤ) ^ 2 - 3 * (k : ℤ) - 10) * a (k + 2) + (-2 * ((k : ℤ) - 6)) * a (k + 3)
private theorem maintains (a b c : ℕ → ℤ)
    (ha : ∀ k, a (k+4) = L a k)
    (hb : ∀ k, b (k+4) = L b k + 2 * M a k)
    (hc : ∀ k, c (k+4) = L c k + M b k + 2 * N a k)
    (start : invariant a b c 0) (k : ℕ) : invariant a b c k := by
  induction k with
  | zero => exact start
  | succ k ih =>
    obtain ⟨b0,c0,b1,c1,b2,c2,b3,c3⟩ := ih
    unfold invariant
    simp only [Nat.cast_succ]
    have a4 := ha k
    have b4 := hb k
    have c4 := hc k
    simp only [L,M,N] at a4 b4 c4
    repeat' constructor
    all_goals simp only [Nat.add_assoc,Nat.reduceAdd,b4,c4,b3,c3,b2,c2,b1,c1,b0,c0,a4]
    all_goals ring

private theorem annihilate (a b c : ℕ → ℤ) (ha : ∀ k, a (k+4) = L a k)
    (hi : ∀ k, invariant a b c k) (k : ℕ) :
      (-514 * (k : ℤ) - 619) * c (k + 6) +
      (2 * (257 * (k : ℤ) ^ 2 + 2129 * (k : ℤ) + 2437)) * c (k + 5) +
      (-555 * (k : ℤ) ^ 2 - 4177 * (k : ℤ) - 6752) * c (k + 4) +
      (-16 * (17 * (k : ℤ) ^ 2 + 131 * (k : ℤ) + 249)) * c (k + 3) +
      (354 * (k : ℤ) ^ 2 + 4776 * (k : ℤ) + 13613) * c (k + 2) +
      (-2 * (121 * (k : ℤ) ^ 2 + 407 * (k : ℤ) - 513)) * c (k + 1) +
      (3 * ((k : ℤ) + 2) * (67 * (k : ℤ) + 287)) * c k = 0 := by
  have row (j : ℕ) := (hi j).2.1
  have c0 := row (k)
  have c1 := row ((k + 1))
  have c2 := row ((k + 2))
  have c3 := row ((k + 3))
  have c4 := row ((k + 4))
  have c5 := row ((k + 5))
  have c6 := row ((k + 6))
  have a4 := ha (k)
  have a5 := ha ((k + 1))
  have a6 := ha ((k + 2))
  have a7 := ha ((k + 3))
  have a8 := ha ((k + 4))
  have a9 := ha ((k + 5))
  simp only [L] at a4 a5 a6 a7 a8 a9
  simp only [c0,c1,c2,c3,c4,c5,c6]
  simp only [Nat.add_assoc, Nat.reduceAdd,a9,a8,a7,a6,a5,a4,Nat.cast_add,Nat.cast_ofNat]
  ring
end SuccElim

namespace SuccElim
open Polynomial
/-- The distribution recurrence from Riordan's formula, with the first valid index written k+4. -/
def Riordan (S : ℕ → ℤ[X]) := ∀ k : ℕ,
  S (k+4) =
    (C ((k:ℤ)+5) - X) * S (k+3) +
    (X-1) * (C ((k:ℤ)+2) + 3*X) * S (k+2) -
    (X-1)^2 * (C ((k:ℤ)-1) + X) * S (k+1) -
    C ((k:ℤ)+1) * (X-1)^3 * S k

private theorem project (S : ℕ → ℤ[X]) (hr : Riordan S) :
    let a := fun n => (S n).coeff 0
    let b := fun n => 2 * (S n).coeff 1
    let c := fun n => 2 * (S n).coeff 2
    (∀ k, a (k+4) = L a k) ∧
      (∀ k, b (k+4) = L b k + 2*M a k) ∧
      (∀ k, c (k+4) = L c k + M b k + 2*N a k) := by
  have expanded (k : ℕ) : S (k+4) =
      (C ((k:ℤ)+5)*S (k+3) - C ((k:ℤ)+2)*S (k+2) + C (1-(k:ℤ))*S (k+1) + C ((k:ℤ)+1)*S k) +
      X^1 * (-S (k+3) + C ((k:ℤ)-1)*S (k+2) + C (2*(k:ℤ)-3)*S (k+1) - C (3*((k:ℤ)+1))*S k) +
      X^2 * (C 3*S (k+2) + C (3-(k:ℤ))*S (k+1) + C (3*((k:ℤ)+1))*S k) +
      X^3 * (-S (k+1) - C ((k:ℤ)+1)*S k) := by
    rw [hr k]
    simp only [map_add,map_sub,map_mul,map_one,map_ofNat]
    ring
  dsimp only
  constructor
  · intro k
    have e := congrArg (fun p : ℤ[X] => p.coeff 0) (expanded k)
    simp only [coeff_add,coeff_sub,coeff_neg,coeff_X_pow_mul',coeff_C_mul] at e
    norm_num at e
    simpa [L] using e
  constructor
  · intro k
    have e := congrArg (fun p : ℤ[X] => p.coeff 1) (expanded k)
    simp only [coeff_add,coeff_sub,coeff_neg,coeff_X_pow_mul',coeff_C_mul] at e
    norm_num at e
    dsimp [L,M]
    linear_combination 2*e
  · intro k
    have e := congrArg (fun p : ℤ[X] => p.coeff 2) (expanded k)
    simp only [coeff_add,coeff_sub,coeff_neg,coeff_X_pow_mul',coeff_C_mul] at e
    norm_num at e
    dsimp [L,M,N]
    linear_combination 2*e

end SuccElim
namespace SuccElim
open Polynomial

theorem eliminate (S : ℕ → ℤ[X]) (hr : Riordan S)
    (h0 : S 0 = 1) (h1 : S 1 = 1) (h2 : S 2 = 2*X) (h3 : S 3 = 4*X+2*X^2)
    (n : ℕ) (hn : 6 ≤ n) :
    (-514*(n:ℤ)+2465)*(S n).coeff 2
    + 2*(257*(n:ℤ)^2-955*(n:ℤ)-1085)*(S (n-1)).coeff 2
    + (-555*(n:ℤ)^2+2483*(n:ℤ)-1670)*(S (n-2)).coeff 2
    + 16*(-17*(n:ℤ)^2+73*(n:ℤ)-75)*(S (n-3)).coeff 2
    + (354*(n:ℤ)^2+528*(n:ℤ)-2299)*(S (n-4)).coeff 2
    + 2*(-121*(n:ℤ)^2+1045*(n:ℤ)-1401)*(S (n-5)).coeff 2
    + 3*(67*(n:ℤ)-115)*((n:ℤ)-4)*(S (n-6)).coeff 2=0 := by
  let a (i : ℕ) := (S i).coeff 0
  let b (i : ℕ) := 2*(S i).coeff 1
  let c (i : ℕ) := 2*(S i).coeff 2
  obtain ⟨ha,hb,hc⟩ := project S hr
  have start : invariant a b c 0 := by
    norm_num [invariant,a,b,c,h0,h1,h2,h3,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_one]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e := annihilate a b c ha (maintains a b c ha hb hc start) k
  dsimp [c] at e
  rw [Nat.add_comm 6 k]
  simp only [show k+6-1=k+5 by omega,show k+6-2=k+4 by omega,show k+6-3=k+3 by omega,
    show k+6-4=k+2 by omega,show k+6-5=k+1 by omega,show k+6-6=k by omega,
    Nat.cast_add,Nat.cast_ofNat]
  apply (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0))
  rw [mul_zero]
  linear_combination e

end SuccElim

/-! Factorial series composed with the marked interval-block series of Riordan's
rising and falling succession distribution. -/
namespace SuccessionGF
open PowerSeries
variable {R : Type*} [CommRing R]

noncomputable def F (R : Type*) [CommRing R] : PowerSeries R := mk (fun n => n.factorial)
def weight (u : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => 2*u^(n+1)
noncomputable def z (u : R) : PowerSeries R := mk (weight u)
noncomputable def H (u : R) : PowerSeries R := (F R).subst (z u)

theorem z_subst (u : R) : HasSubst (z u) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [← coeff_zero_eq_constantCoeff]
  simp [z,weight]

theorem factorial_ode : (X : PowerSeries R)^2 * derivative R (F R) = (1-X)*F R-1 := by
  ext n
  rcases n with _|_|n
  · simp [sub_mul,F,coeff_X_pow_mul',coeff_zero_eq_constantCoeff]
  · simp [sub_mul,F,coeff_X_pow_mul',coeff_succ_X_mul,coeff_one]
  · simp [sub_mul,F,coeff_X_pow_mul',coeff_succ_X_mul,coeff_derivative,coeff_one,Nat.factorial_succ]
    ring

theorem z_fraction (u : R) :
    (1-C u*X)*z u = X*(1+C u*X) := by
  rw [sub_mul,one_mul, mul_assoc, mul_add, mul_one,
      show (X : PowerSeries R)*(C u*X) = C u*X^2 by ring]
  ext n
  rcases n with _|_|_|n
  · simp [z,weight]
  · simp [z,weight,coeff_succ_X_mul,coeff_X_pow,coeff_X]
  · simp [z,weight,coeff_succ_X_mul,coeff_X_pow,coeff_X]
    ring
  · simp [z,weight,coeff_succ_X_mul,coeff_X,pow_succ]
    ring

theorem cleared (u : R) :
    X^2*(1-C u*X)*(1+C u*X)^2 * derivative R (H u) =
      (1+2*C u*X-(C u)^2*X^2)*(1-(C u+1)*X-C u*X^2)*H u -
      (1+2*C u*X-(C u)^2*X^2)*(1-C u*X) := by
  let U : PowerSeries R := C u
  let D : PowerSeries R := 1-U*X
  let N : PowerSeries R := X*(1+U*X)
  let W : PowerSeries R := 1+2*U*X-U^2*X^2
  let Z := z u
  have frac : D*Z=N := z_fraction u
  have deriv := congrArg (derivative R) frac
  have hD : derivative R D = -U := by simp [D,U,Derivation.leibniz,smul_eq_mul]
  have hN : derivative R N = 1+2*U*X := by
    simp [N,U,Derivation.leibniz,smul_eq_mul]; ring
  rw [Derivation.leibniz,hD,hN] at deriv
  simp only [smul_eq_mul] at deriv
  have dz : D^2*derivative R Z = W := by
    calc
      _ = D*(D*derivative R Z - Z*U) + U*(D*Z) := by ring
      _ = D*(1+2*U*X)+U*N := by rw [frac]; congr 2; linear_combination deriv
      _ = W := by dsimp [D,N,W]; ring
  have su := z_subst u
  have eq := congrArg (substAlgHom su) (factorial_ode (R:=R))
  simp only [map_mul,map_pow,map_sub,map_one,coe_substAlgHom,subst_X su] at eq
  have hcomp : Z^2*derivative R (H u) = derivative R Z*((1-Z)*H u-1) := by
    unfold H
    rw [derivative_subst su]
    change Z^2*(_ * derivative R Z) = _
    rw [←mul_assoc]
    change Z^2*(subst Z (derivative R (F R))) = (1-Z)*H u-1 at eq
    rw [eq]; unfold H; ring
  calc
    _ = D*N^2*derivative R (H u) := by dsimp [D,N,U]; ring
    _ = D^3*(Z^2*derivative R (H u)) := by rw [←frac]; ring
    _ = (D^2*derivative R Z)*((D-D*Z)*H u-D) := by rw [hcomp]; ring
    _ = W*((D-N)*H u-D) := by rw [dz,frac]
    _ = _ := by dsimp [W,D,N,U]; ring

end SuccessionGF

namespace SuccessionGF
open PowerSeries Finset
variable {R : Type*} [CommRing R]

private def pack {k n : ℕ} (f : Fin k →₀ ℕ)
    (h : f ∈ (univ.finsuppAntidiag n).filter (fun g : Fin k →₀ ℕ => ∀ i, 0<g i)) : Composition n where
  blocks := List.ofFn (fun i => f i)
  blocks_pos := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (mem_filter.mp h).2 i
  blocks_sum := by
    rw [List.sum_ofFn]
    exact (mem_finsuppAntidiag.mp (mem_filter.mp h).1).1

private theorem by_length {u : R} (n k : ℕ) :
    coeff n (z u ^ k) = ∑ c : Composition n with c.length=k,
       (c.blocks.map (weight u)).prod := by
  classical
  rw [show z u ^ k = ∏ _ : Fin k, z u by simp,coeff_prod]
  simp only [z,coeff_mk]
  let valid := (univ.finsuppAntidiag n).filter (fun f : Fin k →₀ ℕ => ∀ i, 0<f i)
  calc
    _ = ∑ f ∈ valid, ∏ i, weight u (f i) := (Finset.sum_subset (filter_subset _ _) (by
      intro f hf hn
      have hbad : ¬∀ i : Fin k, 0<f i := fun h => hn (mem_filter.mpr ⟨hf,h⟩)
      push Not at hbad
      obtain ⟨i,hi⟩ := hbad
      exact Finset.prod_eq_zero (mem_univ i) (by simp [show f i=0 by omega, weight]))).symm
    _ = _ := by
      apply Finset.sum_bij (fun f hf => pack f hf)
      · intro f hf
        simp [pack,Composition.length]
      · intro f hf g hg eq
        have hl := congrArg Composition.blocks eq
        change List.ofFn (fun i => f i) = List.ofFn (fun i => g i) at hl
        exact DFunLike.ext _ _ (fun i => congrFun (List.ofFn_injective hl) i)
      · intro c hc
        have hk := (mem_filter.mp hc).2
        subst k
        let f := Finsupp.equivFunOnFinite.symm c.blocksFun
        have hf : f ∈ valid := by
          apply mem_filter.mpr
          exact ⟨mem_finsuppAntidiag.mpr ⟨by simp [f],subset_univ _⟩,
            fun i => by change 0 < c.blocksFun i; exact c.one_le_blocksFun i⟩
        refine ⟨f,hf,?_⟩
        apply Composition.ext
        simp [pack,f,c.ofFn_blocksFun]
      · intro f hf
        simp [pack,List.map_ofFn,List.prod_ofFn,Function.comp_def]

private theorem prod_weights {n : ℕ} (c : Composition n) (u : R) :
    (c.blocks.map (weight u)).prod =
      (2:R)^((univ.filter (fun i : Fin c.length => 1<c.blocksFun i)).card)*u^(n-c.length) := by
  classical
  have each (i : Fin c.length) :
      weight u (c.blocksFun i) = (if 1<c.blocksFun i then 2 else 1)*u^(c.blocksFun i-1) := by
    have hi := c.one_le_blocksFun i
    generalize c.blocksFun i = v at *
    rcases v with _|_|v <;> simp [weight]
    omega
  have sum : (∑ i, (c.blocksFun i-1))+c.length = n := by
    calc
      _ = ∑ i, ((c.blocksFun i-1)+1) := by rw [sum_add_distrib]; simp
      _ = ∑ i, c.blocksFun i := sum_congr rfl (fun i _ => Nat.sub_add_cancel (c.one_le_blocksFun i))
      _ = n := c.sum_blocksFun
  rw [←c.ofFn_blocksFun,List.map_ofFn,List.prod_ofFn]
  change (∏ i, weight u (c.blocksFun i)) = _
  simp only [each,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [show (∑ i, (c.blocksFun i-1)) = n-c.length by omega]
  congr 1
  rw [←prod_filter]
  simp

theorem coeff_compositions (u : R) (n : ℕ) :
    coeff n (H u) = ∑ c : Composition n,
      (c.length.factorial * 2^((univ.filter (fun i : Fin c.length => 1<c.blocksFun i)).card) : ℕ) *
         u^(n-c.length) := by
  classical
  rw [H,coeff_subst' (z_subst u)]
  simp only [F,coeff_mk,smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s:=range (n+1)) (by
    intro k hk
    by_contra! hn
    have he : (univ.filter (fun c : Composition n => c.length=k)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro c _ hc
      have := c.length_le
      simp only [mem_coe,mem_range] at hn
      omega
    have hz := by_length (u:=u) n k
    rw [he,sum_empty] at hz
    exact hk (by change _ * coeff n (z u^k) = 0; rw [hz,mul_zero]))]
  simp_rw [by_length,Finset.mul_sum]
  have h := Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=range (n+1)) (g:=fun c : Composition n => c.length)
    (fun c _ => mem_range.mpr (Nat.lt_succ_of_le c.length_le))
    (fun c => (c.length.factorial:R)*(c.blocks.map (weight u)).prod)
  calc
    _ = ∑ k ∈ range (n+1), ∑ c : Composition n with c.length=k,
        (c.length.factorial:R)*(c.blocks.map (weight u)).prod := by
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro c hc
      rw [(mem_filter.mp hc).2]
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro c _
      rw [prod_weights]
      push_cast
      ring
end SuccessionGF

namespace SuccessionGF
open PowerSeries
variable {R : Type*} [CommRing R]

noncomputable def row (u : R) (n : ℕ) := coeff n (H u)

private noncomputable def shift (k : ℕ) (a : R) (h : PowerSeries R) := C a*(X^k*h)

private theorem shift_coeff (k n : ℕ) (a : R) (h : PowerSeries R) :
    coeff n (shift k a h) = a*(if k≤n then coeff (n-k) h else 0) := by
  simp [shift,coeff_C_mul,coeff_X_pow_mul']

private theorem recurrence_raw (u : R) :
    let S := H u
    let D := derivative R S
    shift 2 1 D + shift 3 u D - shift 4 (u^2) D - shift 5 (u^3) D =
    S + shift 1 (u-1) S + shift 2 (-3*u^2-3*u) S + shift 3 (u^3-u^2) S + shift 4 (u^3) S -
    (1 + shift 1 u 1 - shift 2 (3*u^2) 1 + shift 3 (u^3) 1) := by
  dsimp only
  unfold shift
  simp only [map_one,map_sub,map_mul,map_neg,map_pow,map_ofNat]
  linear_combination cleared u

/-- This is the length recurrence for Riordan's full succession distribution. -/
theorem riordan (t : R) (n : ℕ) :
    row (t-1) (n+4) =
    (n+5-t)*row (t-1) (n+3) +
    (t-1)*(n+2+3*t)*row (t-1) (n+2) -
    (t-1)^2*(n-1+t)*row (t-1) (n+1) -
    (n+1)*(t-1)^3*row (t-1) n := by
  let u := t-1
  have h := congrArg (coeff (n+4)) (recurrence_raw u)
  simp only [map_add,map_sub,shift_coeff,coeff_one] at h
  rcases n with _|n
  · norm_num [coeff_derivative] at h
    dsimp [row,u] at *
    push_cast
    rw [coeff_zero_eq_constantCoeff]
    linear_combination -h
  · simp [Nat.add_assoc,coeff_derivative] at h
    dsimp [row,u] at *
    push_cast at *
    linear_combination -h

theorem initial (t : R) :
    row (t-1) 0=1 ∧ row (t-1) 1=1 ∧ row (t-1) 2=2*t ∧ row (t-1) 3=4*t+2*t^2 := by
  let S := H (t-1)
  have raw (n : ℕ) := congrArg (coeff n) (recurrence_raw (t-1))
  have a := raw 0
  have b := raw 1
  have c := raw 2
  have d := raw 3
  norm_num [map_add,map_sub,shift_coeff,coeff_one,coeff_derivative] at a b c d
  unfold row
  rw [coeff_zero_eq_constantCoeff]
  have a0 : constantCoeff S=1 := by dsimp [S]; linear_combination -a
  change constantCoeff (H (t-1))=1 at a0
  rw [a0] at b c d ⊢
  have a1 : coeff 1 S=1 := by dsimp [S]; linear_combination -b
  change coeff 1 (H (t-1))=1 at a1
  rw [a1] at c d ⊢
  have a2 : coeff 2 S=2*t := by dsimp [S]; linear_combination -c
  change coeff 2 (H (t-1))=2*t at a2
  rw [a2] at d ⊢
  refine ⟨rfl,rfl,rfl,?_⟩
  linear_combination -d

end SuccessionGF

open Polynomial
namespace SuccessionGF

theorem from_block_count (h : SuccessionBlocks.BlockCount) : type_of% @OMA.S_oeis_a086853.main := by
  let S := row ((X : ℤ[X])-1)
  have he (n : ℕ) : OMA.S_oeis_a086853.a n = (S n).coeff 2 := by
    rw [SuccessionBlocks.source_of_blocks h n]
    change _ = (PowerSeries.coeff n (H ((X : ℤ[X])-1))).coeff 2
    rw [coeff_compositions]
    rfl
  have hr : SuccElim.Riordan S := by
    intro k
    simpa [S,map_add,map_sub] using (riordan (X : ℤ[X]) k)
  obtain ⟨h0,h1,h2,h3⟩ := initial (X : ℤ[X])
  intro n hn
  simpa only [he] using SuccElim.eliminate S hr h0 h1 h2 h3 n hn
end SuccessionGF

theorem OMA.solution : type_of% @OMA.S_oeis_a086853.main :=
  SuccessionGF.from_block_count SuccessionBlocks.blockCount
