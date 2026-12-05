import OMAReductions.R_grid_prime_labeling_R1_H2_R1
import Mathlib

/-! An unconditional prime labeling for all three-row grids. The finite range
is covered by independently checked chunks. Above it, four matchings exist
by a reciprocal-degree form of Hall’s criterion and arithmetic sieve bounds. -/

namespace GridMatching

/-- In column j, the fixed middle label is 3j+2. The fixed outer label
    is 3j+1 and alternates between the top and bottom rows. -/
def fixedOuter (j : ℕ) := 3 * j + 1
def middle (j : ℕ) := 3 * j + 2

/-- The vacant outer cell receives 3(i+1). Check its vertical neighbor and
    each horizontal neighbor that actually exists. Both indices start at zero. -/
def Fits {n : ℕ} (j i : Fin n) : Prop :=
  Nat.Coprime (i.val + 1) (middle j.val) ∧
  ∀ k : Fin n, (j.val + 1 = k.val ∨ k.val + 1 = j.val) →
    Nat.Coprime (i.val + 1) (fixedOuter k.val)

private def rowOrder (j : ℕ) : Equiv.Perm (Fin 3) :=
  if j % 2 = 0 then Equiv.refl _ else Fin.revPerm

/-- Reverse alternate columns, permute the columns for residue 2 only, and
    encode (column, residue) as 3*column+residue. Labels are one-based. -/
def labeling {n : ℕ} (order : Equiv.Perm (Fin n)) : Fin 3 × Fin n ≃ Fin (3 * n) :=
  (Equiv.prodComm _ _).trans <|
  (Equiv.prodCongrRight (fun j : Fin n => rowOrder j.val)).trans <|
  (Equiv.prodComm _ _).trans <|
  (Equiv.prodCongrRight (fun r : Fin 3 => if r = 2 then order else Equiv.refl _)).trans <|
  (Equiv.prodComm _ _).trans <|
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))

private def label {n : ℕ} (order : Equiv.Perm (Fin n)) (r : Fin 3) (j : Fin n) : ℕ :=
  ((labeling order (r, j) : Fin (3*n)) : ℕ) + 1

private theorem label_cases {n : ℕ} (order : Equiv.Perm (Fin n)) (r : Fin 3) (j : Fin n) :
    label order r j =
      if r = 1 then middle j.val
      else if (j.val % 2 = 0) = (r = 0) then fixedOuter j.val
      else 3 * ((order j).val + 1) := by
  fin_cases r <;> by_cases h : j.val % 2 = 0 <;>
    simp [label, labeling, rowOrder, h, Fin.revPerm, Fin.rev, fixedOuter, middle,
      finProdFinEquiv, finCongr, Nat.mul_add] <;> omega

private theorem outer_middle (j : ℕ) : Nat.Coprime (fixedOuter j) (middle j) := by
  change Nat.Coprime (3*j+1) ((3*j+1)+1)
  simp

private theorem middle_step {j k : ℕ} (h : j + 1 = k) :
    Nat.Coprime (middle j) (middle k) := by
  have heq : middle k = middle j + 3 := by simp [middle]; omega
  rw [heq, Nat.coprime_self_add_right, Nat.coprime_comm]
  exact Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold middle; omega)

private theorem triple {i a : ℕ} (h3 : ¬ 3 ∣ a) (hi : Nat.Coprime i a) :
    Nat.Coprime (3 * i) a :=
  Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_three.coprime_iff_not_dvd.mpr h3, hi⟩

private theorem vertical {n : ℕ} {order : Equiv.Perm (Fin n)} (fits : ∀ j, Fits j (order j))
    (j : Fin n) (r s : Fin 3) (h : r.val + 1 = s.val) :
    Nat.Coprime (label order r j) (label order s j) := by
  have hm := triple (a := middle j.val) (by unfold middle; omega) (fits j).1
  have ho := outer_middle j.val
  rw [label_cases, label_cases]
  fin_cases r <;> fin_cases s <;> simp_all <;>
    split_ifs <;> first | assumption | exact hm.symm | exact ho.symm

private theorem horizontal {n : ℕ} {order : Equiv.Perm (Fin n)} (fits : ∀ j, Fits j (order j))
    (r : Fin 3) (j k : Fin n) (h : j.val + 1 = k.val) :
    Nat.Coprime (label order r j) (label order r k) := by
  have hj := triple (a := fixedOuter k.val) (by unfold fixedOuter; omega)
    ((fits j).2 k (Or.inl h))
  have hk := triple (a := fixedOuter j.val) (by unfold fixedOuter; omega)
    ((fits k).2 j (Or.inr h))
  have hm := middle_step h
  rw [label_cases, label_cases]
  fin_cases r <;> by_cases h₁ : j.val % 2 = 0 <;> by_cases h₂ : k.val % 2 = 0 <;>
    simp_all <;> first | omega | exact hk.symm

/-- Adjacency in a rectangular grid, with no wrap at its boundary. -/
def GridAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

theorem prime_grid_of_matching {n : ℕ} (order : Equiv.Perm (Fin n))
    (fits : ∀ j, Fits j (order j)) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3 * n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val + 1) ((f q).val + 1) := by
  refine ⟨labeling order, ?_⟩
  rintro ⟨r,j⟩ ⟨s,k⟩ (⟨rfl,h|h⟩ | ⟨rfl,h|h⟩)
  · exact horizontal fits _ _ _ h
  · exact (horizontal fits _ _ _ h).symm
  · exact vertical fits _ _ _ h
  · exact (vertical fits _ _ _ h).symm

/-- Sufficient checks for a slot, even when its right neighbor will be added later. -/
abbrev Slot (j value : ℕ) : Prop :=
  Nat.Coprime value (middle j) ∧
  Nat.Coprime value (fixedOuter (j + 1)) ∧
  (0 < j → Nat.Coprime value (fixedOuter (j - 1)))

abbrev GoodAt (j i : ℕ) := Slot j (i + 1)

private theorem fits_of_good {n : ℕ} {j i : Fin n} (h : GoodAt j.val i.val) : Fits j i := by
  refine ⟨h.1, ?_⟩
  intro k hk
  rcases hk with hk | hk
  · simpa [← hk] using h.2.1
  · have heq : j.val - 1 = k.val := by omega
    simpa [heq] using h.2.2 (by omega)

private theorem coprime_complement {a b c : ℕ} (hsum : a ∣ b + c)
    (h : Nat.Coprime a c) : Nat.Coprime a b := by
  apply Nat.eq_one_of_dvd_one
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  have h₃ : a.gcd b ∣ b + c := dvd_trans h₁ hsum
  have h₄ := Nat.dvd_gcd h₁ ((Nat.dvd_add_right h₂).mp h₃)
  simpa [h.gcd_eq_one] using h₄

private theorem slot_divisor {j v : ℕ} (hd : v ∣ j+1) (h5 : Nat.Coprime v 5) : Slot j v := by
  have hmul : v ∣ 3*(j+1) := dvd_mul_of_dvd_right hd 3
  refine ⟨coprime_complement (c := 1) ?_ (by simp), ?_, ?_⟩
  · simpa [middle, Nat.mul_add, Nat.add_assoc] using hmul
  · change Nat.Coprime v (3 * (j+1) + 1)
    exact (Nat.coprime_add_iff_right hmul).mpr (by simp)
  · intro hj
    apply coprime_complement (c := 5) _ h5
    rwa [show fixedOuter (j-1) + 5 = 3*(j+1) by unfold fixedOuter; omega]

/-- In the identity arrangement only the multiples of five need repair. -/
theorem good_identity {j : ℕ} (h : ¬ 5 ∣ j+1) : GoodAt j j :=
  slot_divisor (dvd_refl _) ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm

/-- Swap partners outside the requested prefix are left in place. -/
private def prefixMap {n : ℕ} (partner : ℕ → ℕ) (j : Fin n) : Fin n :=
  if h : partner j.val < n then ⟨partner j.val, h⟩ else j

private theorem prefix_involution {N n : ℕ} (hn : n ≤ N) (partner : ℕ → ℕ)
    (inv : ∀ j : Fin N, partner (partner j.val) = j.val) :
    Function.Involutive (prefixMap (n := n) partner) := by
  intro j
  have hj := inv ⟨j.val, by omega⟩
  by_cases h : partner j.val < n <;> simp [prefixMap, h, hj, j.isLt]

/-- A single table of disjoint swaps certifies every smaller width. When
    a swap is cut by the right boundary, its earlier endpoint reverts to
    the identity. The last hypothesis ensures that this is safe. -/
theorem prime_grids_of_swaps {N : ℕ} (partner : ℕ → ℕ)
    (inv : ∀ j : Fin N, partner (partner j.val) = j.val)
    (pairs : ∀ j : Fin N, GoodAt j.val (partner j.val))
    (earlier : ∀ j : Fin N, j.val < partner j.val → ¬ 5 ∣ j.val + 1)
    (n : ℕ) (hn : n ≤ N) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  let inv' := prefix_involution hn partner inv
  let order : Equiv.Perm (Fin n) := ⟨prefixMap partner, prefixMap partner, inv', inv'⟩
  apply prime_grid_of_matching order
  intro j
  apply fits_of_good
  change GoodAt j.val (prefixMap partner j).val
  let t : Fin N := ⟨j.val, by omega⟩
  by_cases h : partner j.val < n
  · simpa [prefixMap, h] using pairs t
  · simpa [prefixMap, h] using good_identity (earlier t (by change j.val < partner j.val; omega))

/-- The two pairs of progressions, indexed from zero. The first pair uses
    residues 0 and 4, and the second uses residues 3 and 9. -/
private abbrev BlockIndex (n : ℕ) :=
  (Fin ((n+5)/10) ⊕ Fin ((n+5)/10)) ⊕ (Fin (n/10) ⊕ Fin (n/10))

private def blockColumn {n : ℕ} : BlockIndex n → Fin n
  | .inl (.inl x) => ⟨10*x.val, by have := x.isLt; omega⟩
  | .inl (.inr x) => ⟨10*x.val+4, by have := x.isLt; omega⟩
  | .inr (.inl x) => ⟨10*x.val+3, by have := x.isLt; omega⟩
  | .inr (.inr x) => ⟨10*x.val+9, by have := x.isLt; omega⟩

private def blockEmbedding (n : ℕ) : BlockIndex n ↪ Fin n where
  toFun := blockColumn
  inj' := by
    intro x y h
    have hv := congrArg Fin.val h
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp [blockColumn, Fin.ext_iff] at hv ⊢ <;> omega

private theorem outside_blocks {n : ℕ} (j : Fin n) (h : j ∉ Set.range (blockEmbedding n)) :
    ¬ 5 ∣ j.val+1 := by
  intro hd
  apply h
  rcases (show j.val % 10 = 4 ∨ j.val % 10 = 9 by omega) with h4|h9
  · refine ⟨.inl (.inr ⟨j.val/10, by omega⟩), Fin.ext ?_⟩
    change 10*(j.val/10)+4 = j.val
    omega
  · refine ⟨.inr (.inr ⟨j.val/10, by omega⟩), Fin.ext ?_⟩
    change 10*(j.val/10)+9 = j.val
    omega

private def exchange {m : ℕ} (a b : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m ⊕ Fin m) :=
  (a.sumCongr b).trans (Equiv.sumComm _ _)

/-- Supply a matching for the column progression with zero-based residue a
    using the indices in the progression with residue b. -/
def BlockMatch (m a b : ℕ) : Prop :=
  ∃ f : Equiv.Perm (Fin m), ∀ x, GoodAt (10*x.val+a) (10*(f x).val+b)

/-- The two directions of an exchange are allowed to use unrelated matchings.
    The four matchings together label every grid of this width. -/
theorem prime_grid_of_four_matchings (n : ℕ)
    (h04 : BlockMatch ((n+5)/10) 0 4) (h40 : BlockMatch ((n+5)/10) 4 0)
    (h39 : BlockMatch (n/10) 3 9) (h93 : BlockMatch (n/10) 9 3) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  obtain ⟨a,ha⟩ := h04
  obtain ⟨b,hb⟩ := h40
  obtain ⟨c,hc⟩ := h39
  obtain ⟨d,hd⟩ := h93
  let e := (exchange a b).sumCongr (exchange c d)
  apply prime_grid_of_matching (e.viaEmbedding (blockEmbedding n))
  intro j
  apply fits_of_good
  by_cases h : j ∈ Set.range (blockEmbedding n)
  · obtain ⟨i,rfl⟩ := h
    rw [Equiv.Perm.viaEmbedding_apply]
    rcases i with (i|i)|(i|i)
    · exact ha i
    · exact hb i
    · exact hc i
    · exact hd i
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    exact good_identity (outside_blocks j h)

end GridMatching

namespace GridFinite

open GridMatching

/-- One bad column per group of five. Distinct earlier partners are certified
    by a left inverse on the selected columns. Offsets count groups of five. -/
def Block (start count : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, ∀ v, start ≤ v → v < start+count →
    let j := 5*v+4
    5*start ≤ f v ∧ f v < j ∧ (f v)%5 ≠ 4 ∧
      GoodAt (f v) j ∧ GoodAt j (f v) ∧ g (f v) = v

theorem join {s a b : ℕ} (left : Block s a) (right : Block (s+a) b) : Block s (a+b) := by
  obtain ⟨f,g,hl⟩ := left
  obtain ⟨F,G,hr⟩ := right
  refine ⟨fun v => if v < s+a then f v else F v,
    fun j => if j < 5*(s+a) then g j else G j, ?_⟩
  intro v hs hv
  by_cases h : v < s+a
  · obtain ⟨l,u,r,p,q,k⟩ := hl v hs h
    simpa [h,show f v < 5*(s+a) by omega] using And.intro l ⟨u,r,p,q,k⟩
  · obtain ⟨l,u,r,p,q,k⟩ := hr v (by omega) (by omega)
    simp only [h,ite_false,show ¬ F v < 5*(s+a) by omega]
    exact ⟨by omega,u,r,p,q,k⟩

theorem grids_of_block {count n : ℕ} (h : Block 0 count) (hn : n ≤ 5*count) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  classical
  obtain ⟨f,g,h⟩ := h
  let partner (j : ℕ) := if j%5 = 4 then f (j/5)
    else if g j < count ∧ f (g j) = j then 5*g j+4 else j
  have bad (v : ℕ) (hv : v < count) :
      partner (5*v+4) = f v ∧ partner (f v) = 5*v+4 := by
    obtain ⟨_,_,r,_,_,k⟩ := h v (by omega) (by omega)
    simp [partner,show (5*v+4)%5 = 4 by omega,show (5*v+4)/5 = v by omega,r,k,hv]
  have spec (j : ℕ) (hj : j < 5*count) :
      partner (partner j) = j ∧ GoodAt j (partner j) ∧ (j < partner j → ¬5 ∣ j+1) := by
    by_cases r : j%5 = 4
    · let v := j/5
      have e : j = 5*v+4 := by dsimp [v]; omega
      have hv : v < count := by omega
      obtain ⟨_,lt,_,_,q,_⟩ := h v (by omega) (by omega)
      obtain ⟨eq₁,eq₂⟩ := bad v hv
      rw [e,eq₁,eq₂]
      exact ⟨rfl,q,by omega⟩
    · by_cases active : g j < count ∧ f (g j) = j
      · obtain ⟨_,_,_,p,_,_⟩ := h (g j) (by omega) (by omega)
        have e : partner j = 5*g j+4 := by simp [partner,r,active]
        rw [e,(bad (g j) active.1).1,active.2]
        exact ⟨rfl,by simpa only [active.2] using p,by omega⟩
      · have e : partner j = j := by simp [partner,r,active]
        rw [e,e]
        exact ⟨rfl,good_identity (by omega),by omega⟩
  exact prime_grids_of_swaps (N:=5*count) partner (fun j => (spec j j.isLt).1)
    (fun j => (spec j j.isLt).2.1) (fun j => (spec j j.isLt).2.2) n hn

end GridFinite

namespace GridFinite

open GridMatching

private def legal (s j mask t : ℕ) : Bool :=
  let d := j-t
  let a := 3*d-1
  let b := 3*d+1
  decide (4 ≤ d ∧ t%5 ≠ 4 ∧ mask.testBit t = false ∧
    Nat.Coprime (5*s+j+1) (a*b*(3*d+5)) ∧ Nat.Coprime (5*s+t+1) (a*b*(3*d-5)))

private theorem legal_sound {s j mask t : ℕ} (h : legal s j mask t = true) :
    t < j ∧ t%5 ≠ 4 ∧ mask.testBit t = false ∧
    GoodAt (5*s+t) (5*s+j) ∧ GoodAt (5*s+j) (5*s+t) := by
  let d := j-t
  have hh : 4 ≤ d ∧ t%5 ≠ 4 ∧ mask.testBit t = false ∧
      Nat.Coprime (5*s+j+1) ((3*d-1)*(3*d+1)*(3*d+5)) ∧
      Nat.Coprime (5*s+t+1) ((3*d-1)*(3*d+1)*(3*d-5)) := of_decide_eq_true h
  obtain ⟨hd,r,used,A,B⟩ := hh
  simp only [Nat.coprime_mul_iff_right] at A B
  dsimp [d] at hd
  have sub {a b c : ℕ} (eq : b+c=3*a) (cp : Nat.Coprime a c) : Nat.Coprime a b := by
    have dg := Nat.gcd_dvd_right a b
    have dd := Nat.gcd_dvd_left a b
    have sum : a.gcd b ∣ b+c := eq ▸ dvd_mul_of_dvd_right dd 3
    exact Nat.eq_one_of_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd dd ((Nat.dvd_add_right dg).mp sum))
  have add {a b c : ℕ} (eq : b = 3*a+c) (cp : Nat.Coprime a c) : Nat.Coprime a b := by
    rw [eq]
    exact (Nat.coprime_add_iff_right (dvd_mul_left a 3)).mpr cp
  refine ⟨by omega,r,used,⟨sub ?_ A.1.2,sub ?_ A.1.1,fun _ => sub ?_ A.2⟩,
    ⟨add ?_ B.1.1,add ?_ B.1.2,fun _ => add ?_ B.2⟩⟩ <;>
    simp only [middle, fixedOuter, d] <;> omega

/-- Only distances congruent to plus or minus one modulo five can work here.
    The two alternating gaps in that sequence are 2 and 8. -/
private def findSlot (s j mask : ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | fuel+1,k =>
    let d := 10*(k/2) + (if k%2 = 0 then 4 else 6)
    if j < d then none else
    if legal s j mask (j-d) then some (j-d) else findSlot s j mask fuel (k+1)

private theorem findSlot_spec {s j mask fuel k t : ℕ} (h : findSlot s j mask fuel k = some t) :
    legal s j mask t = true := by
  induction fuel generalizing k with
  | zero => simp [findSlot] at h
  | succ fuel ih =>
    rw [findSlot] at h
    split_ifs at h <;> first | exact ih h | cases h; assumption

private def buildMask (s : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | k+1 => do
    let mask ← buildMask s k
    let t ← findSlot s (5*k+4) mask 52 0
    return mask ||| 2^t

private theorem mask_sound {s n mask : ℕ} (hm : buildMask s n = some mask) :
    ∃ f g : ℕ → ℕ, ∀ v, s ≤ v → v < s+n →
      5*s ≤ f v ∧ f v < 5*v+4 ∧ f v%5 ≠ 4 ∧
      GoodAt (f v) (5*v+4) ∧ GoodAt (5*v+4) (f v) ∧ g (f v) = v ∧
      mask.testBit (f v-5*s) = true := by
  induction n generalizing mask with
  | zero => exact ⟨id,id,by intro v l u; omega⟩
  | succ k ih =>
    cases old : buildMask s k with
    | none => simp [buildMask,old] at hm
    | some seen =>
      cases pick : findSlot s (5*k+4) seen 52 0 with
      | none => simp [buildMask,old,pick] at hm
      | some t =>
        have he : seen ||| 2^t = mask := by simpa [buildMask,old,pick] using hm
        subst mask
        have valid : t < 5*k+4 ∧ t%5 ≠ 4 ∧ seen.testBit t = false ∧
            GoodAt (5*s+t) (5*s+(5*k+4)) ∧ GoodAt (5*s+(5*k+4)) (5*s+t) :=
          legal_sound (findSlot_spec pick)
        obtain ⟨f,g,spec⟩ := ih old
        refine ⟨fun v => if v = s+k then 5*s+t else f v,
                fun j => if j = 5*s+t then s+k else g j,?_⟩
        intro v lo hi
        by_cases eq : v = s+k
        · subst v
          have e : 5*(s+k)+4 = 5*s+(5*k+4) := by omega
          simp only [ite_true, e, Nat.add_sub_cancel_left, Nat.testBit_or,
            Nat.testBit_two_pow_self, Bool.or_true]
          exact ⟨by omega,by omega,by simpa using valid.2.1,
            valid.2.2.2.1,valid.2.2.2.2,trivial,trivial⟩
        · obtain ⟨low,up,r,a,b,inv,used⟩ := spec v lo (by omega)
          have ne : f v ≠ 5*s+t := by
            intro equal
            rw [equal,Nat.add_sub_cancel_left,valid.2.2.1] at used
            contradiction
          simp only [eq,ite_false,ne,Nat.testBit_or,used,Bool.true_or]
          exact ⟨low,up,r,a,b,inv,trivial⟩

def maskCheck (s n : ℕ) : Bool := (buildMask s n).isSome

theorem of_mask {s n : ℕ} (h : maskCheck s n = true) : Block s n := by
  cases he : buildMask s n with
  | none => simp [maskCheck,he] at h
  | some mask =>
    obtain ⟨f,g,hf⟩ := mask_sound he
    refine ⟨f,g,?_⟩
    intro v hv hu
    obtain ⟨a,b,c,d,e,inv,_⟩ := hf v hv hu
    exact ⟨a,b,c,d,e,inv⟩

/-- A list of adjacent independently searchable intervals. Only the lengths
    enter the certificate. The kernel reconstructs and checks all swaps. -/
def tileCheck (s : ℕ) : List ℕ → Bool
  | [] => true
  | n::ns => maskCheck s n && tileCheck (s+n) ns

theorem of_tiles {s : ℕ} (ns : List ℕ) (h : tileCheck s ns = true) : Block s ns.sum := by
  induction ns generalizing s with
  | nil => exact ⟨id,id,by intro v h₁ h₂; simp at h₂; omega⟩
  | cons k ks ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    exact join (of_mask left) (ih right)

end GridFinite

namespace GridFinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles0 : Block 0 132270 :=
  (@join 0 66148 66122
    (@join 0 33014 33134
    (@join 0 16446 16568
    (@join 0 8165 8281
    (@join 0 4019 4146
    (@join 0 1948 2071
    (@join 0 920 1028
    (of_tiles (s:=0) [147,257,260,256] (by decide +kernel))
    (of_tiles (s:=920) [257,259,256,256] (by decide +kernel)))
    (@join 1948 1030 1041
    (of_tiles (s:=1948) [256,256,261,257] (by decide +kernel))
    (of_tiles (s:=2978) [259,258,263,261] (by decide +kernel))))
    (@join 4019 2069 2077
    (@join 4019 1033 1036
    (of_tiles (s:=4019) [256,257,262,258] (by decide +kernel))
    (of_tiles (s:=5052) [262,256,257,261] (by decide +kernel)))
    (@join 6088 1027 1050
    (of_tiles (s:=6088) [256,256,259,256] (by decide +kernel))
    (of_tiles (s:=7115) [264,260,256,270] (by decide +kernel)))))
    (@join 8165 4137 4144
    (@join 8165 2072 2065
    (@join 8165 1034 1038
    (of_tiles (s:=8165) [261,256,256,261] (by decide +kernel))
    (of_tiles (s:=9199) [256,269,257,256] (by decide +kernel)))
    (@join 10237 1036 1029
    (of_tiles (s:=10237) [262,256,262,256] (by decide +kernel))
    (of_tiles (s:=11273) [256,260,257,256] (by decide +kernel))))
    (@join 12302 2072 2072
    (@join 12302 1031 1041
    (of_tiles (s:=12302) [257,261,256,257] (by decide +kernel))
    (of_tiles (s:=13333) [263,262,260,256] (by decide +kernel)))
    (@join 14374 1045 1027
    (of_tiles (s:=14374) [265,256,263,261] (by decide +kernel))
    (of_tiles (s:=15419) [256,256,256,259] (by decide +kernel))))))
    (@join 16446 8297 8271
    (@join 16446 4135 4162
    (@join 16446 2056 2079
    (@join 16446 1026 1030
    (of_tiles (s:=16446) [257,257,256,256] (by decide +kernel))
    (of_tiles (s:=17472) [261,256,256,257] (by decide +kernel)))
    (@join 18502 1050 1029
    (of_tiles (s:=18502) [258,274,256,262] (by decide +kernel))
    (of_tiles (s:=19552) [257,258,256,258] (by decide +kernel))))
    (@join 20581 2073 2089
    (@join 20581 1035 1038
    (of_tiles (s:=20581) [261,259,259,256] (by decide +kernel))
    (of_tiles (s:=21616) [264,260,256,258] (by decide +kernel)))
    (@join 22654 1046 1043
    (of_tiles (s:=22654) [256,270,259,261] (by decide +kernel))
    (of_tiles (s:=23700) [262,263,262,256] (by decide +kernel)))))
    (@join 24743 4133 4138
    (@join 24743 2058 2075
    (@join 24743 1030 1028
    (of_tiles (s:=24743) [257,256,261,256] (by decide +kernel))
    (of_tiles (s:=25773) [256,257,258,257] (by decide +kernel)))
    (@join 26801 1032 1043
    (of_tiles (s:=26801) [256,256,256,264] (by decide +kernel))
    (of_tiles (s:=27833) [258,257,266,262] (by decide +kernel))))
    (@join 28876 2072 2066
    (@join 28876 1034 1038
    (of_tiles (s:=28876) [257,256,259,262] (by decide +kernel))
    (of_tiles (s:=29910) [258,262,256,262] (by decide +kernel)))
    (@join 30948 1030 1036
    (of_tiles (s:=30948) [256,259,259,256] (by decide +kernel))
    (of_tiles (s:=31978) [258,259,258,261] (by decide +kernel)))))))
    (@join 33014 16558 16576
    (@join 33014 8270 8288
    (@join 33014 4141 4129
    (@join 33014 2070 2071
    (@join 33014 1029 1041
    (of_tiles (s:=33014) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=34043) [272,256,256,257] (by decide +kernel)))
    (@join 35084 1041 1030
    (of_tiles (s:=35084) [267,257,256,261] (by decide +kernel))
    (of_tiles (s:=36125) [257,256,260,257] (by decide +kernel))))
    (@join 37155 2060 2069
    (@join 37155 1030 1030
    (of_tiles (s:=37155) [256,257,261,256] (by decide +kernel))
    (of_tiles (s:=38185) [260,257,256,257] (by decide +kernel)))
    (@join 39215 1031 1038
    (of_tiles (s:=39215) [259,256,260,256] (by decide +kernel))
    (of_tiles (s:=40246) [256,264,262,256] (by decide +kernel)))))
    (@join 41284 4166 4122
    (@join 41284 2087 2079
    (@join 41284 1055 1032
    (of_tiles (s:=41284) [257,282,260,256] (by decide +kernel))
    (of_tiles (s:=42339) [264,256,256,256] (by decide +kernel)))
    (@join 43371 1037 1042
    (of_tiles (s:=43371) [258,267,256,256] (by decide +kernel))
    (of_tiles (s:=44408) [261,262,257,262] (by decide +kernel))))
    (@join 45450 2059 2063
    (@join 45450 1028 1031
    (of_tiles (s:=45450) [256,256,257,259] (by decide +kernel))
    (of_tiles (s:=46478) [257,262,256,256] (by decide +kernel)))
    (@join 47509 1034 1029
    (of_tiles (s:=47509) [261,256,258,259] (by decide +kernel))
    (of_tiles (s:=48543) [256,256,258,259] (by decide +kernel))))))
    (@join 49572 8297 8279
    (@join 49572 4142 4155
    (@join 49572 2074 2068
    (@join 49572 1039 1035
    (of_tiles (s:=49572) [259,259,260,261] (by decide +kernel))
    (of_tiles (s:=50611) [256,257,263,259] (by decide +kernel)))
    (@join 51646 1031 1037
    (of_tiles (s:=51646) [258,256,256,261] (by decide +kernel))
    (of_tiles (s:=52677) [263,260,258,256] (by decide +kernel))))
    (@join 53714 2065 2090
    (@join 53714 1033 1032
    (of_tiles (s:=53714) [257,259,259,258] (by decide +kernel))
    (of_tiles (s:=54747) [258,256,262,256] (by decide +kernel)))
    (@join 55779 1052 1038
    (of_tiles (s:=55779) [272,256,260,264] (by decide +kernel))
    (of_tiles (s:=56831) [256,257,260,265] (by decide +kernel)))))
    (@join 57869 4138 4141
    (@join 57869 2065 2073
    (@join 57869 1037 1028
    (of_tiles (s:=57869) [261,256,258,262] (by decide +kernel))
    (of_tiles (s:=58906) [257,256,259,256] (by decide +kernel)))
    (@join 59934 1032 1041
    (of_tiles (s:=59934) [264,256,256,256] (by decide +kernel))
    (of_tiles (s:=60966) [264,260,256,261] (by decide +kernel))))
    (@join 62007 2072 2069
    (@join 62007 1031 1041
    (of_tiles (s:=62007) [256,257,261,257] (by decide +kernel))
    (of_tiles (s:=63038) [263,262,257,259] (by decide +kernel)))
    (@join 64079 1038 1031
    (of_tiles (s:=64079) [256,257,256,269] (by decide +kernel))
    (of_tiles (s:=65117) [257,257,256,261] (by decide +kernel))))))))
    (@join 66148 33020 33102
    (@join 66148 16507 16513
    (@join 66148 8249 8258
    (@join 66148 4124 4125
    (@join 66148 2063 2061
    (@join 66148 1027 1036
    (of_tiles (s:=66148) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=67175) [256,258,263,259] (by decide +kernel)))
    (@join 68211 1034 1027
    (of_tiles (s:=68211) [256,265,256,257] (by decide +kernel))
    (of_tiles (s:=69245) [259,256,256,256] (by decide +kernel))))
    (@join 70272 2058 2067
    (@join 70272 1031 1027
    (of_tiles (s:=70272) [261,256,257,257] (by decide +kernel))
    (of_tiles (s:=71303) [257,256,257,257] (by decide +kernel)))
    (@join 72330 1029 1038
    (of_tiles (s:=72330) [260,257,256,256] (by decide +kernel))
    (of_tiles (s:=73359) [256,257,258,267] (by decide +kernel)))))
    (@join 74397 4127 4131
    (@join 74397 2060 2067
    (@join 74397 1027 1033
    (of_tiles (s:=74397) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=75424) [260,258,259,256] (by decide +kernel)))
    (@join 76457 1036 1031
    (of_tiles (s:=76457) [258,256,263,259] (by decide +kernel))
    (of_tiles (s:=77493) [256,260,259,256] (by decide +kernel))))
    (@join 78524 2065 2066
    (@join 78524 1029 1036
    (of_tiles (s:=78524) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=79553) [256,256,263,261] (by decide +kernel)))
    (@join 80589 1029 1037
    (of_tiles (s:=80589) [256,258,259,256] (by decide +kernel))
    (of_tiles (s:=81618) [264,256,257,260] (by decide +kernel))))))
    (@join 82655 8252 8261
    (@join 82655 4130 4122
    (@join 82655 2067 2063
    (@join 82655 1037 1030
    (of_tiles (s:=82655) [256,263,262,256] (by decide +kernel))
    (of_tiles (s:=83692) [258,259,256,257] (by decide +kernel)))
    (@join 84722 1030 1033
    (of_tiles (s:=84722) [257,260,257,256] (by decide +kernel))
    (of_tiles (s:=85752) [258,256,260,259] (by decide +kernel))))
    (@join 86785 2065 2057
    (@join 86785 1028 1037
    (of_tiles (s:=86785) [256,256,258,258] (by decide +kernel))
    (of_tiles (s:=87813) [257,256,262,262] (by decide +kernel)))
    (@join 88850 1029 1028
    (of_tiles (s:=88850) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=89879) [258,256,256,258] (by decide +kernel)))))
    (@join 90907 4140 4121
    (@join 90907 2069 2071
    (@join 90907 1037 1032
    (of_tiles (s:=90907) [266,256,256,259] (by decide +kernel))
    (of_tiles (s:=91944) [256,264,256,256] (by decide +kernel)))
    (@join 92976 1035 1036
    (of_tiles (s:=92976) [256,262,257,260] (by decide +kernel))
    (of_tiles (s:=94011) [256,262,256,262] (by decide +kernel))))
    (@join 95047 2058 2063
    (@join 95047 1027 1031
    (of_tiles (s:=95047) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=96074) [258,256,257,260] (by decide +kernel)))
    (@join 97105 1030 1033
    (of_tiles (s:=97105) [261,257,256,256] (by decide +kernel))
    (of_tiles (s:=98135) [263,256,258,256] (by decide +kernel)))))))
    (@join 99168 16541 16561
    (@join 99168 8262 8279
    (@join 99168 4134 4128
    (@join 99168 2074 2060
    (@join 99168 1040 1034
    (of_tiles (s:=99168) [256,258,270,256] (by decide +kernel))
    (of_tiles (s:=100208) [256,264,257,257] (by decide +kernel)))
    (@join 101242 1031 1029
    (of_tiles (s:=101242) [260,256,259,256] (by decide +kernel))
    (of_tiles (s:=102273) [256,260,257,256] (by decide +kernel))))
    (@join 103302 2064 2064
    (@join 103302 1029 1035
    (of_tiles (s:=103302) [256,257,259,257] (by decide +kernel))
    (of_tiles (s:=104331) [257,259,256,263] (by decide +kernel)))
    (@join 105366 1027 1037
    (of_tiles (s:=105366) [256,256,257,258] (by decide +kernel))
    (of_tiles (s:=106393) [260,256,261,260] (by decide +kernel)))))
    (@join 107430 4143 4136
    (@join 107430 2070 2073
    (@join 107430 1033 1037
    (of_tiles (s:=107430) [256,260,259,258] (by decide +kernel))
    (of_tiles (s:=108463) [264,256,259,258] (by decide +kernel)))
    (@join 109500 1028 1045
    (of_tiles (s:=109500) [256,258,256,258] (by decide +kernel))
    (of_tiles (s:=110528) [256,264,259,266] (by decide +kernel))))
    (@join 111573 2058 2078
    (@join 111573 1031 1027
    (of_tiles (s:=111573) [257,260,256,258] (by decide +kernel))
    (of_tiles (s:=112604) [259,256,256,256] (by decide +kernel)))
    (@join 113631 1042 1036
    (of_tiles (s:=113631) [264,266,256,256] (by decide +kernel))
    (of_tiles (s:=114673) [258,266,256,256] (by decide +kernel))))))
    (@join 115709 8289 8272
    (@join 115709 4134 4155
    (@join 115709 2073 2061
    (@join 115709 1038 1035
    (of_tiles (s:=115709) [261,260,256,261] (by decide +kernel))
    (of_tiles (s:=116747) [256,257,264,258] (by decide +kernel)))
    (@join 117782 1035 1026
    (of_tiles (s:=117782) [262,259,258,256] (by decide +kernel))
    (of_tiles (s:=118817) [256,258,256,256] (by decide +kernel))))
    (@join 119843 2068 2087
    (@join 119843 1039 1029
    (of_tiles (s:=119843) [266,256,259,258] (by decide +kernel))
    (of_tiles (s:=120882) [256,259,258,256] (by decide +kernel)))
    (@join 121911 1033 1054
    (of_tiles (s:=121911) [258,256,259,260] (by decide +kernel))
    (of_tiles (s:=122944) [259,256,259,280] (by decide +kernel)))))
    (@join 123998 4138 4134
    (@join 123998 2070 2068
    (@join 123998 1031 1039
    (of_tiles (s:=123998) [258,256,257,260] (by decide +kernel))
    (of_tiles (s:=125029) [256,256,269,258] (by decide +kernel)))
    (@join 126068 1037 1031
    (of_tiles (s:=126068) [259,262,256,260] (by decide +kernel))
    (of_tiles (s:=127105) [259,259,256,257] (by decide +kernel))))
    (@join 128136 2063 2071
    (@join 128136 1026 1037
    (of_tiles (s:=128136) [256,257,257,256] (by decide +kernel))
    (of_tiles (s:=129162) [259,264,256,258] (by decide +kernel)))
    (@join 130199 1036 1035
    (of_tiles (s:=130199) [259,258,262,257] (by decide +kernel))
    (of_tiles (s:=131235) [256,259,262,258] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles132270 : Block 132270 132371 :=
  (@join 132270 66201 66170
    (@join 132270 33107 33094
    (@join 132270 16539 16568
    (@join 132270 8277 8262
    (@join 132270 4147 4130
    (@join 132270 2065 2082
    (@join 132270 1034 1031
    (of_tiles (s:=132270) [263,256,256,259] (by decide +kernel))
    (of_tiles (s:=133304) [258,256,261,256] (by decide +kernel)))
    (@join 134335 1036 1046
    (of_tiles (s:=134335) [262,256,257,261] (by decide +kernel))
    (of_tiles (s:=135371) [264,257,261,264] (by decide +kernel))))
    (@join 136417 2066 2064
    (@join 136417 1034 1032
    (of_tiles (s:=136417) [256,256,257,265] (by decide +kernel))
    (of_tiles (s:=137451) [256,259,261,256] (by decide +kernel)))
    (@join 138483 1030 1034
    (of_tiles (s:=138483) [256,261,257,256] (by decide +kernel))
    (of_tiles (s:=139513) [261,257,256,260] (by decide +kernel)))))
    (@join 140547 4130 4132
    (@join 140547 2058 2072
    (@join 140547 1031 1027
    (of_tiles (s:=140547) [257,256,261,257] (by decide +kernel))
    (of_tiles (s:=141578) [256,258,256,257] (by decide +kernel)))
    (@join 142605 1036 1036
    (of_tiles (s:=142605) [256,257,263,260] (by decide +kernel))
    (of_tiles (s:=143641) [256,256,258,266] (by decide +kernel))))
    (@join 144677 2077 2055
    (@join 144677 1047 1030
    (of_tiles (s:=144677) [256,257,270,264] (by decide +kernel))
    (of_tiles (s:=145724) [257,256,261,256] (by decide +kernel)))
    (@join 146754 1028 1027
    (of_tiles (s:=146754) [256,256,260,256] (by decide +kernel))
    (of_tiles (s:=147782) [257,256,258,256] (by decide +kernel))))))
    (@join 148809 8291 8277
    (@join 148809 4142 4149
    (@join 148809 2062 2080
    (@join 148809 1031 1031
    (of_tiles (s:=148809) [257,256,262,256] (by decide +kernel))
    (of_tiles (s:=149840) [260,256,256,259] (by decide +kernel)))
    (@join 150871 1048 1032
    (of_tiles (s:=150871) [269,262,260,257] (by decide +kernel))
    (of_tiles (s:=151919) [256,258,261,257] (by decide +kernel))))
    (@join 152951 2065 2084
    (@join 152951 1036 1029
    (of_tiles (s:=152951) [258,260,257,261] (by decide +kernel))
    (of_tiles (s:=153987) [256,256,256,261] (by decide +kernel)))
    (@join 155016 1036 1048
    (of_tiles (s:=155016) [256,262,256,262] (by decide +kernel))
    (of_tiles (s:=156052) [256,266,259,267] (by decide +kernel)))))
    (@join 157100 4147 4130
    (@join 157100 2067 2080
    (@join 157100 1036 1031
    (of_tiles (s:=157100) [258,262,260,256] (by decide +kernel))
    (of_tiles (s:=158136) [260,258,256,257] (by decide +kernel)))
    (@join 159167 1035 1045
    (of_tiles (s:=159167) [261,257,258,259] (by decide +kernel))
    (of_tiles (s:=160202) [261,263,256,265] (by decide +kernel))))
    (@join 161247 2068 2062
    (@join 161247 1028 1040
    (of_tiles (s:=161247) [258,256,256,258] (by decide +kernel))
    (of_tiles (s:=162275) [258,260,257,265] (by decide +kernel)))
    (@join 163315 1033 1029
    (of_tiles (s:=163315) [259,256,262,256] (by decide +kernel))
    (of_tiles (s:=164348) [256,258,259,256] (by decide +kernel)))))))
    (@join 165377 16575 16519
    (@join 165377 8307 8268
    (@join 165377 4147 4160
    (@join 165377 2065 2082
    (@join 165377 1027 1038
    (of_tiles (s:=165377) [256,256,258,257] (by decide +kernel))
    (of_tiles (s:=166404) [258,261,259,260] (by decide +kernel)))
    (@join 167442 1046 1036
    (of_tiles (s:=167442) [256,258,259,273] (by decide +kernel))
    (of_tiles (s:=168488) [263,256,256,261] (by decide +kernel))))
    (@join 169524 2074 2086
    (@join 169524 1040 1034
    (of_tiles (s:=169524) [264,256,264,256] (by decide +kernel))
    (of_tiles (s:=170564) [260,257,256,261] (by decide +kernel)))
    (@join 171598 1056 1030
    (of_tiles (s:=171598) [283,256,260,257] (by decide +kernel))
    (of_tiles (s:=172654) [256,257,257,260] (by decide +kernel)))))
    (@join 173684 4128 4140
    (@join 173684 2066 2062
    (@join 173684 1032 1034
    (of_tiles (s:=173684) [260,257,256,259] (by decide +kernel))
    (of_tiles (s:=174716) [257,258,260,259] (by decide +kernel)))
    (@join 175750 1027 1035
    (of_tiles (s:=175750) [259,256,256,256] (by decide +kernel))
    (of_tiles (s:=176777) [261,258,260,256] (by decide +kernel))))
    (@join 177812 2077 2063
    (@join 177812 1031 1046
    (of_tiles (s:=177812) [257,256,260,258] (by decide +kernel))
    (of_tiles (s:=178843) [271,257,259,259] (by decide +kernel)))
    (@join 179889 1029 1034
    (of_tiles (s:=179889) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=180918) [258,256,260,260] (by decide +kernel))))))
    (@join 181952 8272 8247
    (@join 181952 4151 4121
    (@join 181952 2073 2078
    (@join 181952 1031 1042
    (of_tiles (s:=181952) [256,260,256,259] (by decide +kernel))
    (of_tiles (s:=182983) [263,260,256,263] (by decide +kernel)))
    (@join 184025 1040 1038
    (of_tiles (s:=184025) [256,258,270,256] (by decide +kernel))
    (of_tiles (s:=185065) [258,262,261,257] (by decide +kernel))))
    (@join 186103 2063 2058
    (@join 186103 1034 1029
    (of_tiles (s:=186103) [259,256,259,260] (by decide +kernel))
    (of_tiles (s:=187137) [256,257,260,256] (by decide +kernel)))
    (@join 188166 1029 1029
    (of_tiles (s:=188166) [258,259,256,256] (by decide +kernel))
    (of_tiles (s:=189195) [256,259,257,257] (by decide +kernel)))))
    (@join 190224 4127 4120
    (@join 190224 2067 2060
    (@join 190224 1030 1037
    (of_tiles (s:=190224) [256,256,262,256] (by decide +kernel))
    (of_tiles (s:=191254) [260,256,257,264] (by decide +kernel)))
    (@join 192291 1029 1031
    (of_tiles (s:=192291) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=193320) [259,257,256,259] (by decide +kernel))))
    (@join 194351 2057 2063
    (@join 194351 1026 1031
    (of_tiles (s:=194351) [257,257,256,256] (by decide +kernel))
    (of_tiles (s:=195377) [262,256,257,256] (by decide +kernel)))
    (@join 196408 1026 1037
    (of_tiles (s:=196408) [257,257,256,256] (by decide +kernel))
    (of_tiles (s:=197434) [261,257,260,259] (by decide +kernel))))))))
    (@join 198471 33060 33110
    (@join 198471 16540 16520
    (@join 198471 8270 8270
    (@join 198471 4136 4134
    (@join 198471 2071 2065
    (@join 198471 1030 1041
    (of_tiles (s:=198471) [261,256,256,257] (by decide +kernel))
    (of_tiles (s:=199501) [257,256,272,256] (by decide +kernel)))
    (@join 200542 1031 1034
    (of_tiles (s:=200542) [258,259,257,257] (by decide +kernel))
    (of_tiles (s:=201573) [260,256,256,262] (by decide +kernel))))
    (@join 202607 2065 2069
    (@join 202607 1036 1029
    (of_tiles (s:=202607) [256,257,263,260] (by decide +kernel))
    (of_tiles (s:=203643) [259,258,256,256] (by decide +kernel)))
    (@join 204672 1036 1033
    (of_tiles (s:=204672) [263,259,258,256] (by decide +kernel))
    (of_tiles (s:=205708) [259,256,259,259] (by decide +kernel)))))
    (@join 206741 4129 4141
    (@join 206741 2065 2064
    (@join 206741 1036 1029
    (of_tiles (s:=206741) [258,260,262,256] (by decide +kernel))
    (of_tiles (s:=207777) [259,257,257,256] (by decide +kernel)))
    (@join 208806 1035 1029
    (of_tiles (s:=208806) [264,257,256,258] (by decide +kernel))
    (of_tiles (s:=209841) [256,256,261,256] (by decide +kernel))))
    (@join 210870 2064 2077
    (@join 210870 1030 1034
    (of_tiles (s:=210870) [256,256,259,259] (by decide +kernel))
    (of_tiles (s:=211900) [264,257,256,257] (by decide +kernel)))
    (@join 212934 1036 1041
    (of_tiles (s:=212934) [257,256,264,259] (by decide +kernel))
    (of_tiles (s:=213970) [258,262,257,264] (by decide +kernel))))))
    (@join 215011 8268 8252
    (@join 215011 4147 4121
    (@join 215011 2069 2078
    (@join 215011 1033 1036
    (of_tiles (s:=215011) [260,258,259,256] (by decide +kernel))
    (of_tiles (s:=216044) [258,256,266,256] (by decide +kernel)))
    (@join 217080 1031 1047
    (of_tiles (s:=217080) [256,260,259,256] (by decide +kernel))
    (of_tiles (s:=218111) [264,262,258,263] (by decide +kernel))))
    (@join 219158 2069 2052
    (@join 219158 1037 1032
    (of_tiles (s:=219158) [265,259,256,257] (by decide +kernel))
    (of_tiles (s:=220195) [261,256,257,258] (by decide +kernel)))
    (@join 221227 1025 1027
    (of_tiles (s:=221227) [256,256,257,256] (by decide +kernel))
    (of_tiles (s:=222252) [256,256,259,256] (by decide +kernel)))))
    (@join 223279 4125 4127
    (@join 223279 2061 2064
    (@join 223279 1031 1030
    (of_tiles (s:=223279) [258,258,257,258] (by decide +kernel))
    (of_tiles (s:=224310) [256,260,257,257] (by decide +kernel)))
    (@join 225340 1033 1031
    (of_tiles (s:=225340) [257,256,257,263] (by decide +kernel))
    (of_tiles (s:=226373) [258,256,257,260] (by decide +kernel))))
    (@join 227404 2063 2064
    (@join 227404 1034 1029
    (of_tiles (s:=227404) [260,256,262,256] (by decide +kernel))
    (of_tiles (s:=228438) [258,256,259,256] (by decide +kernel)))
    (@join 229467 1027 1037
    (of_tiles (s:=229467) [258,256,257,256] (by decide +kernel))
    (of_tiles (s:=230494) [256,264,258,259] (by decide +kernel)))))))
    (@join 231531 16526 16584
    (@join 231531 8274 8252
    (@join 231531 4141 4133
    (@join 231531 2069 2072
    (@join 231531 1029 1040
    (of_tiles (s:=231531) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=232560) [258,259,261,262] (by decide +kernel)))
    (@join 233600 1041 1031
    (of_tiles (s:=233600) [263,262,256,260] (by decide +kernel))
    (of_tiles (s:=234641) [257,256,257,261] (by decide +kernel))))
    (@join 235672 2063 2070
    (@join 235672 1029 1034
    (of_tiles (s:=235672) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=236701) [256,261,257,260] (by decide +kernel)))
    (@join 237735 1040 1030
    (of_tiles (s:=237735) [256,256,272,256] (by decide +kernel))
    (of_tiles (s:=238775) [256,256,261,257] (by decide +kernel)))))
    (@join 239805 4129 4123
    (@join 239805 2071 2058
    (@join 239805 1035 1036
    (of_tiles (s:=239805) [256,264,259,256] (by decide +kernel))
    (of_tiles (s:=240840) [256,258,261,261] (by decide +kernel)))
    (@join 241876 1030 1028
    (of_tiles (s:=241876) [257,256,260,257] (by decide +kernel))
    (of_tiles (s:=242906) [256,257,259,256] (by decide +kernel))))
    (@join 243934 2062 2061
    (@join 243934 1029 1033
    (of_tiles (s:=243934) [260,256,257,256] (by decide +kernel))
    (of_tiles (s:=244963) [257,261,256,259] (by decide +kernel)))
    (@join 245996 1034 1027
    (of_tiles (s:=245996) [256,256,256,266] (by decide +kernel))
    (of_tiles (s:=247030) [258,256,257,256] (by decide +kernel))))))
    (@join 248057 8290 8294
    (@join 248057 4130 4160
    (@join 248057 2065 2065
    (@join 248057 1034 1031
    (of_tiles (s:=248057) [263,256,258,257] (by decide +kernel))
    (of_tiles (s:=249091) [258,258,259,256] (by decide +kernel)))
    (@join 250122 1027 1038
    (of_tiles (s:=250122) [256,258,257,256] (by decide +kernel))
    (of_tiles (s:=251149) [259,262,258,259] (by decide +kernel))))
    (@join 252187 2094 2066
    (@join 252187 1038 1056
    (of_tiles (s:=252187) [257,263,260,258] (by decide +kernel))
    (of_tiles (s:=253225) [273,266,260,257] (by decide +kernel)))
    (@join 254281 1037 1029
    (of_tiles (s:=254281) [256,259,266,256] (by decide +kernel))
    (of_tiles (s:=255318) [260,256,257,256] (by decide +kernel)))))
    (@join 256347 4151 4143
    (@join 256347 2071 2080
    (@join 256347 1034 1037
    (of_tiles (s:=256347) [258,259,256,261] (by decide +kernel))
    (of_tiles (s:=257381) [264,256,261,256] (by decide +kernel)))
    (@join 258418 1047 1033
    (of_tiles (s:=258418) [258,259,274,256] (by decide +kernel))
    (of_tiles (s:=259465) [257,260,256,260] (by decide +kernel))))
    (@join 260498 2059 2084
    (@join 260498 1025 1034
    (of_tiles (s:=260498) [257,256,256,256] (by decide +kernel))
    (of_tiles (s:=261523) [256,260,257,261] (by decide +kernel)))
    (@join 262557 1050 1034
    (of_tiles (s:=262557) [271,256,265,258] (by decide +kernel))
    (of_tiles (s:=263607) [258,260,260,256] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles264641 : Block 264641 132299 :=
  (@join 264641 66163 66136
    (@join 264641 33074 33089
    (@join 264641 16564 16510
    (@join 264641 8270 8294
    (@join 264641 4123 4147
    (@join 264641 2058 2065
    (@join 264641 1029 1029
    (of_tiles (s:=264641) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=265670) [256,256,261,256] (by decide +kernel)))
    (@join 266699 1026 1039
    (of_tiles (s:=266699) [256,257,257,256] (by decide +kernel))
    (of_tiles (s:=267725) [258,260,261,260] (by decide +kernel))))
    (@join 268764 2089 2058
    (@join 268764 1036 1053
    (of_tiles (s:=268764) [261,259,260,256] (by decide +kernel))
    (of_tiles (s:=269800) [270,256,264,263] (by decide +kernel)))
    (@join 270853 1029 1029
    (of_tiles (s:=270853) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=271882) [256,261,256,256] (by decide +kernel)))))
    (@join 272911 4142 4152
    (@join 272911 2073 2069
    (@join 272911 1036 1037
    (of_tiles (s:=272911) [266,256,258,256] (by decide +kernel))
    (of_tiles (s:=273947) [256,256,261,264] (by decide +kernel)))
    (@join 274984 1040 1029
    (of_tiles (s:=274984) [256,269,257,258] (by decide +kernel))
    (of_tiles (s:=276024) [260,256,257,256] (by decide +kernel))))
    (@join 277053 2078 2074
    (@join 277053 1028 1050
    (of_tiles (s:=277053) [260,256,256,256] (by decide +kernel))
    (of_tiles (s:=278081) [260,262,256,272] (by decide +kernel)))
    (@join 279131 1039 1035
    (of_tiles (s:=279131) [256,271,256,256] (by decide +kernel))
    (of_tiles (s:=280170) [256,261,259,259] (by decide +kernel))))))
    (@join 281205 8241 8269
    (@join 281205 4114 4127
    (@join 281205 2056 2058
    (@join 281205 1029 1027
    (of_tiles (s:=281205) [256,257,256,260] (by decide +kernel))
    (of_tiles (s:=282234) [257,256,258,256] (by decide +kernel)))
    (@join 283261 1031 1027
    (of_tiles (s:=283261) [258,256,257,260] (by decide +kernel))
    (of_tiles (s:=284292) [256,256,256,259] (by decide +kernel))))
    (@join 285319 2067 2060
    (@join 285319 1038 1029
    (of_tiles (s:=285319) [256,257,265,260] (by decide +kernel))
    (of_tiles (s:=286357) [256,256,257,260] (by decide +kernel)))
    (@join 287386 1027 1033
    (of_tiles (s:=287386) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=288413) [256,258,260,259] (by decide +kernel)))))
    (@join 289446 4134 4135
    (@join 289446 2072 2062
    (@join 289446 1040 1032
    (of_tiles (s:=289446) [261,256,265,258] (by decide +kernel))
    (of_tiles (s:=290486) [259,257,259,257] (by decide +kernel)))
    (@join 291518 1035 1027
    (of_tiles (s:=291518) [262,256,256,261] (by decide +kernel))
    (of_tiles (s:=292553) [256,256,257,258] (by decide +kernel))))
    (@join 293580 2061 2074
    (@join 293580 1030 1031
    (of_tiles (s:=293580) [257,257,256,260] (by decide +kernel))
    (of_tiles (s:=294610) [259,259,256,257] (by decide +kernel)))
    (@join 295641 1029 1045
    (of_tiles (s:=295641) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=296670) [258,256,270,261] (by decide +kernel)))))))
    (@join 297715 16574 16515
    (@join 297715 8281 8293
    (@join 297715 4139 4142
    (@join 297715 2073 2066
    (@join 297715 1039 1034
    (of_tiles (s:=297715) [256,264,262,257] (by decide +kernel))
    (of_tiles (s:=298754) [260,257,260,257] (by decide +kernel)))
    (@join 299788 1030 1036
    (of_tiles (s:=299788) [256,257,259,258] (by decide +kernel))
    (of_tiles (s:=300818) [260,257,263,256] (by decide +kernel))))
    (@join 301854 2074 2068
    (@join 301854 1029 1045
    (of_tiles (s:=301854) [261,256,256,256] (by decide +kernel))
    (of_tiles (s:=302883) [264,260,256,265] (by decide +kernel)))
    (@join 303928 1028 1040
    (of_tiles (s:=303928) [256,258,256,258] (by decide +kernel))
    (of_tiles (s:=304956) [256,262,256,266] (by decide +kernel)))))
    (@join 305996 4142 4151
    (@join 305996 2073 2069
    (@join 305996 1036 1037
    (of_tiles (s:=305996) [260,256,262,258] (by decide +kernel))
    (of_tiles (s:=307032) [264,259,256,258] (by decide +kernel)))
    (@join 308069 1032 1037
    (of_tiles (s:=308069) [256,259,257,260] (by decide +kernel))
    (of_tiles (s:=309101) [258,264,256,259] (by decide +kernel))))
    (@join 310138 2060 2091
    (@join 310138 1034 1026
    (of_tiles (s:=310138) [258,256,256,264] (by decide +kernel))
    (of_tiles (s:=311172) [257,256,257,256] (by decide +kernel)))
    (@join 312198 1054 1037
    (of_tiles (s:=312198) [271,259,261,263] (by decide +kernel))
    (of_tiles (s:=313252) [262,262,256,257] (by decide +kernel))))))
    (@join 314289 8260 8255
    (@join 314289 4122 4138
    (@join 314289 2060 2062
    (@join 314289 1034 1026
    (of_tiles (s:=314289) [263,258,256,257] (by decide +kernel))
    (of_tiles (s:=315323) [256,257,257,256] (by decide +kernel)))
    (@join 316349 1031 1031
    (of_tiles (s:=316349) [259,256,258,258] (by decide +kernel))
    (of_tiles (s:=317380) [257,256,258,260] (by decide +kernel))))
    (@join 318411 2063 2075
    (@join 318411 1029 1034
    (of_tiles (s:=318411) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=319440) [256,256,264,258] (by decide +kernel)))
    (@join 320474 1042 1033
    (of_tiles (s:=320474) [257,256,273,256] (by decide +kernel))
    (of_tiles (s:=321516) [256,259,262,256] (by decide +kernel)))))
    (@join 322549 4132 4123
    (@join 322549 2062 2070
    (@join 322549 1034 1028
    (of_tiles (s:=322549) [257,258,260,259] (by decide +kernel))
    (of_tiles (s:=323583) [258,257,256,257] (by decide +kernel)))
    (@join 324611 1034 1036
    (of_tiles (s:=324611) [260,261,256,257] (by decide +kernel))
    (of_tiles (s:=325645) [256,265,259,256] (by decide +kernel))))
    (@join 326681 2058 2065
    (@join 326681 1032 1026
    (of_tiles (s:=326681) [256,262,256,258] (by decide +kernel))
    (of_tiles (s:=327713) [257,256,256,257] (by decide +kernel)))
    (@join 328739 1036 1029
    (of_tiles (s:=328739) [256,265,259,256] (by decide +kernel))
    (of_tiles (s:=329775) [256,258,259,256] (by decide +kernel))))))))
    (@join 330804 33059 33077
    (@join 330804 16525 16534
    (@join 330804 8255 8270
    (@join 330804 4130 4125
    (@join 330804 2065 2065
    (@join 330804 1030 1035
    (of_tiles (s:=330804) [257,257,260,256] (by decide +kernel))
    (of_tiles (s:=331834) [262,258,259,256] (by decide +kernel)))
    (@join 332869 1037 1028
    (of_tiles (s:=332869) [264,256,260,257] (by decide +kernel))
    (of_tiles (s:=333906) [256,257,256,259] (by decide +kernel))))
    (@join 334934 2058 2067
    (@join 334934 1029 1029
    (of_tiles (s:=334934) [256,258,259,256] (by decide +kernel))
    (of_tiles (s:=335963) [257,257,259,256] (by decide +kernel)))
    (@join 336992 1038 1029
    (of_tiles (s:=336992) [262,256,264,256] (by decide +kernel))
    (of_tiles (s:=338030) [260,257,256,256] (by decide +kernel)))))
    (@join 339059 4142 4128
    (@join 339059 2082 2060
    (@join 339059 1037 1045
    (of_tiles (s:=339059) [262,261,257,257] (by decide +kernel))
    (of_tiles (s:=340096) [261,256,271,257] (by decide +kernel)))
    (@join 341141 1029 1031
    (of_tiles (s:=341141) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=342170) [261,257,256,257] (by decide +kernel))))
    (@join 343201 2063 2065
    (@join 343201 1034 1029
    (of_tiles (s:=343201) [260,256,257,261] (by decide +kernel))
    (of_tiles (s:=344235) [256,260,256,257] (by decide +kernel)))
    (@join 345264 1034 1031
    (of_tiles (s:=345264) [261,257,256,260] (by decide +kernel))
    (of_tiles (s:=346298) [257,256,261,257] (by decide +kernel))))))
    (@join 347329 8262 8272
    (@join 347329 4121 4141
    (@join 347329 2060 2061
    (@join 347329 1028 1032
    (of_tiles (s:=347329) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=348357) [258,259,258,257] (by decide +kernel)))
    (@join 349389 1032 1029
    (of_tiles (s:=349389) [260,256,256,260] (by decide +kernel))
    (of_tiles (s:=350421) [256,259,257,257] (by decide +kernel))))
    (@join 351450 2060 2081
    (@join 351450 1029 1031
    (of_tiles (s:=351450) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=352479) [256,256,258,261] (by decide +kernel)))
    (@join 353510 1050 1031
    (of_tiles (s:=353510) [262,258,274,256] (by decide +kernel))
    (of_tiles (s:=354560) [257,256,257,261] (by decide +kernel)))))
    (@join 355591 4125 4147
    (@join 355591 2056 2069
    (@join 355591 1029 1027
    (of_tiles (s:=355591) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=356620) [256,256,259,256] (by decide +kernel)))
    (@join 357647 1031 1038
    (of_tiles (s:=357647) [256,258,260,257] (by decide +kernel))
    (of_tiles (s:=358678) [266,256,256,260] (by decide +kernel))))
    (@join 359716 2080 2067
    (@join 359716 1048 1032
    (of_tiles (s:=359716) [262,272,256,258] (by decide +kernel))
    (of_tiles (s:=360764) [256,256,256,264] (by decide +kernel)))
    (@join 361796 1029 1038
    (of_tiles (s:=361796) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=362825) [256,260,258,264] (by decide +kernel)))))))
    (@join 363863 16547 16530
    (@join 363863 8270 8277
    (@join 363863 4129 4141
    (@join 363863 2063 2066
    (@join 363863 1035 1028
    (of_tiles (s:=363863) [262,256,256,261] (by decide +kernel))
    (of_tiles (s:=364898) [256,256,256,260] (by decide +kernel)))
    (@join 365926 1026 1040
    (of_tiles (s:=365926) [256,256,256,258] (by decide +kernel))
    (of_tiles (s:=366952) [267,256,259,258] (by decide +kernel))))
    (@join 367992 2077 2064
    (@join 367992 1037 1040
    (of_tiles (s:=367992) [262,257,262,256] (by decide +kernel))
    (of_tiles (s:=369029) [256,257,259,268] (by decide +kernel)))
    (@join 370069 1032 1032
    (of_tiles (s:=370069) [260,256,256,260] (by decide +kernel))
    (of_tiles (s:=371101) [259,256,259,258] (by decide +kernel)))))
    (@join 372133 4130 4147
    (@join 372133 2062 2068
    (@join 372133 1028 1034
    (of_tiles (s:=372133) [256,259,257,256] (by decide +kernel))
    (of_tiles (s:=373161) [257,263,258,256] (by decide +kernel)))
    (@join 374195 1038 1030
    (of_tiles (s:=374195) [264,259,258,257] (by decide +kernel))
    (of_tiles (s:=375233) [256,256,261,257] (by decide +kernel))))
    (@join 376263 2064 2083
    (@join 376263 1031 1033
    (of_tiles (s:=376263) [256,256,257,262] (by decide +kernel))
    (of_tiles (s:=377294) [260,258,258,257] (by decide +kernel)))
    (@join 378327 1047 1036
    (of_tiles (s:=378327) [263,256,256,272] (by decide +kernel))
    (of_tiles (s:=379374) [256,260,264,256] (by decide +kernel))))))
    (@join 380410 8261 8269
    (@join 380410 4121 4140
    (@join 380410 2061 2060
    (@join 380410 1032 1029
    (of_tiles (s:=380410) [257,260,257,258] (by decide +kernel))
    (of_tiles (s:=381442) [259,256,258,256] (by decide +kernel)))
    (@join 382471 1033 1027
    (of_tiles (s:=382471) [257,256,264,256] (by decide +kernel))
    (of_tiles (s:=383504) [256,256,259,256] (by decide +kernel))))
    (@join 384531 2067 2073
    (@join 384531 1037 1030
    (of_tiles (s:=384531) [258,261,259,259] (by decide +kernel))
    (of_tiles (s:=385568) [257,258,259,256] (by decide +kernel)))
    (@join 386598 1040 1033
    (of_tiles (s:=386598) [257,260,256,267] (by decide +kernel))
    (of_tiles (s:=387638) [258,259,256,260] (by decide +kernel)))))
    (@join 388671 4139 4130
    (@join 388671 2068 2071
    (@join 388671 1038 1030
    (of_tiles (s:=388671) [259,259,256,264] (by decide +kernel))
    (of_tiles (s:=389709) [256,256,262,256] (by decide +kernel)))
    (@join 390739 1043 1028
    (of_tiles (s:=390739) [268,256,260,259] (by decide +kernel))
    (of_tiles (s:=391782) [256,258,256,258] (by decide +kernel))))
    (@join 392810 2066 2064
    (@join 392810 1029 1037
    (of_tiles (s:=392810) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=393839) [262,258,258,259] (by decide +kernel)))
    (@join 394876 1028 1036
    (of_tiles (s:=394876) [256,257,257,258] (by decide +kernel))
    (of_tiles (s:=395904) [264,256,259,257] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles396940 : Block 396940 132249 :=
  (@join 396940 66092 66157
    (@join 396940 33045 33047
    (@join 396940 16525 16520
    (@join 396940 8279 8246
    (@join 396940 4127 4152
    (@join 396940 2069 2058
    (@join 396940 1038 1031
    (of_tiles (s:=396940) [257,256,269,256] (by decide +kernel))
    (of_tiles (s:=397978) [258,261,256,256] (by decide +kernel)))
    (@join 399009 1028 1030
    (of_tiles (s:=399009) [256,259,256,257] (by decide +kernel))
    (of_tiles (s:=400037) [256,261,257,256] (by decide +kernel))))
    (@join 401067 2065 2087
    (@join 401067 1036 1029
    (of_tiles (s:=401067) [265,259,256,256] (by decide +kernel))
    (of_tiles (s:=402103) [260,257,256,256] (by decide +kernel)))
    (@join 403132 1047 1040
    (of_tiles (s:=403132) [256,277,256,258] (by decide +kernel))
    (of_tiles (s:=404179) [262,263,256,259] (by decide +kernel)))))
    (@join 405219 4119 4127
    (@join 405219 2054 2065
    (@join 405219 1026 1028
    (of_tiles (s:=405219) [257,256,256,257] (by decide +kernel))
    (of_tiles (s:=406245) [260,256,256,256] (by decide +kernel)))
    (@join 407273 1037 1028
    (of_tiles (s:=407273) [258,267,256,256] (by decide +kernel))
    (of_tiles (s:=408310) [258,258,256,256] (by decide +kernel))))
    (@join 409338 2062 2065
    (@join 409338 1028 1034
    (of_tiles (s:=409338) [256,259,256,257] (by decide +kernel))
    (of_tiles (s:=410366) [256,258,261,259] (by decide +kernel)))
    (@join 411400 1029 1036
    (of_tiles (s:=411400) [258,256,259,256] (by decide +kernel))
    (of_tiles (s:=412429) [259,259,262,256] (by decide +kernel))))))
    (@join 413465 8256 8264
    (@join 413465 4132 4124
    (@join 413465 2068 2064
    (@join 413465 1038 1030
    (of_tiles (s:=413465) [264,257,261,256] (by decide +kernel))
    (of_tiles (s:=414503) [257,256,260,257] (by decide +kernel)))
    (@join 415533 1030 1034
    (of_tiles (s:=415533) [256,258,256,260] (by decide +kernel))
    (of_tiles (s:=416563) [260,257,261,256] (by decide +kernel))))
    (@join 417597 2058 2066
    (@join 417597 1030 1028
    (of_tiles (s:=417597) [257,256,260,257] (by decide +kernel))
    (of_tiles (s:=418627) [256,258,256,258] (by decide +kernel)))
    (@join 419655 1034 1032
    (of_tiles (s:=419655) [256,257,260,261] (by decide +kernel))
    (of_tiles (s:=420689) [257,256,256,263] (by decide +kernel)))))
    (@join 421721 4137 4127
    (@join 421721 2066 2071
    (@join 421721 1028 1038
    (of_tiles (s:=421721) [256,259,257,256] (by decide +kernel))
    (of_tiles (s:=422749) [256,265,258,259] (by decide +kernel)))
    (@join 423787 1038 1033
    (of_tiles (s:=423787) [264,257,259,258] (by decide +kernel))
    (of_tiles (s:=424825) [263,256,257,257] (by decide +kernel))))
    (@join 425858 2061 2066
    (@join 425858 1033 1028
    (of_tiles (s:=425858) [256,263,258,256] (by decide +kernel))
    (of_tiles (s:=426891) [258,256,258,256] (by decide +kernel)))
    (@join 427919 1037 1029
    (of_tiles (s:=427919) [256,268,256,257] (by decide +kernel))
    (of_tiles (s:=428956) [256,259,258,256] (by decide +kernel)))))))
    (@join 429985 16530 16517
    (@join 429985 8271 8259
    (@join 429985 4122 4149
    (@join 429985 2058 2064
    (@join 429985 1026 1032
    (of_tiles (s:=429985) [258,256,256,256] (by decide +kernel))
    (of_tiles (s:=431011) [258,259,258,257] (by decide +kernel)))
    (@join 432043 1027 1037
    (of_tiles (s:=432043) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=433070) [256,264,261,256] (by decide +kernel))))
    (@join 434107 2066 2083
    (@join 434107 1032 1034
    (of_tiles (s:=434107) [256,261,256,259] (by decide +kernel))
    (of_tiles (s:=435139) [257,256,262,259] (by decide +kernel)))
    (@join 436173 1045 1038
    (of_tiles (s:=436173) [264,260,256,265] (by decide +kernel))
    (of_tiles (s:=437218) [266,256,259,257] (by decide +kernel)))))
    (@join 438256 4136 4123
    (@join 438256 2067 2069
    (@join 438256 1037 1030
    (of_tiles (s:=438256) [264,257,256,260] (by decide +kernel))
    (of_tiles (s:=439293) [261,257,256,256] (by decide +kernel)))
    (@join 440323 1033 1036
    (of_tiles (s:=440323) [256,265,256,256] (by decide +kernel))
    (of_tiles (s:=441356) [256,259,261,260] (by decide +kernel))))
    (@join 442392 2058 2065
    (@join 442392 1029 1029
    (of_tiles (s:=442392) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=443421) [258,259,256,256] (by decide +kernel)))
    (@join 444450 1029 1036
    (of_tiles (s:=444450) [256,259,257,257] (by decide +kernel))
    (of_tiles (s:=445479) [256,264,260,256] (by decide +kernel))))))
    (@join 446515 8255 8262
    (@join 446515 4123 4132
    (@join 446515 2065 2058
    (@join 446515 1031 1034
    (of_tiles (s:=446515) [258,259,257,257] (by decide +kernel))
    (of_tiles (s:=447546) [256,257,257,264] (by decide +kernel)))
    (@join 448580 1029 1029
    (of_tiles (s:=448580) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=449609) [258,259,256,256] (by decide +kernel))))
    (@join 450638 2062 2070
    (@join 450638 1025 1037
    (of_tiles (s:=450638) [256,256,257,256] (by decide +kernel))
    (of_tiles (s:=451663) [256,256,266,259] (by decide +kernel)))
    (@join 452700 1026 1044
    (of_tiles (s:=452700) [256,258,256,256] (by decide +kernel))
    (of_tiles (s:=453726) [261,256,263,264] (by decide +kernel)))))
    (@join 454770 4132 4130
    (@join 454770 2077 2055
    (@join 454770 1034 1043
    (of_tiles (s:=454770) [257,261,256,260] (by decide +kernel))
    (of_tiles (s:=455804) [263,257,264,259] (by decide +kernel)))
    (@join 456847 1026 1029
    (of_tiles (s:=456847) [256,258,256,256] (by decide +kernel))
    (of_tiles (s:=457873) [261,256,256,256] (by decide +kernel))))
    (@join 458902 2060 2070
    (@join 458902 1025 1035
    (of_tiles (s:=458902) [256,257,256,256] (by decide +kernel))
    (of_tiles (s:=459927) [258,260,260,257] (by decide +kernel)))
    (@join 460962 1032 1038
    (of_tiles (s:=460962) [260,256,259,257] (by decide +kernel))
    (of_tiles (s:=461994) [256,259,267,256] (by decide +kernel))))))))
    (@join 463032 33063 33094
    (@join 463032 16541 16522
    (@join 463032 8267 8274
    (@join 463032 4123 4144
    (@join 463032 2064 2059
    (@join 463032 1029 1035
    (of_tiles (s:=463032) [259,258,256,256] (by decide +kernel))
    (of_tiles (s:=464061) [256,262,257,260] (by decide +kernel)))
    (@join 465096 1029 1030
    (of_tiles (s:=465096) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=466125) [256,256,261,257] (by decide +kernel))))
    (@join 467155 2075 2069
    (@join 467155 1038 1037
    (of_tiles (s:=467155) [264,258,260,256] (by decide +kernel))
    (of_tiles (s:=468193) [259,264,256,258] (by decide +kernel)))
    (@join 469230 1036 1033
    (of_tiles (s:=469230) [261,257,256,262] (by decide +kernel))
    (of_tiles (s:=470266) [260,259,258,256] (by decide +kernel)))))
    (@join 471299 4133 4141
    (@join 471299 2068 2065
    (@join 471299 1036 1032
    (of_tiles (s:=471299) [258,256,266,256] (by decide +kernel))
    (of_tiles (s:=472335) [258,258,260,256] (by decide +kernel)))
    (@join 473367 1036 1029
    (of_tiles (s:=473367) [258,259,256,263] (by decide +kernel))
    (of_tiles (s:=474403) [261,256,256,256] (by decide +kernel))))
    (@join 475432 2082 2059
    (@join 475432 1051 1031
    (of_tiles (s:=475432) [266,259,267,259] (by decide +kernel))
    (of_tiles (s:=476483) [257,257,261,256] (by decide +kernel)))
    (@join 477514 1030 1029
    (of_tiles (s:=477514) [256,261,256,257] (by decide +kernel))
    (of_tiles (s:=478544) [261,256,256,256] (by decide +kernel))))))
    (@join 479573 8267 8255
    (@join 479573 4146 4121
    (@join 479573 2062 2084
    (@join 479573 1028 1034
    (of_tiles (s:=479573) [259,256,257,256] (by decide +kernel))
    (of_tiles (s:=480601) [265,257,256,256] (by decide +kernel)))
    (@join 481635 1046 1038
    (of_tiles (s:=481635) [258,265,263,260] (by decide +kernel))
    (of_tiles (s:=482681) [257,260,257,264] (by decide +kernel))))
    (@join 483719 2063 2058
    (@join 483719 1036 1027
    (of_tiles (s:=483719) [256,260,256,264] (by decide +kernel))
    (of_tiles (s:=484755) [257,256,258,256] (by decide +kernel)))
    (@join 485782 1026 1032
    (of_tiles (s:=485782) [256,257,257,256] (by decide +kernel))
    (of_tiles (s:=486808) [259,260,257,256] (by decide +kernel)))))
    (@join 487840 4119 4136
    (@join 487840 2060 2059
    (@join 487840 1034 1026
    (of_tiles (s:=487840) [259,261,256,258] (by decide +kernel))
    (of_tiles (s:=488874) [257,256,256,257] (by decide +kernel)))
    (@join 489900 1033 1026
    (of_tiles (s:=489900) [256,260,256,261] (by decide +kernel))
    (of_tiles (s:=490933) [256,256,256,258] (by decide +kernel))))
    (@join 491959 2078 2058
    (@join 491959 1035 1043
    (of_tiles (s:=491959) [263,259,256,257] (by decide +kernel))
    (of_tiles (s:=492994) [269,257,256,261] (by decide +kernel)))
    (@join 494037 1027 1031
    (of_tiles (s:=494037) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=495064) [259,257,259,256] (by decide +kernel)))))))
    (@join 496095 16517 16577
    (@join 496095 8272 8245
    (@join 496095 4126 4146
    (@join 496095 2062 2064
    (@join 496095 1029 1033
    (of_tiles (s:=496095) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=497124) [257,256,259,261] (by decide +kernel)))
    (@join 498157 1034 1030
    (of_tiles (s:=498157) [256,256,259,263] (by decide +kernel))
    (of_tiles (s:=499191) [258,256,257,259] (by decide +kernel))))
    (@join 500221 2081 2065
    (@join 500221 1050 1031
    (of_tiles (s:=500221) [268,256,266,260] (by decide +kernel))
    (of_tiles (s:=501271) [257,256,261,257] (by decide +kernel)))
    (@join 502302 1034 1031
    (of_tiles (s:=502302) [256,259,260,259] (by decide +kernel))
    (of_tiles (s:=503336) [256,256,256,263] (by decide +kernel)))))
    (@join 504367 4116 4129
    (@join 504367 2063 2053
    (@join 504367 1029 1034
    (of_tiles (s:=504367) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=505396) [256,260,259,259] (by decide +kernel)))
    (@join 506430 1027 1026
    (of_tiles (s:=506430) [256,257,256,258] (by decide +kernel))
    (of_tiles (s:=507457) [256,257,256,257] (by decide +kernel))))
    (@join 508483 2057 2072
    (@join 508483 1032 1025
    (of_tiles (s:=508483) [261,256,257,258] (by decide +kernel))
    (of_tiles (s:=509515) [256,256,257,256] (by decide +kernel)))
    (@join 510540 1034 1038
    (of_tiles (s:=510540) [260,256,262,256] (by decide +kernel))
    (of_tiles (s:=511574) [262,261,259,256] (by decide +kernel))))))
    (@join 512612 8285 8292
    (@join 512612 4142 4143
    (@join 512612 2075 2067
    (@join 512612 1048 1027
    (of_tiles (s:=512612) [257,271,260,260] (by decide +kernel))
    (of_tiles (s:=513660) [258,256,257,256] (by decide +kernel)))
    (@join 514687 1034 1033
    (of_tiles (s:=514687) [262,256,260,256] (by decide +kernel))
    (of_tiles (s:=515721) [256,264,257,256] (by decide +kernel))))
    (@join 516754 2073 2070
    (@join 516754 1039 1034
    (of_tiles (s:=516754) [260,256,261,262] (by decide +kernel))
    (of_tiles (s:=517793) [257,257,261,259] (by decide +kernel)))
    (@join 518827 1036 1034
    (of_tiles (s:=518827) [257,256,265,258] (by decide +kernel))
    (of_tiles (s:=519863) [256,262,257,259] (by decide +kernel)))))
    (@join 520897 4138 4154
    (@join 520897 2069 2069
    (@join 520897 1038 1031
    (of_tiles (s:=520897) [256,259,263,260] (by decide +kernel))
    (of_tiles (s:=521935) [263,256,256,256] (by decide +kernel)))
    (@join 522966 1028 1041
    (of_tiles (s:=522966) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=523994) [258,267,256,260] (by decide +kernel))))
    (@join 525035 2072 2082
    (@join 525035 1043 1029
    (of_tiles (s:=525035) [265,259,258,261] (by decide +kernel))
    (of_tiles (s:=526078) [261,256,256,256] (by decide +kernel)))
    (@join 527107 1044 1038
    (of_tiles (s:=527107) [267,259,258,260] (by decide +kernel))
    (of_tiles (s:=528151) [256,259,261,262] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles529189 : Block 529189 132300 :=
  (@join 529189 66128 66172
    (@join 529189 33071 33057
    (@join 529189 16555 16516
    (@join 529189 8293 8262
    (@join 529189 4147 4146
    (@join 529189 2090 2057
    (@join 529189 1050 1040
    (of_tiles (s:=529189) [259,258,260,273] (by decide +kernel))
    (of_tiles (s:=530239) [256,269,256,259] (by decide +kernel)))
    (@join 531279 1029 1028
    (of_tiles (s:=531279) [260,256,257,256] (by decide +kernel))
    (of_tiles (s:=532308) [258,256,257,257] (by decide +kernel))))
    (@join 533336 2057 2089
    (@join 533336 1029 1028
    (of_tiles (s:=533336) [260,257,256,256] (by decide +kernel))
    (of_tiles (s:=534365) [258,256,256,258] (by decide +kernel)))
    (@join 535393 1029 1060
    (of_tiles (s:=535393) [260,256,257,256] (by decide +kernel))
    (of_tiles (s:=536422) [271,276,256,257] (by decide +kernel)))))
    (@join 537482 4128 4134
    (@join 537482 2065 2063
    (@join 537482 1034 1031
    (of_tiles (s:=537482) [256,262,260,256] (by decide +kernel))
    (of_tiles (s:=538516) [258,256,257,260] (by decide +kernel)))
    (@join 539547 1029 1034
    (of_tiles (s:=539547) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=540576) [256,256,266,256] (by decide +kernel))))
    (@join 541610 2058 2076
    (@join 541610 1031 1027
    (of_tiles (s:=541610) [256,256,259,260] (by decide +kernel))
    (of_tiles (s:=542641) [256,256,256,259] (by decide +kernel)))
    (@join 543668 1036 1040
    (of_tiles (s:=543668) [266,256,258,256] (by decide +kernel))
    (of_tiles (s:=544704) [258,256,265,261] (by decide +kernel))))))
    (@join 545744 8253 8263
    (@join 545744 4130 4123
    (@join 545744 2065 2065
    (@join 545744 1034 1031
    (of_tiles (s:=545744) [256,257,259,262] (by decide +kernel))
    (of_tiles (s:=546778) [260,256,259,256] (by decide +kernel)))
    (@join 547809 1039 1026
    (of_tiles (s:=547809) [259,257,257,266] (by decide +kernel))
    (of_tiles (s:=548848) [256,258,256,256] (by decide +kernel))))
    (@join 549874 2068 2055
    (@join 549874 1036 1032
    (of_tiles (s:=549874) [258,264,258,256] (by decide +kernel))
    (of_tiles (s:=550910) [257,258,259,258] (by decide +kernel)))
    (@join 551942 1026 1029
    (of_tiles (s:=551942) [256,258,256,256] (by decide +kernel))
    (of_tiles (s:=552968) [256,258,259,256] (by decide +kernel)))))
    (@join 553997 4133 4130
    (@join 553997 2075 2058
    (@join 553997 1039 1036
    (of_tiles (s:=553997) [261,257,257,264] (by decide +kernel))
    (of_tiles (s:=555036) [261,256,263,256] (by decide +kernel)))
    (@join 556072 1026 1032
    (of_tiles (s:=556072) [256,256,258,256] (by decide +kernel))
    (of_tiles (s:=557098) [257,258,260,257] (by decide +kernel))))
    (@join 558130 2061 2069
    (@join 558130 1026 1035
    (of_tiles (s:=558130) [256,257,257,256] (by decide +kernel))
    (of_tiles (s:=559156) [257,261,257,260] (by decide +kernel)))
    (@join 560191 1040 1029
    (of_tiles (s:=560191) [256,256,271,257] (by decide +kernel))
    (of_tiles (s:=561231) [256,257,260,256] (by decide +kernel)))))))
    (@join 562260 16524 16533
    (@join 562260 8264 8260
    (@join 562260 4122 4142
    (@join 562260 2057 2065
    (@join 562260 1028 1029
    (of_tiles (s:=562260) [256,256,260,256] (by decide +kernel))
    (of_tiles (s:=563288) [257,256,260,256] (by decide +kernel)))
    (@join 564317 1037 1028
    (of_tiles (s:=564317) [256,260,259,262] (by decide +kernel))
    (of_tiles (s:=565354) [256,256,258,258] (by decide +kernel))))
    (@join 566382 2066 2076
    (@join 566382 1037 1029
    (of_tiles (s:=566382) [262,256,261,258] (by decide +kernel))
    (of_tiles (s:=567419) [256,256,260,257] (by decide +kernel)))
    (@join 568448 1036 1040
    (of_tiles (s:=568448) [261,260,259,256] (by decide +kernel))
    (of_tiles (s:=569484) [261,256,266,257] (by decide +kernel)))))
    (@join 570524 4132 4128
    (@join 570524 2065 2067
    (@join 570524 1029 1036
    (of_tiles (s:=570524) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=571553) [263,259,258,256] (by decide +kernel)))
    (@join 572589 1031 1036
    (of_tiles (s:=572589) [256,261,256,258] (by decide +kernel))
    (of_tiles (s:=573620) [256,259,257,264] (by decide +kernel))))
    (@join 574656 2056 2072
    (@join 574656 1027 1029
    (of_tiles (s:=574656) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=575683) [256,261,256,256] (by decide +kernel)))
    (@join 576712 1041 1031
    (of_tiles (s:=576712) [257,261,264,259] (by decide +kernel))
    (of_tiles (s:=577753) [256,257,262,256] (by decide +kernel))))))
    (@join 578784 8260 8273
    (@join 578784 4137 4123
    (@join 578784 2072 2065
    (@join 578784 1031 1041
    (of_tiles (s:=578784) [257,260,256,258] (by decide +kernel))
    (of_tiles (s:=579815) [260,256,257,268] (by decide +kernel)))
    (@join 580856 1028 1037
    (of_tiles (s:=580856) [258,256,258,256] (by decide +kernel))
    (of_tiles (s:=581884) [258,256,264,259] (by decide +kernel))))
    (@join 582921 2062 2061
    (@join 582921 1029 1033
    (of_tiles (s:=582921) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=583950) [258,256,258,261] (by decide +kernel)))
    (@join 584983 1029 1032
    (of_tiles (s:=584983) [261,256,256,256] (by decide +kernel))
    (of_tiles (s:=586012) [260,257,256,259] (by decide +kernel)))))
    (@join 587044 4132 4141
    (@join 587044 2065 2067
    (@join 587044 1038 1027
    (of_tiles (s:=587044) [257,264,256,261] (by decide +kernel))
    (of_tiles (s:=588082) [256,256,256,259] (by decide +kernel)))
    (@join 589109 1036 1031
    (of_tiles (s:=589109) [257,257,266,256] (by decide +kernel))
    (of_tiles (s:=590145) [256,258,256,261] (by decide +kernel))))
    (@join 591176 2059 2082
    (@join 591176 1026 1033
    (of_tiles (s:=591176) [256,256,256,258] (by decide +kernel))
    (of_tiles (s:=592202) [256,260,260,257] (by decide +kernel)))
    (@join 593235 1030 1052
    (of_tiles (s:=593235) [256,259,259,256] (by decide +kernel))
    (of_tiles (s:=594265) [268,257,262,265] (by decide +kernel))))))))
    (@join 595317 33066 33106
    (@join 595317 16532 16534
    (@join 595317 8261 8271
    (@join 595317 4124 4137
    (@join 595317 2057 2067
    (@join 595317 1030 1027
    (of_tiles (s:=595317) [256,260,258,256] (by decide +kernel))
    (of_tiles (s:=596347) [257,256,257,257] (by decide +kernel)))
    (@join 597374 1035 1032
    (of_tiles (s:=597374) [265,258,256,256] (by decide +kernel))
    (of_tiles (s:=598409) [258,256,261,257] (by decide +kernel))))
    (@join 599441 2064 2073
    (@join 599441 1027 1037
    (of_tiles (s:=599441) [257,256,257,257] (by decide +kernel))
    (of_tiles (s:=600468) [265,258,256,258] (by decide +kernel)))
    (@join 601505 1036 1037
    (of_tiles (s:=601505) [256,256,261,263] (by decide +kernel))
    (of_tiles (s:=602541) [262,262,256,257] (by decide +kernel)))))
    (@join 603578 4128 4143
    (@join 603578 2056 2072
    (@join 603578 1029 1027
    (of_tiles (s:=603578) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=604607) [257,257,256,257] (by decide +kernel)))
    (@join 605634 1033 1039
    (of_tiles (s:=605634) [263,256,256,258] (by decide +kernel))
    (of_tiles (s:=606667) [261,264,257,257] (by decide +kernel))))
    (@join 607706 2063 2080
    (@join 607706 1030 1033
    (of_tiles (s:=607706) [256,256,256,262] (by decide +kernel))
    (of_tiles (s:=608736) [263,256,258,256] (by decide +kernel)))
    (@join 609769 1045 1035
    (of_tiles (s:=609769) [259,258,261,267] (by decide +kernel))
    (of_tiles (s:=610814) [258,259,262,256] (by decide +kernel))))))
    (@join 611849 8262 8272
    (@join 611849 4138 4124
    (@join 611849 2073 2065
    (@join 611849 1044 1029
    (of_tiles (s:=611849) [260,257,263,264] (by decide +kernel))
    (of_tiles (s:=612893) [256,256,257,260] (by decide +kernel)))
    (@join 613922 1037 1028
    (of_tiles (s:=613922) [257,256,268,256] (by decide +kernel))
    (of_tiles (s:=614959) [256,258,257,257] (by decide +kernel))))
    (@join 615987 2065 2059
    (@join 615987 1030 1035
    (of_tiles (s:=615987) [256,256,256,262] (by decide +kernel))
    (of_tiles (s:=617017) [260,257,259,259] (by decide +kernel)))
    (@join 618052 1024 1035
    (of_tiles (s:=618052) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=619076) [257,256,266,256] (by decide +kernel)))))
    (@join 620111 4147 4125
    (@join 620111 2085 2062
    (@join 620111 1053 1032
    (of_tiles (s:=620111) [260,257,263,273] (by decide +kernel))
    (of_tiles (s:=621164) [257,256,260,259] (by decide +kernel)))
    (@join 622196 1034 1028
    (of_tiles (s:=622196) [259,256,257,262] (by decide +kernel))
    (of_tiles (s:=623230) [256,256,260,256] (by decide +kernel))))
    (@join 624258 2052 2073
    (@join 624258 1027 1025
    (of_tiles (s:=624258) [256,256,259,256] (by decide +kernel))
    (of_tiles (s:=625285) [257,256,256,256] (by decide +kernel)))
    (@join 626310 1029 1044
    (of_tiles (s:=626310) [259,256,256,258] (by decide +kernel))
    (of_tiles (s:=627339) [263,263,262,256] (by decide +kernel)))))))
    (@join 628383 16553 16553
    (@join 628383 8270 8283
    (@join 628383 4128 4142
    (@join 628383 2058 2070
    (@join 628383 1029 1029
    (of_tiles (s:=628383) [260,256,257,256] (by decide +kernel))
    (of_tiles (s:=629412) [259,258,256,256] (by decide +kernel)))
    (@join 630441 1034 1036
    (of_tiles (s:=630441) [260,257,258,259] (by decide +kernel))
    (of_tiles (s:=631475) [256,257,267,256] (by decide +kernel))))
    (@join 632511 2073 2069
    (@join 632511 1032 1041
    (of_tiles (s:=632511) [257,256,262,257] (by decide +kernel))
    (of_tiles (s:=633543) [259,256,266,260] (by decide +kernel)))
    (@join 634584 1033 1036
    (of_tiles (s:=634584) [256,264,256,257] (by decide +kernel))
    (of_tiles (s:=635617) [261,257,262,256] (by decide +kernel)))))
    (@join 636653 4130 4153
    (@join 636653 2057 2073
    (@join 636653 1029 1028
    (of_tiles (s:=636653) [259,258,256,256] (by decide +kernel))
    (of_tiles (s:=637682) [256,260,256,256] (by decide +kernel)))
    (@join 638710 1035 1038
    (of_tiles (s:=638710) [256,258,259,262] (by decide +kernel))
    (of_tiles (s:=639745) [261,261,260,256] (by decide +kernel))))
    (@join 640783 2074 2079
    (@join 640783 1029 1045
    (of_tiles (s:=640783) [261,256,256,256] (by decide +kernel))
    (of_tiles (s:=641812) [261,259,269,256] (by decide +kernel)))
    (@join 642857 1047 1032
    (of_tiles (s:=642857) [256,260,270,261] (by decide +kernel))
    (of_tiles (s:=643904) [256,259,261,256] (by decide +kernel))))))
    (@join 644936 8264 8289
    (@join 644936 4131 4133
    (@join 644936 2062 2069
    (@join 644936 1032 1030
    (of_tiles (s:=644936) [256,258,261,257] (by decide +kernel))
    (of_tiles (s:=645968) [256,260,256,258] (by decide +kernel)))
    (@join 646998 1032 1037
    (of_tiles (s:=646998) [256,259,261,256] (by decide +kernel))
    (of_tiles (s:=648030) [256,258,256,267] (by decide +kernel))))
    (@join 649067 2068 2065
    (@join 649067 1038 1030
    (of_tiles (s:=649067) [258,262,258,260] (by decide +kernel))
    (of_tiles (s:=650105) [259,256,259,256] (by decide +kernel)))
    (@join 651135 1037 1028
    (of_tiles (s:=651135) [258,259,257,263] (by decide +kernel))
    (of_tiles (s:=652172) [257,259,256,256] (by decide +kernel)))))
    (@join 653200 4149 4140
    (@join 653200 2082 2067
    (@join 653200 1041 1041
    (of_tiles (s:=653200) [256,269,256,260] (by decide +kernel))
    (of_tiles (s:=654241) [260,259,261,261] (by decide +kernel)))
    (@join 655282 1030 1037
    (of_tiles (s:=655282) [257,257,260,256] (by decide +kernel))
    (of_tiles (s:=656312) [256,261,259,261] (by decide +kernel))))
    (@join 657349 2077 2063
    (@join 657349 1034 1043
    (of_tiles (s:=657349) [262,258,258,256] (by decide +kernel))
    (of_tiles (s:=658383) [260,263,261,259] (by decide +kernel)))
    (@join 659426 1034 1029
    (of_tiles (s:=659426) [260,256,261,257] (by decide +kernel))
    (of_tiles (s:=660460) [256,257,260,256] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles661489 : Block 661489 132286 :=
  (@join 661489 66169 66117
    (@join 661489 33071 33098
    (@join 661489 16508 16563
    (@join 661489 8271 8237
    (@join 661489 4130 4141
    (@join 661489 2058 2072
    (@join 661489 1028 1030
    (of_tiles (s:=661489) [257,259,256,256] (by decide +kernel))
    (of_tiles (s:=662517) [258,259,256,257] (by decide +kernel)))
    (@join 663547 1041 1031
    (of_tiles (s:=663547) [263,257,259,262] (by decide +kernel))
    (of_tiles (s:=664588) [256,257,256,262] (by decide +kernel))))
    (@join 665619 2065 2076
    (@join 665619 1029 1036
    (of_tiles (s:=665619) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=666648) [265,256,259,256] (by decide +kernel)))
    (@join 667684 1036 1040
    (of_tiles (s:=667684) [264,256,260,256] (by decide +kernel))
    (of_tiles (s:=668720) [257,257,256,270] (by decide +kernel)))))
    (@join 669760 4122 4115
    (@join 669760 2058 2064
    (@join 669760 1029 1029
    (of_tiles (s:=669760) [261,256,256,256] (by decide +kernel))
    (of_tiles (s:=670789) [258,256,259,256] (by decide +kernel)))
    (@join 671818 1034 1030
    (of_tiles (s:=671818) [260,259,259,256] (by decide +kernel))
    (of_tiles (s:=672852) [257,256,260,257] (by decide +kernel))))
    (@join 673882 2057 2058
    (@join 673882 1028 1029
    (of_tiles (s:=673882) [256,258,256,258] (by decide +kernel))
    (of_tiles (s:=674910) [256,257,260,256] (by decide +kernel)))
    (@join 675939 1029 1029
    (of_tiles (s:=675939) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=676968) [256,260,256,257] (by decide +kernel))))))
    (@join 677997 8297 8266
    (@join 677997 4128 4169
    (@join 677997 2073 2055
    (@join 677997 1027 1046
    (of_tiles (s:=677997) [256,258,256,257] (by decide +kernel))
    (of_tiles (s:=679024) [262,256,265,263] (by decide +kernel)))
    (@join 680070 1028 1027
    (of_tiles (s:=680070) [256,258,256,258] (by decide +kernel))
    (of_tiles (s:=681098) [256,256,256,259] (by decide +kernel))))
    (@join 682125 2079 2090
    (@join 682125 1049 1030
    (of_tiles (s:=682125) [256,262,275,256] (by decide +kernel))
    (of_tiles (s:=683174) [260,257,256,257] (by decide +kernel)))
    (@join 684204 1060 1030
    (of_tiles (s:=684204) [263,266,259,272] (by decide +kernel))
    (of_tiles (s:=685264) [262,256,256,256] (by decide +kernel)))))
    (@join 686294 4121 4145
    (@join 686294 2058 2063
    (@join 686294 1027 1031
    (of_tiles (s:=686294) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=687321) [256,256,261,258] (by decide +kernel)))
    (@join 688352 1035 1028
    (of_tiles (s:=688352) [259,259,261,256] (by decide +kernel))
    (of_tiles (s:=689387) [256,258,258,256] (by decide +kernel))))
    (@join 690415 2083 2062
    (@join 690415 1043 1040
    (of_tiles (s:=690415) [264,256,264,259] (by decide +kernel))
    (of_tiles (s:=691458) [256,258,263,263] (by decide +kernel)))
    (@join 692498 1026 1036
    (of_tiles (s:=692498) [256,258,256,256] (by decide +kernel))
    (of_tiles (s:=693524) [258,260,262,256] (by decide +kernel)))))))
    (@join 694560 16544 16554
    (@join 694560 8280 8264
    (@join 694560 4133 4147
    (@join 694560 2068 2065
    (@join 694560 1037 1031
    (of_tiles (s:=694560) [260,262,257,258] (by decide +kernel))
    (of_tiles (s:=695597) [258,256,261,256] (by decide +kernel)))
    (@join 696628 1030 1035
    (of_tiles (s:=696628) [256,256,261,257] (by decide +kernel))
    (of_tiles (s:=697658) [262,256,259,258] (by decide +kernel))))
    (@join 698693 2068 2079
    (@join 698693 1035 1033
    (of_tiles (s:=698693) [256,256,261,262] (by decide +kernel))
    (of_tiles (s:=699728) [257,256,264,256] (by decide +kernel)))
    (@join 700761 1037 1042
    (of_tiles (s:=700761) [259,266,256,256] (by decide +kernel))
    (of_tiles (s:=701798) [261,256,261,264] (by decide +kernel)))))
    (@join 702840 4130 4134
    (@join 702840 2065 2065
    (@join 702840 1032 1033
    (of_tiles (s:=702840) [263,256,256,257] (by decide +kernel))
    (of_tiles (s:=703872) [260,256,258,259] (by decide +kernel)))
    (@join 704905 1029 1036
    (of_tiles (s:=704905) [256,256,258,259] (by decide +kernel))
    (of_tiles (s:=705934) [267,256,257,256] (by decide +kernel))))
    (@join 706970 2060 2074
    (@join 706970 1029 1031
    (of_tiles (s:=706970) [257,257,256,259] (by decide +kernel))
    (of_tiles (s:=707999) [256,258,258,259] (by decide +kernel)))
    (@join 709030 1043 1031
    (of_tiles (s:=709030) [257,269,258,259] (by decide +kernel))
    (of_tiles (s:=710073) [258,259,258,256] (by decide +kernel))))))
    (@join 711104 8278 8276
    (@join 711104 4147 4131
    (@join 711104 2065 2082
    (@join 711104 1037 1028
    (of_tiles (s:=711104) [264,260,256,257] (by decide +kernel))
    (of_tiles (s:=712141) [257,259,256,256] (by decide +kernel)))
    (@join 713169 1042 1040
    (of_tiles (s:=713169) [256,260,266,260] (by decide +kernel))
    (of_tiles (s:=714211) [257,263,264,256] (by decide +kernel))))
    (@join 715251 2067 2064
    (@join 715251 1030 1037
    (of_tiles (s:=715251) [256,257,260,257] (by decide +kernel))
    (of_tiles (s:=716281) [256,268,257,256] (by decide +kernel)))
    (@join 717318 1034 1030
    (of_tiles (s:=717318) [260,257,256,261] (by decide +kernel))
    (of_tiles (s:=718352) [257,256,260,257] (by decide +kernel)))))
    (@join 719382 4139 4137
    (@join 719382 2060 2079
    (@join 719382 1030 1030
    (of_tiles (s:=719382) [256,261,257,256] (by decide +kernel))
    (of_tiles (s:=720412) [258,256,256,260] (by decide +kernel)))
    (@join 721442 1044 1035
    (of_tiles (s:=721442) [268,259,261,256] (by decide +kernel))
    (of_tiles (s:=722486) [259,258,256,262] (by decide +kernel))))
    (@join 723521 2065 2072
    (@join 723521 1031 1034
    (of_tiles (s:=723521) [258,260,257,256] (by decide +kernel))
    (of_tiles (s:=724552) [256,260,256,262] (by decide +kernel)))
    (@join 725586 1036 1036
    (of_tiles (s:=725586) [257,256,256,267] (by decide +kernel))
    (of_tiles (s:=726622) [256,266,256,258] (by decide +kernel))))))))
    (@join 727658 33065 33052
    (@join 727658 16543 16522
    (@join 727658 8279 8264
    (@join 727658 4129 4150
    (@join 727658 2074 2055
    (@join 727658 1035 1039
    (of_tiles (s:=727658) [257,256,266,256] (by decide +kernel))
    (of_tiles (s:=728693) [260,257,266,256] (by decide +kernel)))
    (@join 729732 1026 1029
    (of_tiles (s:=729732) [258,256,256,256] (by decide +kernel))
    (of_tiles (s:=730758) [259,257,257,256] (by decide +kernel))))
    (@join 731787 2065 2085
    (@join 731787 1034 1031
    (of_tiles (s:=731787) [260,257,261,256] (by decide +kernel))
    (of_tiles (s:=732821) [256,256,263,256] (by decide +kernel)))
    (@join 733852 1036 1049
    (of_tiles (s:=733852) [260,256,259,261] (by decide +kernel))
    (of_tiles (s:=734888) [264,259,259,267] (by decide +kernel)))))
    (@join 735937 4146 4118
    (@join 735937 2068 2078
    (@join 735937 1031 1037
    (of_tiles (s:=735937) [256,258,257,260] (by decide +kernel))
    (of_tiles (s:=736968) [256,261,258,262] (by decide +kernel)))
    (@join 738005 1030 1048
    (of_tiles (s:=738005) [256,260,257,257] (by decide +kernel))
    (of_tiles (s:=739035) [265,258,256,269] (by decide +kernel))))
    (@join 740083 2058 2060
    (@join 740083 1027 1031
    (of_tiles (s:=740083) [256,256,259,256] (by decide +kernel))
    (of_tiles (s:=741110) [260,258,256,257] (by decide +kernel)))
    (@join 742141 1034 1026
    (of_tiles (s:=742141) [261,256,261,256] (by decide +kernel))
    (of_tiles (s:=743175) [256,258,256,256] (by decide +kernel))))))
    (@join 744201 8265 8257
    (@join 744201 4146 4119
    (@join 744201 2075 2071
    (@join 744201 1035 1040
    (of_tiles (s:=744201) [258,256,265,256] (by decide +kernel))
    (of_tiles (s:=745236) [260,264,260,256] (by decide +kernel)))
    (@join 746276 1040 1031
    (of_tiles (s:=746276) [258,259,262,261] (by decide +kernel))
    (of_tiles (s:=747316) [259,258,258,256] (by decide +kernel))))
    (@join 748347 2062 2057
    (@join 748347 1034 1028
    (of_tiles (s:=748347) [261,259,258,256] (by decide +kernel))
    (of_tiles (s:=749381) [259,256,257,256] (by decide +kernel)))
    (@join 750409 1030 1027
    (of_tiles (s:=750409) [256,262,256,256] (by decide +kernel))
    (of_tiles (s:=751439) [258,256,256,257] (by decide +kernel)))))
    (@join 752466 4137 4120
    (@join 752466 2063 2074
    (@join 752466 1029 1034
    (of_tiles (s:=752466) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=753495) [256,260,262,256] (by decide +kernel)))
    (@join 754529 1029 1045
    (of_tiles (s:=754529) [261,256,256,256] (by decide +kernel))
    (of_tiles (s:=755558) [268,256,261,260] (by decide +kernel))))
    (@join 756603 2059 2061
    (@join 756603 1028 1031
    (of_tiles (s:=756603) [257,256,259,256] (by decide +kernel))
    (of_tiles (s:=757631) [258,256,259,258] (by decide +kernel)))
    (@join 758662 1035 1026
    (of_tiles (s:=758662) [256,259,258,262] (by decide +kernel))
    (of_tiles (s:=759697) [257,256,257,256] (by decide +kernel)))))))
    (@join 760723 16538 16514
    (@join 760723 8277 8261
    (@join 760723 4149 4128
    (@join 760723 2086 2063
    (@join 760723 1038 1048
    (of_tiles (s:=760723) [266,256,258,258] (by decide +kernel))
    (of_tiles (s:=761761) [268,256,258,266] (by decide +kernel)))
    (@join 762809 1029 1034
    (of_tiles (s:=762809) [256,259,258,256] (by decide +kernel))
    (of_tiles (s:=763838) [261,259,258,256] (by decide +kernel))))
    (@join 764872 2067 2061
    (@join 764872 1036 1031
    (of_tiles (s:=764872) [258,256,263,259] (by decide +kernel))
    (of_tiles (s:=765908) [258,256,256,261] (by decide +kernel)))
    (@join 766939 1027 1034
    (of_tiles (s:=766939) [257,257,257,256] (by decide +kernel))
    (of_tiles (s:=767966) [257,257,260,260] (by decide +kernel)))))
    (@join 769000 4139 4122
    (@join 769000 2062 2077
    (@join 769000 1033 1029
    (of_tiles (s:=769000) [257,256,264,256] (by decide +kernel))
    (of_tiles (s:=770033) [257,256,260,256] (by decide +kernel)))
    (@join 771062 1034 1043
    (of_tiles (s:=771062) [256,262,257,259] (by decide +kernel))
    (of_tiles (s:=772096) [256,264,262,261] (by decide +kernel))))
    (@join 773139 2068 2054
    (@join 773139 1034 1034
    (of_tiles (s:=773139) [265,256,256,257] (by decide +kernel))
    (of_tiles (s:=774173) [256,262,256,260] (by decide +kernel)))
    (@join 775207 1025 1029
    (of_tiles (s:=775207) [256,257,256,256] (by decide +kernel))
    (of_tiles (s:=776232) [256,260,257,256] (by decide +kernel))))))
    (@join 777261 8249 8265
    (@join 777261 4127 4122
    (@join 777261 2063 2064
    (@join 777261 1036 1027
    (of_tiles (s:=777261) [258,256,264,258] (by decide +kernel))
    (of_tiles (s:=778297) [256,259,256,256] (by decide +kernel)))
    (@join 779324 1035 1029
    (of_tiles (s:=779324) [262,256,257,260] (by decide +kernel))
    (of_tiles (s:=780359) [256,258,256,259] (by decide +kernel))))
    (@join 781388 2059 2063
    (@join 781388 1028 1031
    (of_tiles (s:=781388) [258,256,258,256] (by decide +kernel))
    (of_tiles (s:=782416) [257,256,257,261] (by decide +kernel)))
    (@join 783447 1035 1028
    (of_tiles (s:=783447) [260,256,257,262] (by decide +kernel))
    (of_tiles (s:=784482) [256,258,258,256] (by decide +kernel)))))
    (@join 785510 4131 4134
    (@join 785510 2066 2065
    (@join 785510 1037 1029
    (of_tiles (s:=785510) [264,256,258,259] (by decide +kernel))
    (of_tiles (s:=786547) [256,258,256,259] (by decide +kernel)))
    (@join 787576 1028 1037
    (of_tiles (s:=787576) [258,256,258,256] (by decide +kernel))
    (of_tiles (s:=788604) [266,256,256,259] (by decide +kernel))))
    (@join 789641 2076 2058
    (@join 789641 1036 1040
    (of_tiles (s:=789641) [256,264,259,257] (by decide +kernel))
    (of_tiles (s:=790677) [256,258,265,261] (by decide +kernel)))
    (@join 791717 1029 1029
    (of_tiles (s:=791717) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=792746) [256,258,256,259] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles793775 : Block 793775 132386 :=
  (@join 793775 66241 66145
    (@join 793775 33084 33157
    (@join 793775 16554 16530
    (@join 793775 8271 8283
    (@join 793775 4147 4124
    (@join 793775 2091 2056
    (@join 793775 1034 1057
    (of_tiles (s:=793775) [256,260,257,261] (by decide +kernel))
    (of_tiles (s:=794809) [256,257,273,271] (by decide +kernel)))
    (@join 795866 1027 1029
    (of_tiles (s:=795866) [256,256,259,256] (by decide +kernel))
    (of_tiles (s:=796893) [256,256,260,257] (by decide +kernel))))
    (@join 797922 2060 2064
    (@join 797922 1028 1032
    (of_tiles (s:=797922) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=798950) [262,257,256,257] (by decide +kernel)))
    (@join 799982 1028 1036
    (of_tiles (s:=799982) [260,256,256,256] (by decide +kernel))
    (of_tiles (s:=801010) [259,257,264,256] (by decide +kernel)))))
    (@join 802046 4137 4146
    (@join 802046 2071 2066
    (@join 802046 1029 1042
    (of_tiles (s:=802046) [259,258,256,256] (by decide +kernel))
    (of_tiles (s:=803075) [269,257,257,259] (by decide +kernel)))
    (@join 804117 1032 1034
    (of_tiles (s:=804117) [262,258,256,256] (by decide +kernel))
    (of_tiles (s:=805149) [256,263,256,259] (by decide +kernel))))
    (@join 806183 2082 2064
    (@join 806183 1041 1041
    (of_tiles (s:=806183) [257,257,266,261] (by decide +kernel))
    (of_tiles (s:=807224) [259,263,260,259] (by decide +kernel)))
    (@join 808265 1038 1026
    (of_tiles (s:=808265) [257,261,257,263] (by decide +kernel))
    (of_tiles (s:=809303) [256,256,256,258] (by decide +kernel))))))
    (@join 810329 8272 8258
    (@join 810329 4134 4138
    (@join 810329 2068 2066
    (@join 810329 1037 1031
    (of_tiles (s:=810329) [256,259,266,256] (by decide +kernel))
    (of_tiles (s:=811366) [258,256,256,261] (by decide +kernel)))
    (@join 812397 1039 1027
    (of_tiles (s:=812397) [262,257,256,264] (by decide +kernel))
    (of_tiles (s:=813436) [256,259,256,256] (by decide +kernel))))
    (@join 814463 2071 2067
    (@join 814463 1038 1033
    (of_tiles (s:=814463) [268,256,257,257] (by decide +kernel))
    (of_tiles (s:=815501) [257,259,256,261] (by decide +kernel)))
    (@join 816534 1036 1031
    (of_tiles (s:=816534) [257,263,260,256] (by decide +kernel))
    (of_tiles (s:=817570) [256,258,257,260] (by decide +kernel)))))
    (@join 818601 4125 4133
    (@join 818601 2061 2064
    (@join 818601 1031 1030
    (of_tiles (s:=818601) [257,260,256,258] (by decide +kernel))
    (of_tiles (s:=819632) [256,256,261,257] (by decide +kernel)))
    (@join 820662 1033 1031
    (of_tiles (s:=820662) [258,258,256,261] (by decide +kernel))
    (of_tiles (s:=821695) [259,258,256,258] (by decide +kernel))))
    (@join 822726 2073 2060
    (@join 822726 1034 1039
    (of_tiles (s:=822726) [256,256,261,261] (by decide +kernel))
    (of_tiles (s:=823760) [264,262,256,257] (by decide +kernel)))
    (@join 824799 1029 1031
    (of_tiles (s:=824799) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=825828) [257,258,260,256] (by decide +kernel)))))))
    (@join 826859 16556 16601
    (@join 826859 8290 8266
    (@join 826859 4147 4143
    (@join 826859 2068 2079
    (@join 826859 1034 1034
    (of_tiles (s:=826859) [259,262,256,257] (by decide +kernel))
    (of_tiles (s:=827893) [256,264,257,257] (by decide +kernel)))
    (@join 828927 1038 1041
    (of_tiles (s:=828927) [256,257,263,262] (by decide +kernel))
    (of_tiles (s:=829965) [271,257,256,257] (by decide +kernel))))
    (@join 831006 2063 2080
    (@join 831006 1034 1029
    (of_tiles (s:=831006) [256,261,260,257] (by decide +kernel))
    (of_tiles (s:=832040) [256,256,261,256] (by decide +kernel)))
    (@join 833069 1040 1040
    (of_tiles (s:=833069) [261,256,264,259] (by decide +kernel))
    (of_tiles (s:=834109) [268,257,256,259] (by decide +kernel)))))
    (@join 835149 4124 4142
    (@join 835149 2059 2065
    (@join 835149 1032 1027
    (of_tiles (s:=835149) [258,256,261,257] (by decide +kernel))
    (of_tiles (s:=836181) [256,257,257,257] (by decide +kernel)))
    (@join 837208 1030 1035
    (of_tiles (s:=837208) [256,257,256,261] (by decide +kernel))
    (of_tiles (s:=838238) [260,256,257,262] (by decide +kernel))))
    (@join 839273 2067 2075
    (@join 839273 1031 1036
    (of_tiles (s:=839273) [256,262,257,256] (by decide +kernel))
    (of_tiles (s:=840304) [261,262,256,257] (by decide +kernel)))
    (@join 841340 1035 1040
    (of_tiles (s:=841340) [262,256,256,261] (by decide +kernel))
    (of_tiles (s:=842375) [256,267,260,257] (by decide +kernel))))))
    (@join 843415 8304 8297
    (@join 843415 4154 4150
    (@join 843415 2072 2082
    (@join 843415 1037 1035
    (of_tiles (s:=843415) [256,264,261,256] (by decide +kernel))
    (of_tiles (s:=844452) [257,261,260,257] (by decide +kernel)))
    (@join 845487 1035 1047
    (of_tiles (s:=845487) [256,262,259,258] (by decide +kernel))
    (of_tiles (s:=846522) [274,256,256,261] (by decide +kernel))))
    (@join 847569 2061 2089
    (@join 847569 1029 1032
    (of_tiles (s:=847569) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=848598) [256,256,261,259] (by decide +kernel)))
    (@join 849630 1039 1050
    (of_tiles (s:=849630) [260,259,262,258] (by decide +kernel))
    (of_tiles (s:=850669) [274,256,263,257] (by decide +kernel)))))
    (@join 851719 4166 4131
    (@join 851719 2098 2068
    (@join 851719 1043 1055
    (of_tiles (s:=851719) [270,256,258,259] (by decide +kernel))
    (of_tiles (s:=852762) [256,271,272,256] (by decide +kernel)))
    (@join 853817 1032 1036
    (of_tiles (s:=853817) [259,259,256,258] (by decide +kernel))
    (of_tiles (s:=854849) [256,260,262,258] (by decide +kernel))))
    (@join 855885 2061 2070
    (@join 855885 1027 1034
    (of_tiles (s:=855885) [256,256,257,258] (by decide +kernel))
    (of_tiles (s:=856912) [264,256,256,258] (by decide +kernel)))
    (@join 857946 1031 1039
    (of_tiles (s:=857946) [257,256,262,256] (by decide +kernel))
    (of_tiles (s:=858977) [260,256,257,266] (by decide +kernel))))))))
    (@join 860016 33075 33070
    (@join 860016 16546 16529
    (@join 860016 8269 8277
    (@join 860016 4128 4141
    (@join 860016 2063 2065
    (@join 860016 1027 1036
    (of_tiles (s:=860016) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=861043) [257,262,260,257] (by decide +kernel)))
    (@join 862079 1031 1034
    (of_tiles (s:=862079) [256,256,256,263] (by decide +kernel))
    (of_tiles (s:=863110) [261,256,258,259] (by decide +kernel))))
    (@join 864144 2081 2060
    (@join 864144 1033 1048
    (of_tiles (s:=864144) [256,264,256,257] (by decide +kernel))
    (of_tiles (s:=865177) [268,267,257,256] (by decide +kernel)))
    (@join 866225 1032 1028
    (of_tiles (s:=866225) [257,256,256,263] (by decide +kernel))
    (of_tiles (s:=867257) [256,258,256,258] (by decide +kernel)))))
    (@join 868285 4142 4135
    (@join 868285 2073 2069
    (@join 868285 1038 1035
    (of_tiles (s:=868285) [256,265,261,256] (by decide +kernel))
    (of_tiles (s:=869323) [257,259,259,260] (by decide +kernel)))
    (@join 870358 1029 1040
    (of_tiles (s:=870358) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=871387) [256,257,271,256] (by decide +kernel))))
    (@join 872427 2063 2072
    (@join 872427 1028 1035
    (of_tiles (s:=872427) [258,256,256,258] (by decide +kernel))
    (of_tiles (s:=873455) [264,258,256,257] (by decide +kernel)))
    (@join 874490 1038 1034
    (of_tiles (s:=874490) [258,259,259,262] (by decide +kernel))
    (of_tiles (s:=875528) [257,259,256,262] (by decide +kernel))))))
    (@join 876562 8272 8257
    (@join 876562 4132 4140
    (@join 876562 2066 2066
    (@join 876562 1030 1036
    (of_tiles (s:=876562) [257,256,257,260] (by decide +kernel))
    (of_tiles (s:=877592) [257,264,256,259] (by decide +kernel)))
    (@join 878628 1026 1040
    (of_tiles (s:=878628) [256,256,256,258] (by decide +kernel))
    (of_tiles (s:=879654) [266,256,256,262] (by decide +kernel))))
    (@join 880694 2061 2079
    (@join 880694 1031 1030
    (of_tiles (s:=880694) [257,256,256,262] (by decide +kernel))
    (of_tiles (s:=881725) [260,256,257,257] (by decide +kernel)))
    (@join 882755 1045 1034
    (of_tiles (s:=882755) [265,256,258,266] (by decide +kernel))
    (of_tiles (s:=883800) [259,256,259,260] (by decide +kernel)))))
    (@join 884834 4123 4134
    (@join 884834 2060 2063
    (@join 884834 1029 1031
    (of_tiles (s:=884834) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=885863) [258,260,256,257] (by decide +kernel)))
    (@join 886894 1034 1029
    (of_tiles (s:=886894) [259,256,259,260] (by decide +kernel))
    (of_tiles (s:=887928) [256,257,260,256] (by decide +kernel))))
    (@join 888957 2059 2075
    (@join 888957 1029 1030
    (of_tiles (s:=888957) [258,259,256,256] (by decide +kernel))
    (of_tiles (s:=889986) [258,257,257,258] (by decide +kernel)))
    (@join 891016 1029 1046
    (of_tiles (s:=891016) [260,257,256,256] (by decide +kernel))
    (of_tiles (s:=892045) [260,257,256,273] (by decide +kernel)))))))
    (@join 893091 16522 16548
    (@join 893091 8274 8248
    (@join 893091 4147 4127
    (@join 893091 2084 2063
    (@join 893091 1036 1048
    (of_tiles (s:=893091) [259,258,260,259] (by decide +kernel))
    (of_tiles (s:=894127) [264,258,259,267] (by decide +kernel)))
    (@join 895175 1035 1028
    (of_tiles (s:=895175) [256,260,260,259] (by decide +kernel))
    (of_tiles (s:=896210) [258,256,258,256] (by decide +kernel))))
    (@join 897238 2065 2062
    (@join 897238 1033 1032
    (of_tiles (s:=897238) [260,260,257,256] (by decide +kernel))
    (of_tiles (s:=898271) [258,256,256,262] (by decide +kernel)))
    (@join 899303 1026 1036
    (of_tiles (s:=899303) [256,256,257,257] (by decide +kernel))
    (of_tiles (s:=900329) [263,260,257,256] (by decide +kernel)))))
    (@join 901365 4118 4130
    (@join 901365 2058 2060
    (@join 901365 1032 1026
    (of_tiles (s:=901365) [257,257,260,258] (by decide +kernel))
    (of_tiles (s:=902397) [256,257,256,257] (by decide +kernel)))
    (@join 903423 1033 1027
    (of_tiles (s:=903423) [256,265,256,256] (by decide +kernel))
    (of_tiles (s:=904456) [257,257,257,256] (by decide +kernel))))
    (@join 905483 2070 2060
    (@join 905483 1034 1036
    (of_tiles (s:=905483) [262,257,256,259] (by decide +kernel))
    (of_tiles (s:=906517) [257,257,266,256] (by decide +kernel)))
    (@join 907553 1031 1029
    (of_tiles (s:=907553) [258,256,256,261] (by decide +kernel))
    (of_tiles (s:=908584) [256,258,256,259] (by decide +kernel))))))
    (@join 909613 8274 8274
    (@join 909613 4131 4143
    (@join 909613 2065 2066
    (@join 909613 1034 1031
    (of_tiles (s:=909613) [261,258,259,256] (by decide +kernel))
    (of_tiles (s:=910647) [256,258,260,257] (by decide +kernel)))
    (@join 911678 1029 1037
    (of_tiles (s:=911678) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=912707) [261,259,260,257] (by decide +kernel))))
    (@join 913744 2067 2076
    (@join 913744 1038 1029
    (of_tiles (s:=913744) [262,256,260,260] (by decide +kernel))
    (of_tiles (s:=914782) [256,259,256,258] (by decide +kernel)))
    (@join 915811 1044 1032
    (of_tiles (s:=915811) [261,256,264,263] (by decide +kernel))
    (of_tiles (s:=916855) [256,256,259,261] (by decide +kernel)))))
    (@join 917887 4142 4132
    (@join 917887 2072 2070
    (@join 917887 1039 1033
    (of_tiles (s:=917887) [266,256,257,260] (by decide +kernel))
    (of_tiles (s:=918926) [256,259,261,257] (by decide +kernel)))
    (@join 919959 1033 1037
    (of_tiles (s:=919959) [260,256,256,261] (by decide +kernel))
    (of_tiles (s:=920992) [256,258,261,262] (by decide +kernel))))
    (@join 922029 2074 2058
    (@join 922029 1040 1034
    (of_tiles (s:=922029) [259,268,257,256] (by decide +kernel))
    (of_tiles (s:=923069) [260,257,256,261] (by decide +kernel)))
    (@join 924103 1027 1031
    (of_tiles (s:=924103) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=925130) [257,256,257,261] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles926161 : Block 926161 132405 :=
  (@join 926161 66204 66201
    (@join 926161 33065 33139
    (@join 926161 16531 16534
    (@join 926161 8283 8248
    (@join 926161 4149 4134
    (@join 926161 2066 2083
    (@join 926161 1032 1034
    (of_tiles (s:=926161) [256,260,256,260] (by decide +kernel))
    (of_tiles (s:=927193) [261,256,259,258] (by decide +kernel)))
    (@join 928227 1045 1038
    (of_tiles (s:=928227) [256,261,268,260] (by decide +kernel))
    (of_tiles (s:=929272) [258,264,260,256] (by decide +kernel))))
    (@join 930310 2065 2069
    (@join 930310 1031 1034
    (of_tiles (s:=930310) [257,259,256,259] (by decide +kernel))
    (of_tiles (s:=931341) [260,256,257,261] (by decide +kernel)))
    (@join 932375 1028 1041
    (of_tiles (s:=932375) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=933403) [258,261,262,260] (by decide +kernel)))))
    (@join 934444 4128 4120
    (@join 934444 2058 2070
    (@join 934444 1027 1031
    (of_tiles (s:=934444) [257,256,256,258] (by decide +kernel))
    (of_tiles (s:=935471) [260,256,257,258] (by decide +kernel)))
    (@join 936502 1035 1035
    (of_tiles (s:=936502) [267,256,256,256] (by decide +kernel))
    (of_tiles (s:=937537) [261,258,260,256] (by decide +kernel))))
    (@join 938572 2058 2062
    (@join 938572 1026 1032
    (of_tiles (s:=938572) [257,256,257,256] (by decide +kernel))
    (of_tiles (s:=939598) [256,258,262,256] (by decide +kernel)))
    (@join 940630 1029 1033
    (of_tiles (s:=940630) [260,256,257,256] (by decide +kernel))
    (of_tiles (s:=941659) [260,259,258,256] (by decide +kernel))))))
    (@join 942692 8264 8270
    (@join 942692 4141 4123
    (@join 942692 2061 2080
    (@join 942692 1025 1036
    (of_tiles (s:=942692) [256,256,256,257] (by decide +kernel))
    (of_tiles (s:=943717) [260,258,262,256] (by decide +kernel)))
    (@join 944753 1044 1036
    (of_tiles (s:=944753) [260,256,261,267] (by decide +kernel))
    (of_tiles (s:=945797) [256,256,264,260] (by decide +kernel))))
    (@join 946833 2060 2063
    (@join 946833 1029 1031
    (of_tiles (s:=946833) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=947862) [256,256,262,257] (by decide +kernel)))
    (@join 948893 1026 1037
    (of_tiles (s:=948893) [257,256,257,256] (by decide +kernel))
    (of_tiles (s:=949919) [264,257,258,258] (by decide +kernel)))))
    (@join 950956 4141 4129
    (@join 950956 2076 2065
    (@join 950956 1035 1041
    (of_tiles (s:=950956) [256,256,260,263] (by decide +kernel))
    (of_tiles (s:=951991) [260,262,258,261] (by decide +kernel)))
    (@join 953032 1035 1030
    (of_tiles (s:=953032) [264,257,258,256] (by decide +kernel))
    (of_tiles (s:=954067) [256,262,256,256] (by decide +kernel))))
    (@join 955097 2061 2068
    (@join 955097 1027 1034
    (of_tiles (s:=955097) [256,258,256,257] (by decide +kernel))
    (of_tiles (s:=956124) [256,262,257,259] (by decide +kernel)))
    (@join 957158 1033 1035
    (of_tiles (s:=957158) [256,265,256,256] (by decide +kernel))
    (of_tiles (s:=958191) [256,262,257,260] (by decide +kernel)))))))
    (@join 959226 16582 16557
    (@join 959226 8282 8300
    (@join 959226 4141 4141
    (@join 959226 2078 2063
    (@join 959226 1030 1048
    (of_tiles (s:=959226) [256,258,260,256] (by decide +kernel))
    (of_tiles (s:=960256) [269,256,265,258] (by decide +kernel)))
    (@join 961304 1028 1035
    (of_tiles (s:=961304) [258,257,257,256] (by decide +kernel))
    (of_tiles (s:=962332) [260,261,256,258] (by decide +kernel))))
    (@join 963367 2073 2068
    (@join 963367 1036 1037
    (of_tiles (s:=963367) [256,268,256,256] (by decide +kernel))
    (of_tiles (s:=964403) [265,257,257,258] (by decide +kernel)))
    (@join 965440 1034 1034
    (of_tiles (s:=965440) [262,258,256,258] (by decide +kernel))
    (of_tiles (s:=966474) [266,256,256,256] (by decide +kernel)))))
    (@join 967508 4149 4151
    (@join 967508 2077 2072
    (@join 967508 1040 1037
    (of_tiles (s:=967508) [259,256,264,261] (by decide +kernel))
    (of_tiles (s:=968548) [258,256,261,262] (by decide +kernel)))
    (@join 969585 1042 1030
    (of_tiles (s:=969585) [258,269,257,258] (by decide +kernel))
    (of_tiles (s:=970627) [260,256,257,257] (by decide +kernel))))
    (@join 971657 2077 2074
    (@join 971657 1040 1037
    (of_tiles (s:=971657) [257,256,259,268] (by decide +kernel))
    (of_tiles (s:=972697) [264,256,258,259] (by decide +kernel)))
    (@join 973734 1032 1042
    (of_tiles (s:=973734) [256,264,256,256] (by decide +kernel))
    (of_tiles (s:=974766) [256,261,266,259] (by decide +kernel))))))
    (@join 975808 8260 8297
    (@join 975808 4117 4143
    (@join 975808 2056 2061
    (@join 975808 1029 1027
    (of_tiles (s:=975808) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=976837) [257,256,258,256] (by decide +kernel)))
    (@join 977864 1031 1030
    (of_tiles (s:=977864) [256,258,257,260] (by decide +kernel))
    (of_tiles (s:=978895) [256,262,256,256] (by decide +kernel))))
    (@join 979925 2084 2059
    (@join 979925 1050 1034
    (of_tiles (s:=979925) [257,267,256,270] (by decide +kernel))
    (of_tiles (s:=980975) [256,258,262,258] (by decide +kernel)))
    (@join 982009 1029 1030
    (of_tiles (s:=982009) [259,257,257,256] (by decide +kernel))
    (of_tiles (s:=983038) [260,257,256,257] (by decide +kernel)))))
    (@join 984068 4155 4142
    (@join 984068 2077 2078
    (@join 984068 1048 1029
    (of_tiles (s:=984068) [259,265,260,264] (by decide +kernel))
    (of_tiles (s:=985116) [256,256,261,256] (by decide +kernel)))
    (@join 986145 1036 1042
    (of_tiles (s:=986145) [256,258,266,256] (by decide +kernel))
    (of_tiles (s:=987181) [256,264,256,266] (by decide +kernel))))
    (@join 988223 2080 2062
    (@join 988223 1041 1039
    (of_tiles (s:=988223) [262,257,261,261] (by decide +kernel))
    (of_tiles (s:=989264) [257,264,256,262] (by decide +kernel)))
    (@join 990303 1029 1033
    (of_tiles (s:=990303) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=991332) [256,264,257,256] (by decide +kernel))))))))
    (@join 992365 33094 33107
    (@join 992365 16560 16534
    (@join 992365 8281 8279
    (@join 992365 4148 4133
    (@join 992365 2072 2076
    (@join 992365 1041 1031
    (of_tiles (s:=992365) [258,256,270,257] (by decide +kernel))
    (of_tiles (s:=993406) [257,261,257,256] (by decide +kernel)))
    (@join 994437 1039 1037
    (of_tiles (s:=994437) [261,261,258,259] (by decide +kernel))
    (of_tiles (s:=995476) [256,258,256,267] (by decide +kernel))))
    (@join 996513 2063 2070
    (@join 996513 1030 1033
    (of_tiles (s:=996513) [257,256,257,260] (by decide +kernel))
    (of_tiles (s:=997543) [256,259,259,259] (by decide +kernel)))
    (@join 998576 1033 1037
    (of_tiles (s:=998576) [260,256,261,256] (by decide +kernel))
    (of_tiles (s:=999609) [258,260,263,256] (by decide +kernel)))))
    (@join 1000646 4132 4147
    (@join 1000646 2074 2058
    (@join 1000646 1031 1043
    (of_tiles (s:=1000646) [258,256,259,258] (by decide +kernel))
    (of_tiles (s:=1001677) [261,267,259,256] (by decide +kernel)))
    (@join 1002720 1031 1027
    (of_tiles (s:=1002720) [257,261,256,257] (by decide +kernel))
    (of_tiles (s:=1003751) [258,256,256,257] (by decide +kernel))))
    (@join 1004778 2075 2072
    (@join 1004778 1034 1041
    (of_tiles (s:=1004778) [256,262,256,260] (by decide +kernel))
    (of_tiles (s:=1005812) [256,257,256,272] (by decide +kernel)))
    (@join 1006853 1034 1038
    (of_tiles (s:=1006853) [261,259,258,256] (by decide +kernel))
    (of_tiles (s:=1007887) [260,260,261,257] (by decide +kernel))))))
    (@join 1008925 8281 8253
    (@join 1008925 4143 4138
    (@join 1008925 2074 2069
    (@join 1008925 1034 1040
    (of_tiles (s:=1008925) [256,257,256,265] (by decide +kernel))
    (of_tiles (s:=1009959) [256,256,264,264] (by decide +kernel)))
    (@join 1010999 1035 1034
    (of_tiles (s:=1010999) [259,261,256,259] (by decide +kernel))
    (of_tiles (s:=1012034) [258,256,262,258] (by decide +kernel))))
    (@join 1013068 2065 2073
    (@join 1013068 1034 1031
    (of_tiles (s:=1013068) [260,259,259,256] (by decide +kernel))
    (of_tiles (s:=1014102) [257,256,262,256] (by decide +kernel)))
    (@join 1015133 1036 1037
    (of_tiles (s:=1015133) [260,256,257,263] (by decide +kernel))
    (of_tiles (s:=1016169) [262,256,260,259] (by decide +kernel)))))
    (@join 1017206 4128 4125
    (@join 1017206 2073 2055
    (@join 1017206 1036 1037
    (of_tiles (s:=1017206) [256,264,256,260] (by decide +kernel))
    (of_tiles (s:=1018242) [257,266,256,258] (by decide +kernel)))
    (@join 1019279 1027 1028
    (of_tiles (s:=1019279) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=1020306) [257,257,256,258] (by decide +kernel))))
    (@join 1021334 2067 2058
    (@join 1021334 1035 1032
    (of_tiles (s:=1021334) [259,261,259,256] (by decide +kernel))
    (of_tiles (s:=1022369) [260,256,256,260] (by decide +kernel)))
    (@join 1023401 1027 1031
    (of_tiles (s:=1023401) [256,257,256,258] (by decide +kernel))
    (of_tiles (s:=1024428) [256,257,256,262] (by decide +kernel)))))))
    (@join 1025459 16564 16543
    (@join 1025459 8273 8291
    (@join 1025459 4125 4148
    (@join 1025459 2062 2063
    (@join 1025459 1036 1026
    (of_tiles (s:=1025459) [256,256,258,266] (by decide +kernel))
    (of_tiles (s:=1026495) [256,257,256,257] (by decide +kernel)))
    (@join 1027521 1024 1039
    (of_tiles (s:=1027521) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1028545) [257,268,258,256] (by decide +kernel))))
    (@join 1029584 2074 2074
    (@join 1029584 1031 1043
    (of_tiles (s:=1029584) [259,257,257,258] (by decide +kernel))
    (of_tiles (s:=1030615) [267,256,259,261] (by decide +kernel)))
    (@join 1031658 1044 1030
    (of_tiles (s:=1031658) [260,256,262,266] (by decide +kernel))
    (of_tiles (s:=1032702) [256,256,261,257] (by decide +kernel)))))
    (@join 1033732 4163 4128
    (@join 1033732 2080 2083
    (@join 1033732 1032 1048
    (of_tiles (s:=1033732) [260,256,256,260] (by decide +kernel))
    (of_tiles (s:=1034764) [265,256,260,267] (by decide +kernel)))
    (@join 1035812 1052 1031
    (of_tiles (s:=1035812) [259,259,266,268] (by decide +kernel))
    (of_tiles (s:=1036864) [258,260,256,257] (by decide +kernel))))
    (@join 1037895 2063 2065
    (@join 1037895 1034 1029
    (of_tiles (s:=1037895) [261,258,256,259] (by decide +kernel))
    (of_tiles (s:=1038929) [256,258,256,259] (by decide +kernel)))
    (@join 1039958 1038 1027
    (of_tiles (s:=1039958) [258,258,258,264] (by decide +kernel))
    (of_tiles (s:=1040996) [256,256,256,259] (by decide +kernel))))))
    (@join 1042023 8288 8255
    (@join 1042023 4147 4141
    (@join 1042023 2070 2077
    (@join 1042023 1025 1045
    (of_tiles (s:=1042023) [256,257,256,256] (by decide +kernel))
    (of_tiles (s:=1043048) [263,268,256,258] (by decide +kernel)))
    (@join 1044093 1050 1027
    (of_tiles (s:=1044093) [275,256,260,259] (by decide +kernel))
    (of_tiles (s:=1045143) [256,256,256,259] (by decide +kernel))))
    (@join 1046170 2059 2082
    (@join 1046170 1030 1029
    (of_tiles (s:=1046170) [256,258,256,260] (by decide +kernel))
    (of_tiles (s:=1047200) [260,257,256,256] (by decide +kernel)))
    (@join 1048229 1048 1034
    (of_tiles (s:=1048229) [258,270,256,264] (by decide +kernel))
    (of_tiles (s:=1049277) [260,256,257,261] (by decide +kernel)))))
    (@join 1050311 4123 4132
    (@join 1050311 2067 2056
    (@join 1050311 1039 1028
    (of_tiles (s:=1050311) [256,258,262,263] (by decide +kernel))
    (of_tiles (s:=1051350) [256,259,257,256] (by decide +kernel)))
    (@join 1052378 1029 1027
    (of_tiles (s:=1052378) [256,256,256,261] (by decide +kernel))
    (of_tiles (s:=1053407) [256,256,259,256] (by decide +kernel))))
    (@join 1054434 2067 2065
    (@join 1054434 1038 1029
    (of_tiles (s:=1054434) [257,261,259,261] (by decide +kernel))
    (of_tiles (s:=1055472) [256,257,260,256] (by decide +kernel)))
    (@join 1056501 1031 1034
    (of_tiles (s:=1056501) [256,260,257,258] (by decide +kernel))
    (of_tiles (s:=1057532) [262,258,256,258] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1058566 : Block 1058566 132312 :=
  (@join 1058566 66158 66154
    (@join 1058566 33058 33100
    (@join 1058566 16516 16542
    (@join 1058566 8248 8268
    (@join 1058566 4127 4121
    (@join 1058566 2066 2061
    (@join 1058566 1036 1030
    (of_tiles (s:=1058566) [256,265,258,257] (by decide +kernel))
    (of_tiles (s:=1059602) [257,256,260,257] (by decide +kernel)))
    (@join 1060632 1030 1031
    (of_tiles (s:=1060632) [256,256,262,256] (by decide +kernel))
    (of_tiles (s:=1061662) [260,257,256,258] (by decide +kernel))))
    (@join 1062693 2063 2058
    (@join 1062693 1035 1028
    (of_tiles (s:=1062693) [256,260,260,259] (by decide +kernel))
    (of_tiles (s:=1063728) [259,256,257,256] (by decide +kernel)))
    (@join 1064756 1031 1027
    (of_tiles (s:=1064756) [260,257,256,258] (by decide +kernel))
    (of_tiles (s:=1065787) [256,258,256,257] (by decide +kernel)))))
    (@join 1066814 4140 4128
    (@join 1066814 2068 2072
    (@join 1066814 1034 1034
    (of_tiles (s:=1066814) [260,261,257,256] (by decide +kernel))
    (of_tiles (s:=1067848) [256,257,259,262] (by decide +kernel)))
    (@join 1068882 1034 1038
    (of_tiles (s:=1068882) [257,256,256,265] (by decide +kernel))
    (of_tiles (s:=1069916) [257,256,259,266] (by decide +kernel))))
    (@join 1070954 2061 2067
    (@join 1070954 1032 1029
    (of_tiles (s:=1070954) [259,258,256,259] (by decide +kernel))
    (of_tiles (s:=1071986) [256,258,256,259] (by decide +kernel)))
    (@join 1073015 1028 1039
    (of_tiles (s:=1073015) [256,256,257,259] (by decide +kernel))
    (of_tiles (s:=1074043) [259,260,263,257] (by decide +kernel))))))
    (@join 1075082 8260 8282
    (@join 1075082 4121 4139
    (@join 1075082 2057 2064
    (@join 1075082 1029 1028
    (of_tiles (s:=1075082) [256,257,257,259] (by decide +kernel))
    (of_tiles (s:=1076111) [256,256,260,256] (by decide +kernel)))
    (@join 1077139 1029 1035
    (of_tiles (s:=1077139) [260,257,256,256] (by decide +kernel))
    (of_tiles (s:=1078168) [264,257,257,257] (by decide +kernel))))
    (@join 1079203 2072 2067
    (@join 1079203 1033 1039
    (of_tiles (s:=1079203) [256,257,256,264] (by decide +kernel))
    (of_tiles (s:=1080236) [257,257,267,258] (by decide +kernel)))
    (@join 1081275 1031 1036
    (of_tiles (s:=1081275) [256,259,256,260] (by decide +kernel))
    (of_tiles (s:=1082306) [257,256,264,259] (by decide +kernel)))))
    (@join 1083342 4149 4133
    (@join 1083342 2080 2069
    (@join 1083342 1044 1036
    (of_tiles (s:=1083342) [258,264,266,256] (by decide +kernel))
    (of_tiles (s:=1084386) [259,257,264,256] (by decide +kernel)))
    (@join 1085422 1035 1034
    (of_tiles (s:=1085422) [256,261,261,257] (by decide +kernel))
    (of_tiles (s:=1086457) [259,256,257,262] (by decide +kernel))))
    (@join 1087491 2059 2074
    (@join 1087491 1028 1031
    (of_tiles (s:=1087491) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=1088519) [259,260,256,256] (by decide +kernel)))
    (@join 1089550 1043 1031
    (of_tiles (s:=1089550) [262,262,260,259] (by decide +kernel))
    (of_tiles (s:=1090593) [258,256,259,258] (by decide +kernel)))))))
    (@join 1091624 16545 16555
    (@join 1091624 8280 8265
    (@join 1091624 4156 4124
    (@join 1091624 2066 2090
    (@join 1091624 1029 1037
    (of_tiles (s:=1091624) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=1092653) [260,259,259,259] (by decide +kernel)))
    (@join 1093690 1055 1035
    (of_tiles (s:=1093690) [264,277,256,258] (by decide +kernel))
    (of_tiles (s:=1094745) [259,259,258,259] (by decide +kernel))))
    (@join 1095780 2064 2060
    (@join 1095780 1028 1036
    (of_tiles (s:=1095780) [257,259,256,256] (by decide +kernel))
    (of_tiles (s:=1096808) [260,257,263,256] (by decide +kernel)))
    (@join 1097844 1026 1034
    (of_tiles (s:=1097844) [256,257,257,256] (by decide +kernel))
    (of_tiles (s:=1098870) [257,258,260,259] (by decide +kernel)))))
    (@join 1099904 4138 4127
    (@join 1099904 2065 2073
    (@join 1099904 1037 1028
    (of_tiles (s:=1099904) [258,265,258,256] (by decide +kernel))
    (of_tiles (s:=1100941) [256,258,257,257] (by decide +kernel)))
    (@join 1101969 1029 1044
    (of_tiles (s:=1101969) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=1102998) [261,262,258,263] (by decide +kernel))))
    (@join 1104042 2066 2061
    (@join 1104042 1032 1034
    (of_tiles (s:=1104042) [262,256,256,258] (by decide +kernel))
    (of_tiles (s:=1105074) [262,260,256,256] (by decide +kernel)))
    (@join 1106108 1028 1033
    (of_tiles (s:=1106108) [257,258,257,256] (by decide +kernel))
    (of_tiles (s:=1107136) [257,260,260,256] (by decide +kernel))))))
    (@join 1108169 8290 8265
    (@join 1108169 4144 4146
    (@join 1108169 2078 2066
    (@join 1108169 1038 1040
    (of_tiles (s:=1108169) [258,256,265,259] (by decide +kernel))
    (of_tiles (s:=1109207) [256,256,256,272] (by decide +kernel)))
    (@join 1110247 1036 1030
    (of_tiles (s:=1110247) [256,267,257,256] (by decide +kernel))
    (of_tiles (s:=1111283) [262,256,256,256] (by decide +kernel))))
    (@join 1112313 2062 2084
    (@join 1112313 1035 1027
    (of_tiles (s:=1112313) [256,257,261,261] (by decide +kernel))
    (of_tiles (s:=1113348) [256,259,256,256] (by decide +kernel)))
    (@join 1114375 1039 1045
    (of_tiles (s:=1114375) [266,256,259,258] (by decide +kernel))
    (of_tiles (s:=1115414) [256,261,264,264] (by decide +kernel)))))
    (@join 1116459 4122 4143
    (@join 1116459 2063 2059
    (@join 1116459 1027 1036
    (of_tiles (s:=1116459) [256,256,259,256] (by decide +kernel))
    (of_tiles (s:=1117486) [258,264,256,258] (by decide +kernel)))
    (@join 1118522 1033 1026
    (of_tiles (s:=1118522) [256,257,256,264] (by decide +kernel))
    (of_tiles (s:=1119555) [256,258,256,256] (by decide +kernel))))
    (@join 1120581 2077 2066
    (@join 1120581 1037 1040
    (of_tiles (s:=1120581) [257,264,256,260] (by decide +kernel))
    (of_tiles (s:=1121618) [257,261,266,256] (by decide +kernel)))
    (@join 1122658 1037 1029
    (of_tiles (s:=1122658) [256,264,260,257] (by decide +kernel))
    (of_tiles (s:=1123695) [261,256,256,256] (by decide +kernel))))))))
    (@join 1124724 33106 33048
    (@join 1124724 16582 16524
    (@join 1124724 8312 8270
    (@join 1124724 4155 4157
    (@join 1124724 2078 2077
    (@join 1124724 1035 1043
    (of_tiles (s:=1124724) [260,259,260,256] (by decide +kernel))
    (of_tiles (s:=1125759) [262,256,266,259] (by decide +kernel)))
    (@join 1126802 1047 1030
    (of_tiles (s:=1126802) [267,259,256,265] (by decide +kernel))
    (of_tiles (s:=1127849) [256,256,262,256] (by decide +kernel))))
    (@join 1128879 2072 2085
    (@join 1128879 1033 1039
    (of_tiles (s:=1128879) [256,262,257,258] (by decide +kernel))
    (of_tiles (s:=1129912) [258,262,263,256] (by decide +kernel)))
    (@join 1130951 1045 1040
    (of_tiles (s:=1130951) [259,259,256,271] (by decide +kernel))
    (of_tiles (s:=1131996) [256,258,259,267] (by decide +kernel)))))
    (@join 1133036 4129 4141
    (@join 1133036 2063 2066
    (@join 1133036 1036 1027
    (of_tiles (s:=1133036) [256,259,260,261] (by decide +kernel))
    (of_tiles (s:=1134072) [256,256,259,256] (by decide +kernel)))
    (@join 1135099 1031 1035
    (of_tiles (s:=1135099) [258,256,259,258] (by decide +kernel))
    (of_tiles (s:=1136130) [256,258,259,262] (by decide +kernel))))
    (@join 1137165 2067 2074
    (@join 1137165 1043 1024
    (of_tiles (s:=1137165) [261,257,265,260] (by decide +kernel))
    (of_tiles (s:=1138208) [256,256,256,256] (by decide +kernel)))
    (@join 1139232 1039 1035
    (of_tiles (s:=1139232) [261,264,256,258] (by decide +kernel))
    (of_tiles (s:=1140271) [259,263,257,256] (by decide +kernel))))))
    (@join 1141306 8279 8245
    (@join 1141306 4138 4141
    (@join 1141306 2072 2066
    (@join 1141306 1039 1033
    (of_tiles (s:=1141306) [264,259,257,259] (by decide +kernel))
    (of_tiles (s:=1142345) [259,256,257,261] (by decide +kernel)))
    (@join 1143378 1029 1037
    (of_tiles (s:=1143378) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=1144407) [257,263,257,260] (by decide +kernel))))
    (@join 1145444 2081 2060
    (@join 1145444 1039 1042
    (of_tiles (s:=1145444) [256,256,271,256] (by decide +kernel))
    (of_tiles (s:=1146483) [256,259,256,271] (by decide +kernel)))
    (@join 1147525 1029 1031
    (of_tiles (s:=1147525) [256,257,256,260] (by decide +kernel))
    (of_tiles (s:=1148554) [257,261,256,257] (by decide +kernel)))))
    (@join 1149585 4114 4131
    (@join 1149585 2057 2057
    (@join 1149585 1029 1028
    (of_tiles (s:=1149585) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=1150614) [258,256,258,256] (by decide +kernel)))
    (@join 1151642 1029 1028
    (of_tiles (s:=1151642) [257,259,257,256] (by decide +kernel))
    (of_tiles (s:=1152671) [256,259,256,257] (by decide +kernel))))
    (@join 1153699 2066 2065
    (@join 1153699 1035 1031
    (of_tiles (s:=1153699) [261,256,257,261] (by decide +kernel))
    (of_tiles (s:=1154734) [259,260,256,256] (by decide +kernel)))
    (@join 1155765 1037 1028
    (of_tiles (s:=1155765) [256,262,263,256] (by decide +kernel))
    (of_tiles (s:=1156802) [258,256,258,256] (by decide +kernel)))))))
    (@join 1157830 16516 16532
    (@join 1157830 8251 8265
    (@join 1157830 4131 4120
    (@join 1157830 2069 2062
    (@join 1157830 1037 1032
    (of_tiles (s:=1157830) [265,257,256,259] (by decide +kernel))
    (of_tiles (s:=1158867) [261,257,257,257] (by decide +kernel)))
    (@join 1159899 1033 1029
    (of_tiles (s:=1159899) [256,265,256,256] (by decide +kernel))
    (of_tiles (s:=1160932) [257,258,257,257] (by decide +kernel))))
    (@join 1161961 2063 2057
    (@join 1161961 1034 1029
    (of_tiles (s:=1161961) [256,260,259,259] (by decide +kernel))
    (of_tiles (s:=1162995) [256,257,256,260] (by decide +kernel)))
    (@join 1164024 1027 1030
    (of_tiles (s:=1164024) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=1165051) [256,257,256,261] (by decide +kernel)))))
    (@join 1166081 4125 4140
    (@join 1166081 2068 2057
    (@join 1166081 1037 1031
    (of_tiles (s:=1166081) [257,257,263,260] (by decide +kernel))
    (of_tiles (s:=1167118) [257,256,257,261] (by decide +kernel)))
    (@join 1168149 1028 1029
    (of_tiles (s:=1168149) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=1169177) [260,257,256,256] (by decide +kernel))))
    (@join 1170206 2080 2060
    (@join 1170206 1050 1030
    (of_tiles (s:=1170206) [257,259,257,277] (by decide +kernel))
    (of_tiles (s:=1171256) [256,258,256,260] (by decide +kernel)))
    (@join 1172286 1029 1031
    (of_tiles (s:=1172286) [257,260,256,256] (by decide +kernel))
    (of_tiles (s:=1173315) [256,262,257,256] (by decide +kernel))))))
    (@join 1174346 8270 8262
    (@join 1174346 4132 4138
    (@join 1174346 2058 2074
    (@join 1174346 1027 1031
    (of_tiles (s:=1174346) [257,257,257,256] (by decide +kernel))
    (of_tiles (s:=1175373) [256,257,259,259] (by decide +kernel)))
    (@join 1176404 1036 1038
    (of_tiles (s:=1176404) [260,263,257,256] (by decide +kernel))
    (of_tiles (s:=1177440) [257,257,268,256] (by decide +kernel))))
    (@join 1178478 2065 2073
    (@join 1178478 1027 1038
    (of_tiles (s:=1178478) [258,256,257,256] (by decide +kernel))
    (of_tiles (s:=1179505) [268,258,256,256] (by decide +kernel)))
    (@join 1180543 1037 1036
    (of_tiles (s:=1180543) [261,256,258,262] (by decide +kernel))
    (of_tiles (s:=1181580) [256,261,260,259] (by decide +kernel)))))
    (@join 1182616 4131 4131
    (@join 1182616 2071 2060
    (@join 1182616 1034 1037
    (of_tiles (s:=1182616) [256,260,256,262] (by decide +kernel))
    (of_tiles (s:=1183650) [256,259,266,256] (by decide +kernel)))
    (@join 1184687 1031 1029
    (of_tiles (s:=1184687) [258,256,256,261] (by decide +kernel))
    (of_tiles (s:=1185718) [256,258,256,259] (by decide +kernel))))
    (@join 1186747 2065 2066
    (@join 1186747 1034 1031
    (of_tiles (s:=1186747) [257,264,257,256] (by decide +kernel))
    (of_tiles (s:=1187781) [258,256,256,261] (by decide +kernel)))
    (@join 1188812 1036 1030
    (of_tiles (s:=1188812) [256,258,256,266] (by decide +kernel))
    (of_tiles (s:=1189848) [256,256,261,257] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1190878 : Block 1190878 132335 :=
  (@join 1190878 66161 66174
    (@join 1190878 33074 33087
    (@join 1190878 16566 16508
    (@join 1190878 8302 8264
    (@join 1190878 4137 4165
    (@join 1190878 2064 2073
    (@join 1190878 1031 1033
    (of_tiles (s:=1190878) [262,256,257,256] (by decide +kernel))
    (of_tiles (s:=1191909) [257,261,259,256] (by decide +kernel)))
    (@join 1192942 1028 1045
    (of_tiles (s:=1192942) [256,256,259,257] (by decide +kernel))
    (of_tiles (s:=1193970) [268,258,258,261] (by decide +kernel))))
    (@join 1195015 2098 2067
    (@join 1195015 1048 1050
    (of_tiles (s:=1195015) [265,256,256,271] (by decide +kernel))
    (of_tiles (s:=1196063) [270,256,267,257] (by decide +kernel)))
    (@join 1197113 1038 1029
    (of_tiles (s:=1197113) [256,264,261,257] (by decide +kernel))
    (of_tiles (s:=1198151) [256,258,256,259] (by decide +kernel)))))
    (@join 1199180 4121 4143
    (@join 1199180 2053 2068
    (@join 1199180 1027 1026
    (of_tiles (s:=1199180) [256,258,256,257] (by decide +kernel))
    (of_tiles (s:=1200207) [256,257,257,256] (by decide +kernel)))
    (@join 1201233 1034 1034
    (of_tiles (s:=1201233) [259,262,256,257] (by decide +kernel))
    (of_tiles (s:=1202267) [256,264,257,257] (by decide +kernel))))
    (@join 1203301 2074 2069
    (@join 1203301 1040 1034
    (of_tiles (s:=1203301) [256,264,262,258] (by decide +kernel))
    (of_tiles (s:=1204341) [263,257,258,256] (by decide +kernel)))
    (@join 1205375 1034 1035
    (of_tiles (s:=1205375) [259,257,260,258] (by decide +kernel))
    (of_tiles (s:=1206409) [259,258,261,257] (by decide +kernel))))))
    (@join 1207444 8262 8246
    (@join 1207444 4138 4124
    (@join 1207444 2073 2065
    (@join 1207444 1044 1029
    (of_tiles (s:=1207444) [260,256,256,272] (by decide +kernel))
    (of_tiles (s:=1208488) [256,256,256,261] (by decide +kernel)))
    (@join 1209517 1036 1029
    (of_tiles (s:=1209517) [257,256,264,259] (by decide +kernel))
    (of_tiles (s:=1210553) [256,256,258,259] (by decide +kernel))))
    (@join 1211582 2065 2059
    (@join 1211582 1036 1029
    (of_tiles (s:=1211582) [256,264,256,260] (by decide +kernel))
    (of_tiles (s:=1212618) [256,257,257,259] (by decide +kernel)))
    (@join 1213647 1029 1030
    (of_tiles (s:=1213647) [256,260,256,257] (by decide +kernel))
    (of_tiles (s:=1214676) [256,257,261,256] (by decide +kernel)))))
    (@join 1215706 4129 4117
    (@join 1215706 2066 2063
    (@join 1215706 1030 1036
    (of_tiles (s:=1215706) [260,257,256,257] (by decide +kernel))
    (of_tiles (s:=1216736) [263,259,258,256] (by decide +kernel)))
    (@join 1217772 1028 1035
    (of_tiles (s:=1217772) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=1218800) [256,262,258,259] (by decide +kernel))))
    (@join 1219835 2059 2058
    (@join 1219835 1027 1032
    (of_tiles (s:=1219835) [256,256,258,257] (by decide +kernel))
    (of_tiles (s:=1220862) [256,259,261,256] (by decide +kernel)))
    (@join 1221894 1029 1029
    (of_tiles (s:=1221894) [257,258,256,258] (by decide +kernel))
    (of_tiles (s:=1222923) [256,261,256,256] (by decide +kernel)))))))
    (@join 1223952 16548 16539
    (@join 1223952 8266 8282
    (@join 1223952 4133 4133
    (@join 1223952 2073 2060
    (@join 1223952 1028 1045
    (of_tiles (s:=1223952) [256,258,257,257] (by decide +kernel))
    (of_tiles (s:=1224980) [261,264,263,257] (by decide +kernel)))
    (@join 1226025 1029 1031
    (of_tiles (s:=1226025) [256,259,258,256] (by decide +kernel))
    (of_tiles (s:=1227054) [261,256,256,258] (by decide +kernel))))
    (@join 1228085 2061 2072
    (@join 1228085 1027 1034
    (of_tiles (s:=1228085) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=1229112) [256,261,260,257] (by decide +kernel)))
    (@join 1230146 1036 1036
    (of_tiles (s:=1230146) [256,262,258,260] (by decide +kernel))
    (of_tiles (s:=1231182) [257,256,261,262] (by decide +kernel)))))
    (@join 1232218 4141 4141
    (@join 1232218 2071 2070
    (@join 1232218 1031 1040
    (of_tiles (s:=1232218) [256,257,262,256] (by decide +kernel))
    (of_tiles (s:=1233249) [256,271,257,256] (by decide +kernel)))
    (@join 1234289 1034 1036
    (of_tiles (s:=1234289) [260,259,259,256] (by decide +kernel))
    (of_tiles (s:=1235323) [257,263,257,259] (by decide +kernel))))
    (@join 1236359 2080 2061
    (@join 1236359 1037 1043
    (of_tiles (s:=1236359) [262,257,256,262] (by decide +kernel))
    (of_tiles (s:=1237396) [259,258,261,265] (by decide +kernel)))
    (@join 1238439 1031 1030
    (of_tiles (s:=1238439) [256,258,257,260] (by decide +kernel))
    (of_tiles (s:=1239470) [257,256,257,260] (by decide +kernel))))))
    (@join 1240500 8265 8274
    (@join 1240500 4148 4117
    (@join 1240500 2085 2063
    (@join 1240500 1040 1045
    (of_tiles (s:=1240500) [256,256,270,258] (by decide +kernel))
    (of_tiles (s:=1241540) [266,256,265,258] (by decide +kernel)))
    (@join 1242585 1029 1034
    (of_tiles (s:=1242585) [258,257,257,257] (by decide +kernel))
    (of_tiles (s:=1243614) [260,256,256,262] (by decide +kernel))))
    (@join 1244648 2060 2057
    (@join 1244648 1031 1029
    (of_tiles (s:=1244648) [256,257,260,258] (by decide +kernel))
    (of_tiles (s:=1245679) [258,258,256,257] (by decide +kernel)))
    (@join 1246708 1033 1024
    (of_tiles (s:=1246708) [260,256,260,257] (by decide +kernel))
    (of_tiles (s:=1247741) [256,256,256,256] (by decide +kernel)))))
    (@join 1248765 4138 4136
    (@join 1248765 2070 2068
    (@join 1248765 1037 1033
    (of_tiles (s:=1248765) [266,258,256,257] (by decide +kernel))
    (of_tiles (s:=1249802) [260,256,256,261] (by decide +kernel)))
    (@join 1250835 1032 1036
    (of_tiles (s:=1250835) [259,260,256,257] (by decide +kernel))
    (of_tiles (s:=1251867) [258,259,261,258] (by decide +kernel))))
    (@join 1252903 2074 2062
    (@join 1252903 1034 1040
    (of_tiles (s:=1252903) [256,259,260,259] (by decide +kernel))
    (of_tiles (s:=1253937) [268,260,256,256] (by decide +kernel)))
    (@join 1254977 1029 1033
    (of_tiles (s:=1254977) [259,256,258,256] (by decide +kernel))
    (of_tiles (s:=1256006) [256,264,257,256] (by decide +kernel))))))))
    (@join 1257039 33061 33113
    (@join 1257039 16546 16515
    (@join 1257039 8273 8273
    (@join 1257039 4125 4148
    (@join 1257039 2066 2059
    (@join 1257039 1032 1034
    (of_tiles (s:=1257039) [264,256,256,256] (by decide +kernel))
    (of_tiles (s:=1258071) [257,257,258,262] (by decide +kernel)))
    (@join 1259105 1028 1031
    (of_tiles (s:=1259105) [257,256,259,256] (by decide +kernel))
    (of_tiles (s:=1260133) [258,256,256,261] (by decide +kernel))))
    (@join 1261164 2068 2080
    (@join 1261164 1036 1032
    (of_tiles (s:=1261164) [256,256,261,263] (by decide +kernel))
    (of_tiles (s:=1262200) [257,260,259,256] (by decide +kernel)))
    (@join 1263232 1037 1043
    (of_tiles (s:=1263232) [259,256,258,264] (by decide +kernel))
    (of_tiles (s:=1264269) [262,256,258,267] (by decide +kernel)))))
    (@join 1265312 4138 4135
    (@join 1265312 2079 2059
    (@join 1265312 1042 1037
    (of_tiles (s:=1265312) [266,259,256,261] (by decide +kernel))
    (of_tiles (s:=1266354) [257,256,262,262] (by decide +kernel)))
    (@join 1267391 1030 1029
    (of_tiles (s:=1267391) [256,257,257,260] (by decide +kernel))
    (of_tiles (s:=1268421) [260,257,256,256] (by decide +kernel))))
    (@join 1269450 2065 2070
    (@join 1269450 1031 1034
    (of_tiles (s:=1269450) [258,260,257,256] (by decide +kernel))
    (of_tiles (s:=1270481) [258,256,257,263] (by decide +kernel)))
    (@join 1271515 1039 1031
    (of_tiles (s:=1271515) [264,259,260,256] (by decide +kernel))
    (of_tiles (s:=1272554) [261,257,256,257] (by decide +kernel))))))
    (@join 1273585 8249 8266
    (@join 1273585 4126 4123
    (@join 1273585 2061 2065
    (@join 1273585 1032 1029
    (of_tiles (s:=1273585) [260,256,256,260] (by decide +kernel))
    (of_tiles (s:=1274617) [256,256,258,259] (by decide +kernel)))
    (@join 1275646 1030 1035
    (of_tiles (s:=1275646) [256,257,257,260] (by decide +kernel))
    (of_tiles (s:=1276676) [263,256,257,259] (by decide +kernel))))
    (@join 1277711 2062 2061
    (@join 1277711 1036 1026
    (of_tiles (s:=1277711) [256,264,256,260] (by decide +kernel))
    (of_tiles (s:=1278747) [256,257,256,257] (by decide +kernel)))
    (@join 1279773 1032 1029
    (of_tiles (s:=1279773) [259,256,258,259] (by decide +kernel))
    (of_tiles (s:=1280805) [256,256,258,259] (by decide +kernel)))))
    (@join 1281834 4143 4123
    (@join 1281834 2076 2067
    (@join 1281834 1028 1048
    (of_tiles (s:=1281834) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=1282862) [264,256,267,261] (by decide +kernel)))
    (@join 1283910 1031 1036
    (of_tiles (s:=1283910) [257,259,258,257] (by decide +kernel))
    (of_tiles (s:=1284941) [260,256,262,258] (by decide +kernel))))
    (@join 1285977 2058 2065
    (@join 1285977 1030 1028
    (of_tiles (s:=1285977) [260,257,256,257] (by decide +kernel))
    (of_tiles (s:=1287007) [257,258,256,257] (by decide +kernel)))
    (@join 1288035 1034 1031
    (of_tiles (s:=1288035) [259,262,257,256] (by decide +kernel))
    (of_tiles (s:=1289069) [256,263,256,256] (by decide +kernel)))))))
    (@join 1290100 16544 16569
    (@join 1290100 8253 8291
    (@join 1290100 4131 4122
    (@join 1290100 2063 2068
    (@join 1290100 1037 1026
    (of_tiles (s:=1290100) [258,256,256,267] (by decide +kernel))
    (of_tiles (s:=1291137) [257,256,257,256] (by decide +kernel)))
    (@join 1292163 1033 1035
    (of_tiles (s:=1292163) [256,263,256,258] (by decide +kernel))
    (of_tiles (s:=1293196) [256,258,256,265] (by decide +kernel))))
    (@join 1294231 2064 2058
    (@join 1294231 1027 1037
    (of_tiles (s:=1294231) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=1295258) [268,257,256,256] (by decide +kernel)))
    (@join 1296295 1030 1028
    (of_tiles (s:=1296295) [261,256,256,257] (by decide +kernel))
    (of_tiles (s:=1297325) [257,256,257,258] (by decide +kernel)))))
    (@join 1298353 4138 4153
    (@join 1298353 2063 2075
    (@join 1298353 1034 1029
    (of_tiles (s:=1298353) [260,259,259,256] (by decide +kernel))
    (of_tiles (s:=1299387) [256,256,261,256] (by decide +kernel)))
    (@join 1300416 1041 1034
    (of_tiles (s:=1300416) [257,258,256,270] (by decide +kernel))
    (of_tiles (s:=1301457) [261,256,256,261] (by decide +kernel))))
    (@join 1302491 2074 2079
    (@join 1302491 1043 1031
    (of_tiles (s:=1302491) [256,264,263,260] (by decide +kernel))
    (of_tiles (s:=1303534) [260,259,256,256] (by decide +kernel)))
    (@join 1304565 1040 1039
    (of_tiles (s:=1304565) [256,260,268,256] (by decide +kernel))
    (of_tiles (s:=1305605) [261,257,264,257] (by decide +kernel))))))
    (@join 1306644 8267 8302
    (@join 1306644 4127 4140
    (@join 1306644 2068 2059
    (@join 1306644 1032 1036
    (of_tiles (s:=1306644) [261,259,256,256] (by decide +kernel))
    (of_tiles (s:=1307676) [261,257,256,262] (by decide +kernel)))
    (@join 1308712 1028 1031
    (of_tiles (s:=1308712) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=1309740) [257,257,259,258] (by decide +kernel))))
    (@join 1310771 2073 2067
    (@join 1310771 1037 1036
    (of_tiles (s:=1310771) [257,257,261,262] (by decide +kernel))
    (of_tiles (s:=1311808) [257,260,262,257] (by decide +kernel)))
    (@join 1312844 1030 1037
    (of_tiles (s:=1312844) [257,258,256,259] (by decide +kernel))
    (of_tiles (s:=1313874) [260,259,259,259] (by decide +kernel)))))
    (@join 1314911 4160 4142
    (@join 1314911 2081 2079
    (@join 1314911 1035 1046
    (of_tiles (s:=1314911) [264,257,256,258] (by decide +kernel))
    (of_tiles (s:=1315946) [256,265,264,261] (by decide +kernel)))
    (@join 1316992 1043 1036
    (of_tiles (s:=1316992) [263,262,262,256] (by decide +kernel))
    (of_tiles (s:=1318035) [257,256,261,262] (by decide +kernel))))
    (@join 1319071 2062 2080
    (@join 1319071 1031 1031
    (of_tiles (s:=1319071) [256,260,259,256] (by decide +kernel))
    (of_tiles (s:=1320102) [258,259,256,258] (by decide +kernel)))
    (@join 1321133 1035 1045
    (of_tiles (s:=1321133) [256,259,258,262] (by decide +kernel))
    (of_tiles (s:=1322168) [258,259,258,270] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1323213 : Block 1323213 132354 :=
  (@join 1323213 66153 66201
    (@join 1323213 33057 33096
    (@join 1323213 16530 16527
    (@join 1323213 8257 8273
    (@join 1323213 4119 4138
    (@join 1323213 2057 2062
    (@join 1323213 1029 1028
    (of_tiles (s:=1323213) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=1324242) [257,256,259,256] (by decide +kernel)))
    (@join 1325270 1030 1032
    (of_tiles (s:=1325270) [256,256,261,257] (by decide +kernel))
    (of_tiles (s:=1326300) [261,256,257,258] (by decide +kernel))))
    (@join 1327332 2059 2079
    (@join 1327332 1025 1034
    (of_tiles (s:=1327332) [256,256,257,256] (by decide +kernel))
    (of_tiles (s:=1328357) [262,256,260,256] (by decide +kernel)))
    (@join 1329391 1046 1033
    (of_tiles (s:=1329391) [257,266,259,264] (by decide +kernel))
    (of_tiles (s:=1330437) [259,258,256,260] (by decide +kernel)))))
    (@join 1331470 4135 4138
    (@join 1331470 2066 2069
    (@join 1331470 1037 1029
    (of_tiles (s:=1331470) [260,261,257,259] (by decide +kernel))
    (of_tiles (s:=1332507) [259,256,256,258] (by decide +kernel)))
    (@join 1333536 1035 1034
    (of_tiles (s:=1333536) [258,264,257,256] (by decide +kernel))
    (of_tiles (s:=1334571) [260,256,256,262] (by decide +kernel))))
    (@join 1335605 2077 2061
    (@join 1335605 1030 1047
    (of_tiles (s:=1335605) [257,256,259,258] (by decide +kernel))
    (of_tiles (s:=1336635) [256,261,266,264] (by decide +kernel)))
    (@join 1337682 1034 1027
    (of_tiles (s:=1337682) [256,262,256,260] (by decide +kernel))
    (of_tiles (s:=1338716) [256,256,256,259] (by decide +kernel))))))
    (@join 1339743 8264 8263
    (@join 1339743 4143 4121
    (@join 1339743 2068 2075
    (@join 1339743 1031 1037
    (of_tiles (s:=1339743) [256,257,256,262] (by decide +kernel))
    (of_tiles (s:=1340774) [265,257,259,256] (by decide +kernel)))
    (@join 1341811 1041 1034
    (of_tiles (s:=1341811) [258,261,262,260] (by decide +kernel))
    (of_tiles (s:=1342852) [259,259,259,257] (by decide +kernel))))
    (@join 1343886 2059 2062
    (@join 1343886 1030 1029
    (of_tiles (s:=1343886) [257,256,260,257] (by decide +kernel))
    (of_tiles (s:=1344916) [261,256,256,256] (by decide +kernel)))
    (@join 1345945 1035 1027
    (of_tiles (s:=1345945) [261,256,262,256] (by decide +kernel))
    (of_tiles (s:=1346980) [257,256,258,256] (by decide +kernel)))))
    (@join 1348007 4127 4136
    (@join 1348007 2065 2062
    (@join 1348007 1031 1034
    (of_tiles (s:=1348007) [257,256,262,256] (by decide +kernel))
    (of_tiles (s:=1349038) [256,263,256,259] (by decide +kernel)))
    (@join 1350072 1031 1031
    (of_tiles (s:=1350072) [258,256,261,256] (by decide +kernel))
    (of_tiles (s:=1351103) [262,256,257,256] (by decide +kernel))))
    (@join 1352134 2063 2073
    (@join 1352134 1032 1031
    (of_tiles (s:=1352134) [259,258,256,259] (by decide +kernel))
    (of_tiles (s:=1353166) [257,257,258,259] (by decide +kernel)))
    (@join 1354197 1044 1029
    (of_tiles (s:=1354197) [256,260,272,256] (by decide +kernel))
    (of_tiles (s:=1355241) [256,261,256,256] (by decide +kernel)))))))
    (@join 1356270 16541 16555
    (@join 1356270 8264 8277
    (@join 1356270 4125 4139
    (@join 1356270 2059 2066
    (@join 1356270 1029 1030
    (of_tiles (s:=1356270) [256,256,260,257] (by decide +kernel))
    (of_tiles (s:=1357299) [256,257,260,257] (by decide +kernel)))
    (@join 1358329 1032 1034
    (of_tiles (s:=1358329) [260,257,256,259] (by decide +kernel))
    (of_tiles (s:=1359361) [257,257,256,264] (by decide +kernel))))
    (@join 1360395 2081 2058
    (@join 1360395 1051 1030
    (of_tiles (s:=1360395) [259,266,256,270] (by decide +kernel))
    (of_tiles (s:=1361446) [256,256,256,262] (by decide +kernel)))
    (@join 1362476 1033 1025
    (of_tiles (s:=1362476) [257,260,256,260] (by decide +kernel))
    (of_tiles (s:=1363509) [257,256,256,256] (by decide +kernel)))))
    (@join 1364534 4136 4141
    (@join 1364534 2069 2067
    (@join 1364534 1031 1038
    (of_tiles (s:=1364534) [256,260,257,258] (by decide +kernel))
    (of_tiles (s:=1365565) [261,261,256,260] (by decide +kernel)))
    (@join 1366603 1032 1035
    (of_tiles (s:=1366603) [258,256,257,261] (by decide +kernel))
    (of_tiles (s:=1367635) [257,256,261,261] (by decide +kernel))))
    (@join 1368670 2076 2065
    (@join 1368670 1042 1034
    (of_tiles (s:=1368670) [263,256,265,258] (by decide +kernel))
    (of_tiles (s:=1369712) [256,266,256,256] (by decide +kernel)))
    (@join 1370746 1035 1030
    (of_tiles (s:=1370746) [261,256,259,259] (by decide +kernel))
    (of_tiles (s:=1371781) [256,262,256,256] (by decide +kernel))))))
    (@join 1372811 8276 8279
    (@join 1372811 4144 4132
    (@join 1372811 2083 2061
    (@join 1372811 1050 1033
    (of_tiles (s:=1372811) [268,256,266,260] (by decide +kernel))
    (of_tiles (s:=1373861) [256,259,261,257] (by decide +kernel)))
    (@join 1374894 1028 1033
    (of_tiles (s:=1374894) [257,259,256,256] (by decide +kernel))
    (of_tiles (s:=1375922) [262,257,257,257] (by decide +kernel))))
    (@join 1376955 2061 2071
    (@join 1376955 1033 1028
    (of_tiles (s:=1376955) [256,257,256,264] (by decide +kernel))
    (of_tiles (s:=1377988) [257,258,257,256] (by decide +kernel)))
    (@join 1379016 1034 1037
    (of_tiles (s:=1379016) [258,261,257,258] (by decide +kernel))
    (of_tiles (s:=1380050) [258,256,261,262] (by decide +kernel)))))
    (@join 1381087 4128 4151
    (@join 1381087 2067 2061
    (@join 1381087 1031 1036
    (of_tiles (s:=1381087) [257,259,259,256] (by decide +kernel))
    (of_tiles (s:=1382118) [258,256,258,264] (by decide +kernel)))
    (@join 1383154 1029 1032
    (of_tiles (s:=1383154) [256,259,257,257] (by decide +kernel))
    (of_tiles (s:=1384183) [263,257,256,256] (by decide +kernel))))
    (@join 1385215 2065 2086
    (@join 1385215 1036 1029
    (of_tiles (s:=1385215) [260,257,261,258] (by decide +kernel))
    (of_tiles (s:=1386251) [261,256,256,256] (by decide +kernel)))
    (@join 1387280 1046 1040
    (of_tiles (s:=1387280) [263,262,258,263] (by decide +kernel))
    (of_tiles (s:=1388326) [264,259,261,256] (by decide +kernel))))))))
    (@join 1389366 33139 33062
    (@join 1389366 16597 16542
    (@join 1389366 8281 8316
    (@join 1389366 4134 4147
    (@join 1389366 2061 2073
    (@join 1389366 1026 1035
    (of_tiles (s:=1389366) [258,256,256,256] (by decide +kernel))
    (of_tiles (s:=1390392) [266,257,256,256] (by decide +kernel)))
    (@join 1391427 1035 1038
    (of_tiles (s:=1391427) [263,256,259,257] (by decide +kernel))
    (of_tiles (s:=1392462) [256,256,270,256] (by decide +kernel))))
    (@join 1393500 2070 2077
    (@join 1393500 1036 1034
    (of_tiles (s:=1393500) [256,264,257,259] (by decide +kernel))
    (of_tiles (s:=1394536) [264,257,256,257] (by decide +kernel)))
    (@join 1395570 1040 1037
    (of_tiles (s:=1395570) [257,256,271,256] (by decide +kernel))
    (of_tiles (s:=1396610) [256,258,267,256] (by decide +kernel)))))
    (@join 1397647 4165 4151
    (@join 1397647 2076 2089
    (@join 1397647 1040 1036
    (of_tiles (s:=1397647) [270,256,258,256] (by decide +kernel))
    (of_tiles (s:=1398687) [256,264,257,259] (by decide +kernel)))
    (@join 1399723 1034 1055
    (of_tiles (s:=1399723) [256,260,259,259] (by decide +kernel))
    (of_tiles (s:=1400757) [266,261,256,272] (by decide +kernel))))
    (@join 1401812 2090 2061
    (@join 1401812 1052 1038
    (of_tiles (s:=1401812) [265,266,259,262] (by decide +kernel))
    (of_tiles (s:=1402864) [256,257,263,262] (by decide +kernel)))
    (@join 1403902 1035 1026
    (of_tiles (s:=1403902) [256,259,262,258] (by decide +kernel))
    (of_tiles (s:=1404937) [256,258,256,256] (by decide +kernel))))))
    (@join 1405963 8278 8264
    (@join 1405963 4144 4134
    (@join 1405963 2082 2062
    (@join 1405963 1042 1040
    (of_tiles (s:=1405963) [261,261,256,264] (by decide +kernel))
    (of_tiles (s:=1407005) [256,258,259,267] (by decide +kernel)))
    (@join 1408045 1029 1033
    (of_tiles (s:=1408045) [258,256,259,256] (by decide +kernel))
    (of_tiles (s:=1409074) [260,256,258,259] (by decide +kernel))))
    (@join 1410107 2074 2060
    (@join 1410107 1031 1043
    (of_tiles (s:=1410107) [256,258,256,261] (by decide +kernel))
    (of_tiles (s:=1411138) [257,263,263,260] (by decide +kernel)))
    (@join 1412181 1031 1029
    (of_tiles (s:=1412181) [257,256,261,257] (by decide +kernel))
    (of_tiles (s:=1413212) [256,260,257,256] (by decide +kernel)))))
    (@join 1414241 4128 4136
    (@join 1414241 2058 2070
    (@join 1414241 1031 1027
    (of_tiles (s:=1414241) [257,261,256,257] (by decide +kernel))
    (of_tiles (s:=1415272) [256,256,258,257] (by decide +kernel)))
    (@join 1416299 1034 1036
    (of_tiles (s:=1416299) [256,261,260,257] (by decide +kernel))
    (of_tiles (s:=1417333) [256,257,261,262] (by decide +kernel))))
    (@join 1418369 2059 2077
    (@join 1418369 1031 1028
    (of_tiles (s:=1418369) [257,256,257,261] (by decide +kernel))
    (of_tiles (s:=1419400) [256,260,256,256] (by decide +kernel)))
    (@join 1420428 1033 1044
    (of_tiles (s:=1420428) [258,259,256,260] (by decide +kernel))
    (of_tiles (s:=1421461) [256,256,264,268] (by decide +kernel)))))))
    (@join 1422505 16541 16521
    (@join 1422505 8284 8257
    (@join 1422505 4135 4149
    (@join 1422505 2065 2070
    (@join 1422505 1030 1035
    (of_tiles (s:=1422505) [260,256,256,258] (by decide +kernel))
    (of_tiles (s:=1423535) [259,256,257,263] (by decide +kernel)))
    (@join 1424570 1034 1036
    (of_tiles (s:=1424570) [260,259,259,256] (by decide +kernel))
    (of_tiles (s:=1425604) [257,261,259,259] (by decide +kernel))))
    (@join 1426640 2087 2062
    (@join 1426640 1050 1037
    (of_tiles (s:=1426640) [256,258,272,264] (by decide +kernel))
    (of_tiles (s:=1427690) [259,259,261,258] (by decide +kernel)))
    (@join 1428727 1028 1034
    (of_tiles (s:=1428727) [259,256,257,256] (by decide +kernel))
    (of_tiles (s:=1429755) [259,259,260,256] (by decide +kernel)))))
    (@join 1430789 4139 4118
    (@join 1430789 2069 2070
    (@join 1430789 1029 1040
    (of_tiles (s:=1430789) [257,256,260,256] (by decide +kernel))
    (of_tiles (s:=1431818) [256,261,256,267] (by decide +kernel)))
    (@join 1432858 1030 1040
    (of_tiles (s:=1432858) [260,257,256,257] (by decide +kernel))
    (of_tiles (s:=1433888) [257,266,260,257] (by decide +kernel))))
    (@join 1434928 2055 2063
    (@join 1434928 1024 1031
    (of_tiles (s:=1434928) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1435952) [259,258,258,256] (by decide +kernel)))
    (@join 1436983 1034 1029
    (of_tiles (s:=1436983) [259,256,263,256] (by decide +kernel))
    (of_tiles (s:=1438017) [260,257,256,256] (by decide +kernel))))))
    (@join 1439046 8253 8268
    (@join 1439046 4126 4127
    (@join 1439046 2065 2061
    (@join 1439046 1037 1028
    (of_tiles (s:=1439046) [260,258,262,257] (by decide +kernel))
    (of_tiles (s:=1440083) [260,256,256,256] (by decide +kernel)))
    (@join 1441111 1029 1032
    (of_tiles (s:=1441111) [258,256,259,256] (by decide +kernel))
    (of_tiles (s:=1442140) [260,256,256,260] (by decide +kernel))))
    (@join 1443172 2068 2059
    (@join 1443172 1033 1035
    (of_tiles (s:=1443172) [265,256,256,256] (by decide +kernel))
    (of_tiles (s:=1444205) [260,257,256,262] (by decide +kernel)))
    (@join 1445240 1026 1033
    (of_tiles (s:=1445240) [256,256,258,256] (by decide +kernel))
    (of_tiles (s:=1446266) [257,258,259,259] (by decide +kernel)))))
    (@join 1447299 4129 4139
    (@join 1447299 2066 2063
    (@join 1447299 1034 1032
    (of_tiles (s:=1447299) [262,257,259,256] (by decide +kernel))
    (of_tiles (s:=1448333) [261,258,256,257] (by decide +kernel)))
    (@join 1449365 1034 1029
    (of_tiles (s:=1449365) [260,258,258,258] (by decide +kernel))
    (of_tiles (s:=1450399) [256,257,260,256] (by decide +kernel))))
    (@join 1451428 2066 2073
    (@join 1451428 1029 1037
    (of_tiles (s:=1451428) [260,257,256,256] (by decide +kernel))
    (of_tiles (s:=1452457) [262,256,258,261] (by decide +kernel)))
    (@join 1453494 1045 1028
    (of_tiles (s:=1453494) [261,263,256,265] (by decide +kernel))
    (of_tiles (s:=1454539) [258,256,256,258] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1455567 : Block 1455567 132270 :=
  (@join 1455567 66148 66122
    (@join 1455567 33063 33085
    (@join 1455567 16531 16532
    (@join 1455567 8255 8276
    (@join 1455567 4127 4128
    (@join 1455567 2066 2061
    (@join 1455567 1031 1035
    (of_tiles (s:=1455567) [258,260,257,256] (by decide +kernel))
    (of_tiles (s:=1456598) [257,256,257,265] (by decide +kernel)))
    (@join 1457633 1027 1034
    (of_tiles (s:=1457633) [256,256,258,257] (by decide +kernel))
    (of_tiles (s:=1458660) [259,261,256,258] (by decide +kernel))))
    (@join 1459694 2060 2068
    (@join 1459694 1027 1033
    (of_tiles (s:=1459694) [256,257,258,256] (by decide +kernel))
    (of_tiles (s:=1460721) [259,257,257,260] (by decide +kernel)))
    (@join 1461754 1032 1036
    (of_tiles (s:=1461754) [259,261,256,256] (by decide +kernel))
    (of_tiles (s:=1462786) [261,262,257,256] (by decide +kernel)))))
    (@join 1463822 4129 4147
    (@join 1463822 2061 2068
    (@join 1463822 1029 1032
    (of_tiles (s:=1463822) [257,258,258,256] (by decide +kernel))
    (of_tiles (s:=1464851) [256,261,256,259] (by decide +kernel)))
    (@join 1465883 1026 1042
    (of_tiles (s:=1465883) [258,256,256,256] (by decide +kernel))
    (of_tiles (s:=1466909) [266,261,259,256] (by decide +kernel))))
    (@join 1467951 2083 2064
    (@join 1467951 1044 1039
    (of_tiles (s:=1467951) [258,259,257,270] (by decide +kernel))
    (of_tiles (s:=1468995) [256,265,261,257] (by decide +kernel)))
    (@join 1470034 1030 1034
    (of_tiles (s:=1470034) [256,261,257,256] (by decide +kernel))
    (of_tiles (s:=1471064) [258,256,256,264] (by decide +kernel))))))
    (@join 1472098 8265 8267
    (@join 1472098 4133 4132
    (@join 1472098 2067 2066
    (@join 1472098 1030 1037
    (of_tiles (s:=1472098) [256,256,260,258] (by decide +kernel))
    (of_tiles (s:=1473128) [256,265,258,258] (by decide +kernel)))
    (@join 1474165 1034 1032
    (of_tiles (s:=1474165) [264,256,258,256] (by decide +kernel))
    (of_tiles (s:=1475199) [257,256,262,257] (by decide +kernel))))
    (@join 1476231 2074 2058
    (@join 1476231 1045 1029
    (of_tiles (s:=1476231) [259,256,257,273] (by decide +kernel))
    (of_tiles (s:=1477276) [256,257,260,256] (by decide +kernel)))
    (@join 1478305 1028 1030
    (of_tiles (s:=1478305) [257,259,256,256] (by decide +kernel))
    (of_tiles (s:=1479333) [258,259,256,257] (by decide +kernel)))))
    (@join 1480363 4137 4130
    (@join 1480363 2064 2073
    (@join 1480363 1036 1028
    (of_tiles (s:=1480363) [263,257,260,256] (by decide +kernel))
    (of_tiles (s:=1481399) [257,259,256,256] (by decide +kernel)))
    (@join 1482427 1044 1029
    (of_tiles (s:=1482427) [264,260,256,264] (by decide +kernel))
    (of_tiles (s:=1483471) [258,256,259,256] (by decide +kernel))))
    (@join 1484500 2065 2065
    (@join 1484500 1031 1034
    (of_tiles (s:=1484500) [258,256,259,258] (by decide +kernel))
    (of_tiles (s:=1485531) [262,257,256,259] (by decide +kernel)))
    (@join 1486565 1029 1036
    (of_tiles (s:=1486565) [256,258,259,256] (by decide +kernel))
    (of_tiles (s:=1487594) [264,256,257,259] (by decide +kernel)))))))
    (@join 1488630 16540 16545
    (@join 1488630 8272 8268
    (@join 1488630 4148 4124
    (@join 1488630 2077 2071
    (@join 1488630 1048 1029
    (of_tiles (s:=1488630) [258,271,258,261] (by decide +kernel))
    (of_tiles (s:=1489678) [256,259,257,257] (by decide +kernel)))
    (@join 1490707 1034 1037
    (of_tiles (s:=1490707) [261,259,258,256] (by decide +kernel))
    (of_tiles (s:=1491741) [258,256,264,259] (by decide +kernel))))
    (@join 1492778 2059 2065
    (@join 1492778 1030 1029
    (of_tiles (s:=1492778) [257,257,256,260] (by decide +kernel))
    (of_tiles (s:=1493808) [256,257,258,258] (by decide +kernel)))
    (@join 1494837 1029 1036
    (of_tiles (s:=1494837) [256,256,260,257] (by decide +kernel))
    (of_tiles (s:=1495866) [260,256,260,260] (by decide +kernel)))))
    (@join 1496902 4123 4145
    (@join 1496902 2060 2063
    (@join 1496902 1031 1029
    (of_tiles (s:=1496902) [258,260,256,257] (by decide +kernel))
    (of_tiles (s:=1497933) [256,260,257,256] (by decide +kernel)))
    (@join 1498962 1027 1036
    (of_tiles (s:=1498962) [258,256,256,257] (by decide +kernel))
    (of_tiles (s:=1499989) [261,257,261,257] (by decide +kernel))))
    (@join 1501025 2071 2074
    (@join 1501025 1031 1040
    (of_tiles (s:=1501025) [256,261,258,256] (by decide +kernel))
    (of_tiles (s:=1502056) [264,261,256,259] (by decide +kernel)))
    (@join 1503096 1036 1038
    (of_tiles (s:=1503096) [258,256,256,266] (by decide +kernel))
    (of_tiles (s:=1504132) [267,256,259,256] (by decide +kernel))))))
    (@join 1505170 8259 8286
    (@join 1505170 4119 4140
    (@join 1505170 2061 2058
    (@join 1505170 1032 1029
    (of_tiles (s:=1505170) [258,256,257,261] (by decide +kernel))
    (of_tiles (s:=1506202) [257,256,260,256] (by decide +kernel)))
    (@join 1507231 1029 1029
    (of_tiles (s:=1507231) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=1508260) [256,260,257,256] (by decide +kernel))))
    (@join 1509289 2073 2067
    (@join 1509289 1038 1035
    (of_tiles (s:=1509289) [261,258,262,257] (by decide +kernel))
    (of_tiles (s:=1510327) [264,257,256,258] (by decide +kernel)))
    (@join 1511362 1033 1034
    (of_tiles (s:=1511362) [256,256,264,257] (by decide +kernel))
    (of_tiles (s:=1512395) [259,257,261,257] (by decide +kernel)))))
    (@join 1513429 4134 4152
    (@join 1513429 2063 2071
    (@join 1513429 1034 1029
    (of_tiles (s:=1513429) [259,256,257,262] (by decide +kernel))
    (of_tiles (s:=1514463) [256,257,260,256] (by decide +kernel)))
    (@join 1515492 1029 1042
    (of_tiles (s:=1515492) [258,259,256,256] (by decide +kernel))
    (of_tiles (s:=1516521) [256,256,260,270] (by decide +kernel))))
    (@join 1517563 2072 2080
    (@join 1517563 1040 1032
    (of_tiles (s:=1517563) [256,258,261,265] (by decide +kernel))
    (of_tiles (s:=1518603) [256,256,264,256] (by decide +kernel)))
    (@join 1519635 1041 1039
    (of_tiles (s:=1519635) [257,258,256,270] (by decide +kernel))
    (of_tiles (s:=1520676) [257,257,269,256] (by decide +kernel))))))))
    (@join 1521715 33076 33046
    (@join 1521715 16543 16533
    (@join 1521715 8270 8273
    (@join 1521715 4137 4133
    (@join 1521715 2071 2066
    (@join 1521715 1035 1036
    (of_tiles (s:=1521715) [256,264,258,257] (by decide +kernel))
    (of_tiles (s:=1522750) [267,256,257,256] (by decide +kernel)))
    (@join 1523786 1029 1037
    (of_tiles (s:=1523786) [256,256,258,259] (by decide +kernel))
    (of_tiles (s:=1524815) [262,256,257,262] (by decide +kernel))))
    (@join 1525852 2075 2058
    (@join 1525852 1040 1035
    (of_tiles (s:=1525852) [258,262,258,262] (by decide +kernel))
    (of_tiles (s:=1526892) [261,256,256,262] (by decide +kernel)))
    (@join 1527927 1029 1029
    (of_tiles (s:=1527927) [257,258,256,258] (by decide +kernel))
    (of_tiles (s:=1528956) [256,261,256,256] (by decide +kernel)))))
    (@join 1529985 4133 4140
    (@join 1529985 2073 2060
    (@join 1529985 1036 1037
    (of_tiles (s:=1529985) [256,258,266,256] (by decide +kernel))
    (of_tiles (s:=1531021) [257,260,256,264] (by decide +kernel)))
    (@join 1532058 1029 1031
    (of_tiles (s:=1532058) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=1533087) [256,261,256,258] (by decide +kernel))))
    (@join 1534118 2076 2064
    (@join 1534118 1040 1036
    (of_tiles (s:=1534118) [261,262,259,258] (by decide +kernel))
    (of_tiles (s:=1535158) [256,258,263,259] (by decide +kernel)))
    (@join 1536194 1034 1030
    (of_tiles (s:=1536194) [256,256,256,266] (by decide +kernel))
    (of_tiles (s:=1537228) [260,257,256,257] (by decide +kernel))))))
    (@join 1538258 8276 8257
    (@join 1538258 4148 4128
    (@join 1538258 2088 2060
    (@join 1538258 1052 1036
    (of_tiles (s:=1538258) [268,259,263,262] (by decide +kernel))
    (of_tiles (s:=1539310) [256,262,256,262] (by decide +kernel)))
    (@join 1540346 1035 1025
    (of_tiles (s:=1540346) [262,259,258,256] (by decide +kernel))
    (of_tiles (s:=1541381) [256,256,256,257] (by decide +kernel))))
    (@join 1542406 2063 2065
    (@join 1542406 1032 1031
    (of_tiles (s:=1542406) [260,256,257,259] (by decide +kernel))
    (of_tiles (s:=1543438) [256,259,260,256] (by decide +kernel)))
    (@join 1544469 1029 1036
    (of_tiles (s:=1544469) [257,260,256,256] (by decide +kernel))
    (of_tiles (s:=1545498) [261,256,258,261] (by decide +kernel)))))
    (@join 1546534 4132 4125
    (@join 1546534 2069 2063
    (@join 1546534 1035 1034
    (of_tiles (s:=1546534) [262,260,257,256] (by decide +kernel))
    (of_tiles (s:=1547569) [258,263,257,256] (by decide +kernel)))
    (@join 1548603 1034 1029
    (of_tiles (s:=1548603) [259,258,261,256] (by decide +kernel))
    (of_tiles (s:=1549637) [256,256,261,256] (by decide +kernel))))
    (@join 1550666 2058 2067
    (@join 1550666 1031 1027
    (of_tiles (s:=1550666) [262,256,257,256] (by decide +kernel))
    (of_tiles (s:=1551697) [258,256,257,256] (by decide +kernel)))
    (@join 1552724 1034 1033
    (of_tiles (s:=1552724) [262,256,260,256] (by decide +kernel))
    (of_tiles (s:=1553758) [259,259,259,256] (by decide +kernel)))))))
    (@join 1554791 16556 16490
    (@join 1554791 8261 8295
    (@join 1554791 4133 4128
    (@join 1554791 2061 2072
    (@join 1554791 1034 1027
    (of_tiles (s:=1554791) [258,260,260,256] (by decide +kernel))
    (of_tiles (s:=1555825) [257,256,257,257] (by decide +kernel)))
    (@join 1556852 1029 1043
    (of_tiles (s:=1556852) [257,256,260,256] (by decide +kernel))
    (of_tiles (s:=1557881) [256,272,256,259] (by decide +kernel))))
    (@join 1558924 2067 2061
    (@join 1558924 1038 1029
    (of_tiles (s:=1558924) [265,256,256,261] (by decide +kernel))
    (of_tiles (s:=1559962) [256,256,256,261] (by decide +kernel)))
    (@join 1560991 1027 1034
    (of_tiles (s:=1560991) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=1562018) [258,257,262,257] (by decide +kernel)))))
    (@join 1563052 4145 4150
    (@join 1563052 2077 2068
    (@join 1563052 1028 1049
    (of_tiles (s:=1563052) [260,256,256,256] (by decide +kernel))
    (of_tiles (s:=1564080) [260,264,259,266] (by decide +kernel)))
    (@join 1565129 1037 1031
    (of_tiles (s:=1565129) [256,265,258,258] (by decide +kernel))
    (of_tiles (s:=1566166) [257,257,257,260] (by decide +kernel))))
    (@join 1567197 2080 2070
    (@join 1567197 1043 1037
    (of_tiles (s:=1567197) [256,270,261,256] (by decide +kernel))
    (of_tiles (s:=1568240) [259,256,256,266] (by decide +kernel)))
    (@join 1569277 1034 1036
    (of_tiles (s:=1569277) [256,260,260,258] (by decide +kernel))
    (of_tiles (s:=1570311) [259,257,263,257] (by decide +kernel))))))
    (@join 1571347 8246 8244
    (@join 1571347 4118 4128
    (@join 1571347 2056 2062
    (@join 1571347 1027 1029
    (of_tiles (s:=1571347) [256,259,256,256] (by decide +kernel))
    (of_tiles (s:=1572374) [258,259,256,256] (by decide +kernel)))
    (@join 1573403 1035 1027
    (of_tiles (s:=1573403) [258,257,256,264] (by decide +kernel))
    (of_tiles (s:=1574438) [256,256,256,259] (by decide +kernel))))
    (@join 1575465 2067 2061
    (@join 1575465 1034 1033
    (of_tiles (s:=1575465) [256,258,256,264] (by decide +kernel))
    (of_tiles (s:=1576499) [256,257,261,259] (by decide +kernel)))
    (@join 1577532 1027 1034
    (of_tiles (s:=1577532) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=1578559) [256,258,256,264] (by decide +kernel)))))
    (@join 1579593 4121 4123
    (@join 1579593 2056 2065
    (@join 1579593 1027 1029
    (of_tiles (s:=1579593) [256,257,256,258] (by decide +kernel))
    (of_tiles (s:=1580620) [256,256,261,256] (by decide +kernel)))
    (@join 1581649 1029 1036
    (of_tiles (s:=1581649) [259,258,256,256] (by decide +kernel))
    (of_tiles (s:=1582678) [256,259,257,264] (by decide +kernel))))
    (@join 1583714 2054 2069
    (@join 1583714 1029 1025
    (of_tiles (s:=1583714) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=1584743) [256,256,257,256] (by decide +kernel)))
    (@join 1585768 1033 1036
    (of_tiles (s:=1585768) [256,259,261,257] (by decide +kernel))
    (of_tiles (s:=1586801) [258,257,265,256] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1587837 : Block 1587837 132336 :=
  (@join 1587837 66189 66147
    (@join 1587837 33109 33080
    (@join 1587837 16572 16537
    (@join 1587837 8301 8271
    (@join 1587837 4154 4147
    (@join 1587837 2074 2080
    (@join 1587837 1036 1038
    (of_tiles (s:=1587837) [260,264,256,256] (by decide +kernel))
    (of_tiles (s:=1588873) [258,257,266,257] (by decide +kernel)))
    (@join 1589911 1045 1035
    (of_tiles (s:=1589911) [256,260,268,261] (by decide +kernel))
    (of_tiles (s:=1590956) [261,257,257,260] (by decide +kernel))))
    (@join 1591991 2071 2076
    (@join 1591991 1037 1034
    (of_tiles (s:=1591991) [256,256,261,264] (by decide +kernel))
    (of_tiles (s:=1593028) [256,262,256,260] (by decide +kernel)))
    (@join 1594062 1040 1036
    (of_tiles (s:=1594062) [256,257,263,264] (by decide +kernel))
    (of_tiles (s:=1595102) [259,260,256,261] (by decide +kernel)))))
    (@join 1596138 4132 4139
    (@join 1596138 2075 2057
    (@join 1596138 1032 1043
    (of_tiles (s:=1596138) [257,256,257,262] (by decide +kernel))
    (of_tiles (s:=1597170) [273,257,256,257] (by decide +kernel)))
    (@join 1598213 1031 1026
    (of_tiles (s:=1598213) [256,256,263,256] (by decide +kernel))
    (of_tiles (s:=1599244) [258,256,256,256] (by decide +kernel))))
    (@join 1600270 2061 2078
    (@join 1600270 1031 1030
    (of_tiles (s:=1600270) [259,260,256,256] (by decide +kernel))
    (of_tiles (s:=1601301) [260,257,256,257] (by decide +kernel)))
    (@join 1602331 1041 1037
    (of_tiles (s:=1602331) [265,256,260,260] (by decide +kernel))
    (of_tiles (s:=1603372) [259,263,256,259] (by decide +kernel))))))
    (@join 1604409 8288 8249
    (@join 1604409 4127 4161
    (@join 1604409 2064 2063
    (@join 1604409 1030 1034
    (of_tiles (s:=1604409) [256,261,257,256] (by decide +kernel))
    (of_tiles (s:=1605439) [262,256,259,257] (by decide +kernel)))
    (@join 1606473 1037 1026
    (of_tiles (s:=1606473) [257,266,256,258] (by decide +kernel))
    (of_tiles (s:=1607510) [256,256,258,256] (by decide +kernel))))
    (@join 1608536 2068 2093
    (@join 1608536 1031 1037
    (of_tiles (s:=1608536) [261,256,256,258] (by decide +kernel))
    (of_tiles (s:=1609567) [259,261,259,258] (by decide +kernel)))
    (@join 1610604 1048 1045
    (of_tiles (s:=1610604) [256,258,268,266] (by decide +kernel))
    (of_tiles (s:=1611652) [258,259,260,268] (by decide +kernel)))))
    (@join 1612697 4117 4132
    (@join 1612697 2057 2060
    (@join 1612697 1028 1029
    (of_tiles (s:=1612697) [256,256,257,259] (by decide +kernel))
    (of_tiles (s:=1613725) [259,256,257,257] (by decide +kernel)))
    (@join 1614754 1031 1029
    (of_tiles (s:=1614754) [263,256,256,256] (by decide +kernel))
    (of_tiles (s:=1615785) [259,257,257,256] (by decide +kernel))))
    (@join 1616814 2070 2062
    (@join 1616814 1036 1034
    (of_tiles (s:=1616814) [256,268,256,256] (by decide +kernel))
    (of_tiles (s:=1617850) [257,261,257,259] (by decide +kernel)))
    (@join 1618884 1031 1031
    (of_tiles (s:=1618884) [256,259,260,256] (by decide +kernel))
    (of_tiles (s:=1619915) [257,260,256,258] (by decide +kernel)))))))
    (@join 1620946 16531 16549
    (@join 1620946 8267 8264
    (@join 1620946 4128 4139
    (@join 1620946 2063 2065
    (@join 1620946 1029 1034
    (of_tiles (s:=1620946) [259,257,257,256] (by decide +kernel))
    (of_tiles (s:=1621975) [257,261,260,256] (by decide +kernel)))
    (@join 1623009 1031 1034
    (of_tiles (s:=1623009) [256,261,256,258] (by decide +kernel))
    (of_tiles (s:=1624040) [259,263,256,256] (by decide +kernel))))
    (@join 1625074 2072 2067
    (@join 1625074 1035 1037
    (of_tiles (s:=1625074) [262,258,259,256] (by decide +kernel))
    (of_tiles (s:=1626109) [258,256,260,263] (by decide +kernel)))
    (@join 1627146 1036 1031
    (of_tiles (s:=1627146) [257,265,258,256] (by decide +kernel))
    (of_tiles (s:=1628182) [258,256,256,261] (by decide +kernel)))))
    (@join 1629213 4137 4127
    (@join 1629213 2051 2086
    (@join 1629213 1024 1027
    (of_tiles (s:=1629213) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1630237) [257,256,258,256] (by decide +kernel)))
    (@join 1631264 1043 1043
    (of_tiles (s:=1631264) [262,261,256,264] (by decide +kernel))
    (of_tiles (s:=1632307) [263,256,256,268] (by decide +kernel))))
    (@join 1633350 2067 2060
    (@join 1633350 1034 1033
    (of_tiles (s:=1633350) [257,259,262,256] (by decide +kernel))
    (of_tiles (s:=1634384) [257,256,257,263] (by decide +kernel)))
    (@join 1635417 1029 1031
    (of_tiles (s:=1635417) [259,258,256,256] (by decide +kernel))
    (of_tiles (s:=1636446) [258,256,261,256] (by decide +kernel))))))
    (@join 1637477 8284 8265
    (@join 1637477 4141 4143
    (@join 1637477 2063 2078
    (@join 1637477 1034 1029
    (of_tiles (s:=1637477) [256,261,256,261] (by decide +kernel))
    (of_tiles (s:=1638511) [258,256,256,259] (by decide +kernel)))
    (@join 1639540 1041 1037
    (of_tiles (s:=1639540) [267,260,256,258] (by decide +kernel))
    (of_tiles (s:=1640581) [259,262,260,256] (by decide +kernel))))
    (@join 1641618 2074 2069
    (@join 1641618 1045 1029
    (of_tiles (s:=1641618) [260,262,257,266] (by decide +kernel))
    (of_tiles (s:=1642663) [259,256,256,258] (by decide +kernel)))
    (@join 1643692 1037 1032
    (of_tiles (s:=1643692) [259,257,256,265] (by decide +kernel))
    (of_tiles (s:=1644729) [259,256,261,256] (by decide +kernel)))))
    (@join 1645761 4125 4140
    (@join 1645761 2061 2064
    (@join 1645761 1031 1030
    (of_tiles (s:=1645761) [257,256,262,256] (by decide +kernel))
    (of_tiles (s:=1646792) [260,257,256,257] (by decide +kernel)))
    (@join 1647822 1034 1030
    (of_tiles (s:=1647822) [256,259,262,257] (by decide +kernel))
    (of_tiles (s:=1648856) [256,256,262,256] (by decide +kernel))))
    (@join 1649886 2073 2067
    (@join 1649886 1044 1029
    (of_tiles (s:=1649886) [260,256,256,272] (by decide +kernel))
    (of_tiles (s:=1650930) [256,256,257,260] (by decide +kernel)))
    (@join 1651959 1038 1029
    (of_tiles (s:=1651959) [257,256,268,257] (by decide +kernel))
    (of_tiles (s:=1652997) [256,260,257,256] (by decide +kernel))))))))
    (@join 1654026 33063 33084
    (@join 1654026 16534 16529
    (@join 1654026 8262 8272
    (@join 1654026 4115 4147
    (@join 1654026 2063 2052
    (@join 1654026 1034 1029
    (of_tiles (s:=1654026) [261,257,256,260] (by decide +kernel))
    (of_tiles (s:=1655060) [257,256,257,259] (by decide +kernel)))
    (@join 1656089 1024 1028
    (of_tiles (s:=1656089) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1657113) [258,257,257,256] (by decide +kernel))))
    (@join 1658141 2073 2074
    (@join 1658141 1044 1029
    (of_tiles (s:=1658141) [260,257,270,257] (by decide +kernel))
    (of_tiles (s:=1659185) [256,258,259,256] (by decide +kernel)))
    (@join 1660214 1039 1035
    (of_tiles (s:=1660214) [261,266,256,256] (by decide +kernel))
    (of_tiles (s:=1661253) [259,263,257,256] (by decide +kernel)))))
    (@join 1662288 4138 4134
    (@join 1662288 2074 2064
    (@join 1662288 1050 1024
    (of_tiles (s:=1662288) [257,270,265,258] (by decide +kernel))
    (of_tiles (s:=1663338) [256,256,256,256] (by decide +kernel)))
    (@join 1664362 1030 1034
    (of_tiles (s:=1664362) [257,259,256,258] (by decide +kernel))
    (of_tiles (s:=1665392) [261,256,257,260] (by decide +kernel))))
    (@join 1666426 2060 2074
    (@join 1666426 1029 1031
    (of_tiles (s:=1666426) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=1667455) [256,257,260,258] (by decide +kernel)))
    (@join 1668486 1043 1031
    (of_tiles (s:=1668486) [261,262,256,264] (by decide +kernel))
    (of_tiles (s:=1669529) [257,256,259,259] (by decide +kernel))))))
    (@join 1670560 8260 8269
    (@join 1670560 4128 4132
    (@join 1670560 2063 2065
    (@join 1670560 1027 1036
    (of_tiles (s:=1670560) [256,258,256,257] (by decide +kernel))
    (of_tiles (s:=1671587) [256,262,256,262] (by decide +kernel)))
    (@join 1672623 1031 1034
    (of_tiles (s:=1672623) [258,260,256,257] (by decide +kernel))
    (of_tiles (s:=1673654) [256,262,256,260] (by decide +kernel))))
    (@join 1674688 2058 2074
    (@join 1674688 1028 1030
    (of_tiles (s:=1674688) [256,257,256,259] (by decide +kernel))
    (of_tiles (s:=1675716) [258,256,259,257] (by decide +kernel)))
    (@join 1676746 1038 1036
    (of_tiles (s:=1676746) [257,258,267,256] (by decide +kernel))
    (of_tiles (s:=1677784) [259,265,256,256] (by decide +kernel)))))
    (@join 1678820 4125 4144
    (@join 1678820 2058 2067
    (@join 1678820 1027 1031
    (of_tiles (s:=1678820) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=1679847) [258,260,257,256] (by decide +kernel)))
    (@join 1680878 1038 1029
    (of_tiles (s:=1680878) [257,263,260,258] (by decide +kernel))
    (of_tiles (s:=1681916) [260,256,256,257] (by decide +kernel))))
    (@join 1682945 2065 2079
    (@join 1682945 1037 1028
    (of_tiles (s:=1682945) [259,259,261,258] (by decide +kernel))
    (of_tiles (s:=1683982) [259,256,257,256] (by decide +kernel)))
    (@join 1685010 1041 1038
    (of_tiles (s:=1685010) [259,259,262,261] (by decide +kernel))
    (of_tiles (s:=1686051) [265,256,260,257] (by decide +kernel)))))))
    (@join 1687089 16542 16542
    (@join 1687089 8260 8282
    (@join 1687089 4126 4134
    (@join 1687089 2061 2065
    (@join 1687089 1024 1037
    (of_tiles (s:=1687089) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1688113) [260,257,258,262] (by decide +kernel)))
    (@join 1689150 1033 1032
    (of_tiles (s:=1689150) [260,256,260,257] (by decide +kernel))
    (of_tiles (s:=1690183) [256,256,256,264] (by decide +kernel))))
    (@join 1691215 2071 2063
    (@join 1691215 1034 1037
    (of_tiles (s:=1691215) [256,260,256,262] (by decide +kernel))
    (of_tiles (s:=1692249) [261,256,264,256] (by decide +kernel)))
    (@join 1693286 1031 1032
    (of_tiles (s:=1693286) [258,256,259,258] (by decide +kernel))
    (of_tiles (s:=1694317) [260,257,259,256] (by decide +kernel)))))
    (@join 1695349 4149 4133
    (@join 1695349 2075 2074
    (@join 1695349 1032 1043
    (of_tiles (s:=1695349) [260,256,259,257] (by decide +kernel))
    (of_tiles (s:=1696381) [257,263,264,259] (by decide +kernel)))
    (@join 1697424 1047 1027
    (of_tiles (s:=1697424) [256,267,260,264] (by decide +kernel))
    (of_tiles (s:=1698471) [256,256,256,259] (by decide +kernel))))
    (@join 1699498 2070 2063
    (@join 1699498 1036 1034
    (of_tiles (s:=1699498) [256,264,260,256] (by decide +kernel))
    (of_tiles (s:=1700534) [257,256,264,257] (by decide +kernel)))
    (@join 1701568 1029 1034
    (of_tiles (s:=1701568) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=1702597) [261,257,260,256] (by decide +kernel))))))
    (@join 1703631 8278 8264
    (@join 1703631 4146 4132
    (@join 1703631 2081 2065
    (@join 1703631 1044 1037
    (of_tiles (s:=1703631) [256,261,262,265] (by decide +kernel))
    (of_tiles (s:=1704675) [262,256,259,260] (by decide +kernel)))
    (@join 1705712 1029 1036
    (of_tiles (s:=1705712) [256,257,256,260] (by decide +kernel))
    (of_tiles (s:=1706741) [256,256,264,260] (by decide +kernel))))
    (@join 1707777 2070 2062
    (@join 1707777 1030 1040
    (of_tiles (s:=1707777) [256,256,262,256] (by decide +kernel))
    (of_tiles (s:=1708807) [258,264,262,256] (by decide +kernel)))
    (@join 1709847 1035 1027
    (of_tiles (s:=1709847) [262,257,260,256] (by decide +kernel))
    (of_tiles (s:=1710882) [256,256,259,256] (by decide +kernel)))))
    (@join 1711909 4132 4132
    (@join 1711909 2070 2062
    (@join 1711909 1031 1039
    (of_tiles (s:=1711909) [256,258,260,257] (by decide +kernel))
    (of_tiles (s:=1712940) [256,258,266,259] (by decide +kernel)))
    (@join 1713979 1028 1034
    (of_tiles (s:=1713979) [259,256,256,257] (by decide +kernel))
    (of_tiles (s:=1715007) [260,261,257,256] (by decide +kernel))))
    (@join 1716041 2075 2057
    (@join 1716041 1038 1037
    (of_tiles (s:=1716041) [256,270,256,256] (by decide +kernel))
    (of_tiles (s:=1717079) [264,257,259,257] (by decide +kernel)))
    (@join 1718116 1031 1026
    (of_tiles (s:=1718116) [256,260,256,259] (by decide +kernel))
    (of_tiles (s:=1719147) [257,257,256,256] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1720173 : Block 1720173 132286 :=
  (@join 1720173 66111 66175
    (@join 1720173 33076 33035
    (@join 1720173 16507 16569
    (@join 1720173 8263 8244
    (@join 1720173 4128 4135
    (@join 1720173 2068 2060
    (@join 1720173 1038 1030
    (of_tiles (s:=1720173) [257,259,266,256] (by decide +kernel))
    (of_tiles (s:=1721211) [256,259,256,259] (by decide +kernel)))
    (@join 1722241 1028 1032
    (of_tiles (s:=1722241) [257,257,256,258] (by decide +kernel))
    (of_tiles (s:=1723269) [260,256,260,256] (by decide +kernel))))
    (@join 1724301 2070 2065
    (@join 1724301 1041 1029
    (of_tiles (s:=1724301) [260,259,258,264] (by decide +kernel))
    (of_tiles (s:=1725342) [256,259,258,256] (by decide +kernel)))
    (@join 1726371 1028 1037
    (of_tiles (s:=1726371) [258,256,258,256] (by decide +kernel))
    (of_tiles (s:=1727399) [264,258,256,259] (by decide +kernel)))))
    (@join 1728436 4123 4121
    (@join 1728436 2065 2058
    (@join 1728436 1029 1036
    (of_tiles (s:=1728436) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=1729465) [264,260,256,256] (by decide +kernel)))
    (@join 1730501 1027 1031
    (of_tiles (s:=1730501) [256,258,256,257] (by decide +kernel))
    (of_tiles (s:=1731528) [258,260,257,256] (by decide +kernel))))
    (@join 1732559 2061 2060
    (@join 1732559 1028 1033
    (of_tiles (s:=1732559) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=1733587) [260,257,260,256] (by decide +kernel)))
    (@join 1734620 1031 1029
    (of_tiles (s:=1734620) [256,257,257,261] (by decide +kernel))
    (of_tiles (s:=1735651) [260,256,256,257] (by decide +kernel))))))
    (@join 1736680 8295 8274
    (@join 1736680 4148 4147
    (@join 1736680 2074 2074
    (@join 1736680 1045 1029
    (of_tiles (s:=1736680) [261,263,260,261] (by decide +kernel))
    (of_tiles (s:=1737725) [256,259,258,256] (by decide +kernel)))
    (@join 1738754 1034 1040
    (of_tiles (s:=1738754) [256,261,256,261] (by decide +kernel))
    (of_tiles (s:=1739788) [264,262,257,257] (by decide +kernel))))
    (@join 1740828 2073 2074
    (@join 1740828 1031 1042
    (of_tiles (s:=1740828) [256,256,263,256] (by decide +kernel))
    (of_tiles (s:=1741859) [260,256,270,256] (by decide +kernel)))
    (@join 1742901 1040 1034
    (of_tiles (s:=1742901) [256,261,263,260] (by decide +kernel))
    (of_tiles (s:=1743941) [259,258,260,257] (by decide +kernel)))))
    (@join 1744975 4146 4128
    (@join 1744975 2071 2075
    (@join 1744975 1031 1040
    (of_tiles (s:=1744975) [256,261,258,256] (by decide +kernel))
    (of_tiles (s:=1746006) [259,257,263,261] (by decide +kernel)))
    (@join 1747046 1041 1034
    (of_tiles (s:=1747046) [265,256,259,261] (by decide +kernel))
    (of_tiles (s:=1748087) [257,264,257,256] (by decide +kernel))))
    (@join 1749121 2058 2070
    (@join 1749121 1032 1026
    (of_tiles (s:=1749121) [258,256,260,258] (by decide +kernel))
    (of_tiles (s:=1750153) [256,257,256,257] (by decide +kernel)))
    (@join 1751179 1029 1041
    (of_tiles (s:=1751179) [257,257,259,256] (by decide +kernel))
    (of_tiles (s:=1752208) [261,257,259,264] (by decide +kernel)))))))
    (@join 1753249 16525 16510
    (@join 1753249 8264 8261
    (@join 1753249 4118 4146
    (@join 1753249 2058 2060
    (@join 1753249 1027 1031
    (of_tiles (s:=1753249) [256,256,258,257] (by decide +kernel))
    (of_tiles (s:=1754276) [260,258,256,257] (by decide +kernel)))
    (@join 1755307 1027 1033
    (of_tiles (s:=1755307) [256,257,257,257] (by decide +kernel))
    (of_tiles (s:=1756334) [259,256,261,257] (by decide +kernel))))
    (@join 1757367 2090 2056
    (@join 1757367 1047 1043
    (of_tiles (s:=1757367) [263,264,263,257] (by decide +kernel))
    (of_tiles (s:=1758414) [260,260,267,256] (by decide +kernel)))
    (@join 1759457 1025 1031
    (of_tiles (s:=1759457) [257,256,256,256] (by decide +kernel))
    (of_tiles (s:=1760482) [259,256,258,258] (by decide +kernel)))))
    (@join 1761513 4135 4126
    (@join 1761513 2077 2058
    (@join 1761513 1048 1029
    (of_tiles (s:=1761513) [256,267,261,264] (by decide +kernel))
    (of_tiles (s:=1762561) [256,260,257,256] (by decide +kernel)))
    (@join 1763590 1028 1030
    (of_tiles (s:=1763590) [256,257,259,256] (by decide +kernel))
    (of_tiles (s:=1764618) [258,259,256,257] (by decide +kernel))))
    (@join 1765648 2063 2063
    (@join 1765648 1032 1031
    (of_tiles (s:=1765648) [257,260,257,258] (by decide +kernel))
    (of_tiles (s:=1766680) [256,256,260,259] (by decide +kernel)))
    (@join 1767711 1028 1035
    (of_tiles (s:=1767711) [256,256,256,260] (by decide +kernel))
    (of_tiles (s:=1768739) [257,256,264,258] (by decide +kernel))))))
    (@join 1769774 8273 8237
    (@join 1769774 4138 4135
    (@join 1769774 2062 2076
    (@join 1769774 1031 1031
    (of_tiles (s:=1769774) [256,259,257,259] (by decide +kernel))
    (of_tiles (s:=1770805) [256,262,256,257] (by decide +kernel)))
    (@join 1771836 1043 1033
    (of_tiles (s:=1771836) [262,258,262,261] (by decide +kernel))
    (of_tiles (s:=1772879) [259,257,256,261] (by decide +kernel))))
    (@join 1773912 2071 2064
    (@join 1773912 1034 1037
    (of_tiles (s:=1773912) [261,260,256,257] (by decide +kernel))
    (of_tiles (s:=1774946) [257,263,260,257] (by decide +kernel)))
    (@join 1775983 1030 1034
    (of_tiles (s:=1775983) [256,261,257,256] (by decide +kernel))
    (of_tiles (s:=1777013) [260,256,256,262] (by decide +kernel)))))
    (@join 1778047 4119 4118
    (@join 1778047 2053 2066
    (@join 1778047 1027 1026
    (of_tiles (s:=1778047) [257,256,258,256] (by decide +kernel))
    (of_tiles (s:=1779074) [256,257,257,256] (by decide +kernel)))
    (@join 1780100 1037 1029
    (of_tiles (s:=1780100) [264,259,256,258] (by decide +kernel))
    (of_tiles (s:=1781137) [259,256,256,258] (by decide +kernel))))
    (@join 1782166 2059 2059
    (@join 1782166 1033 1026
    (of_tiles (s:=1782166) [257,256,259,261] (by decide +kernel))
    (of_tiles (s:=1783199) [256,256,256,258] (by decide +kernel)))
    (@join 1784225 1026 1033
    (of_tiles (s:=1784225) [256,256,256,258] (by decide +kernel))
    (of_tiles (s:=1785251) [262,256,258,257] (by decide +kernel))))))))
    (@join 1786284 33094 33081
    (@join 1786284 16553 16541
    (@join 1786284 8270 8283
    (@join 1786284 4139 4131
    (@join 1786284 2068 2071
    (@join 1786284 1038 1030
    (of_tiles (s:=1786284) [257,261,264,256] (by decide +kernel))
    (of_tiles (s:=1787322) [256,257,260,257] (by decide +kernel)))
    (@join 1788352 1037 1034
    (of_tiles (s:=1788352) [256,264,259,258] (by decide +kernel))
    (of_tiles (s:=1789389) [260,257,256,261] (by decide +kernel))))
    (@join 1790423 2058 2073
    (@join 1790423 1030 1028
    (of_tiles (s:=1790423) [257,256,260,257] (by decide +kernel))
    (of_tiles (s:=1791453) [256,257,259,256] (by decide +kernel)))
    (@join 1792481 1025 1048
    (of_tiles (s:=1792481) [256,256,256,257] (by decide +kernel))
    (of_tiles (s:=1793506) [256,267,266,259] (by decide +kernel)))))
    (@join 1794554 4139 4144
    (@join 1794554 2076 2063
    (@join 1794554 1040 1036
    (of_tiles (s:=1794554) [262,258,256,264] (by decide +kernel))
    (of_tiles (s:=1795594) [256,258,266,256] (by decide +kernel)))
    (@join 1796630 1029 1034
    (of_tiles (s:=1796630) [256,261,256,256] (by decide +kernel))
    (of_tiles (s:=1797659) [256,260,259,259] (by decide +kernel))))
    (@join 1798693 2084 2060
    (@join 1798693 1055 1029
    (of_tiles (s:=1798693) [264,259,258,274] (by decide +kernel))
    (of_tiles (s:=1799748) [256,256,261,256] (by decide +kernel)))
    (@join 1800777 1029 1031
    (of_tiles (s:=1800777) [258,259,256,256] (by decide +kernel))
    (of_tiles (s:=1801806) [256,256,260,259] (by decide +kernel))))))
    (@join 1802837 8288 8253
    (@join 1802837 4145 4143
    (@join 1802837 2081 2064
    (@join 1802837 1043 1038
    (of_tiles (s:=1802837) [259,271,256,257] (by decide +kernel))
    (of_tiles (s:=1803880) [256,261,258,263] (by decide +kernel)))
    (@join 1804918 1033 1031
    (of_tiles (s:=1804918) [257,260,256,260] (by decide +kernel))
    (of_tiles (s:=1805951) [258,256,257,260] (by decide +kernel))))
    (@join 1806982 2076 2067
    (@join 1806982 1039 1037
    (of_tiles (s:=1806982) [256,266,261,256] (by decide +kernel))
    (of_tiles (s:=1808021) [256,258,266,257] (by decide +kernel)))
    (@join 1809058 1030 1037
    (of_tiles (s:=1809058) [260,257,256,257] (by decide +kernel))
    (of_tiles (s:=1810088) [264,257,256,260] (by decide +kernel)))))
    (@join 1811125 4123 4130
    (@join 1811125 2063 2060
    (@join 1811125 1030 1033
    (of_tiles (s:=1811125) [259,259,256,256] (by decide +kernel))
    (of_tiles (s:=1812155) [256,265,256,256] (by decide +kernel)))
    (@join 1813188 1029 1031
    (of_tiles (s:=1813188) [256,259,256,258] (by decide +kernel))
    (of_tiles (s:=1814217) [256,256,261,258] (by decide +kernel))))
    (@join 1815248 2062 2068
    (@join 1815248 1028 1034
    (of_tiles (s:=1815248) [258,258,256,256] (by decide +kernel))
    (of_tiles (s:=1816276) [260,257,260,257] (by decide +kernel)))
    (@join 1817310 1027 1041
    (of_tiles (s:=1817310) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=1818337) [257,257,258,269] (by decide +kernel)))))))
    (@join 1819378 16560 16521
    (@join 1819378 8279 8281
    (@join 1819378 4136 4143
    (@join 1819378 2072 2064
    (@join 1819378 1041 1031
    (of_tiles (s:=1819378) [256,257,272,256] (by decide +kernel))
    (of_tiles (s:=1820419) [258,257,259,257] (by decide +kernel)))
    (@join 1821450 1031 1033
    (of_tiles (s:=1821450) [261,256,257,257] (by decide +kernel))
    (of_tiles (s:=1822481) [259,258,260,256] (by decide +kernel))))
    (@join 1823514 2084 2059
    (@join 1823514 1032 1052
    (of_tiles (s:=1823514) [264,256,256,256] (by decide +kernel))
    (of_tiles (s:=1824546) [259,256,280,257] (by decide +kernel)))
    (@join 1825598 1025 1034
    (of_tiles (s:=1825598) [256,256,256,257] (by decide +kernel))
    (of_tiles (s:=1826623) [258,264,256,256] (by decide +kernel)))))
    (@join 1827657 4134 4147
    (@join 1827657 2062 2072
    (@join 1827657 1033 1029
    (of_tiles (s:=1827657) [258,256,256,263] (by decide +kernel))
    (of_tiles (s:=1828690) [258,258,256,257] (by decide +kernel)))
    (@join 1829719 1036 1036
    (of_tiles (s:=1829719) [266,257,257,256] (by decide +kernel))
    (of_tiles (s:=1830755) [256,258,262,260] (by decide +kernel))))
    (@join 1831791 2077 2070
    (@join 1831791 1025 1052
    (of_tiles (s:=1831791) [257,256,256,256] (by decide +kernel))
    (of_tiles (s:=1832816) [263,261,259,269] (by decide +kernel)))
    (@join 1833868 1028 1042
    (of_tiles (s:=1833868) [256,256,260,256] (by decide +kernel))
    (of_tiles (s:=1834896) [257,256,272,257] (by decide +kernel))))))
    (@join 1835938 8250 8271
    (@join 1835938 4132 4118
    (@join 1835938 2058 2074
    (@join 1835938 1025 1033
    (of_tiles (s:=1835938) [256,257,256,256] (by decide +kernel))
    (of_tiles (s:=1836963) [263,256,258,256] (by decide +kernel)))
    (@join 1837996 1040 1034
    (of_tiles (s:=1837996) [258,256,264,262] (by decide +kernel))
    (of_tiles (s:=1839036) [256,257,259,262] (by decide +kernel))))
    (@join 1840070 2057 2061
    (@join 1840070 1026 1031
    (of_tiles (s:=1840070) [257,256,256,257] (by decide +kernel))
    (of_tiles (s:=1841096) [260,256,257,258] (by decide +kernel)))
    (@join 1842127 1030 1031
    (of_tiles (s:=1842127) [257,257,256,260] (by decide +kernel))
    (of_tiles (s:=1843157) [257,256,256,262] (by decide +kernel)))))
    (@join 1844188 4123 4148
    (@join 1844188 2056 2067
    (@join 1844188 1029 1027
    (of_tiles (s:=1844188) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=1845217) [258,256,256,257] (by decide +kernel)))
    (@join 1846244 1036 1031
    (of_tiles (s:=1846244) [256,261,257,262] (by decide +kernel))
    (of_tiles (s:=1847280) [256,262,257,256] (by decide +kernel))))
    (@join 1848311 2071 2077
    (@join 1848311 1036 1035
    (of_tiles (s:=1848311) [257,263,259,257] (by decide +kernel))
    (of_tiles (s:=1849347) [257,259,258,261] (by decide +kernel)))
    (@join 1850382 1040 1037
    (of_tiles (s:=1850382) [263,260,260,257] (by decide +kernel))
    (of_tiles (s:=1851422) [256,263,262,256] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1852459 : Block 1852459 132291 :=
  (@join 1852459 66186 66105
    (@join 1852459 33063 33123
    (@join 1852459 16508 16555
    (@join 1852459 8238 8270
    (@join 1852459 4124 4114
    (@join 1852459 2064 2060
    (@join 1852459 1035 1029
    (of_tiles (s:=1852459) [260,259,256,260] (by decide +kernel))
    (of_tiles (s:=1853494) [256,256,260,257] (by decide +kernel)))
    (@join 1854523 1029 1031
    (of_tiles (s:=1854523) [256,257,260,256] (by decide +kernel))
    (of_tiles (s:=1855552) [256,256,258,261] (by decide +kernel))))
    (@join 1856583 2063 2051
    (@join 1856583 1034 1029
    (of_tiles (s:=1856583) [261,256,259,258] (by decide +kernel))
    (of_tiles (s:=1857617) [256,256,261,256] (by decide +kernel)))
    (@join 1858646 1026 1025
    (of_tiles (s:=1858646) [256,256,258,256] (by decide +kernel))
    (of_tiles (s:=1859672) [257,256,256,256] (by decide +kernel)))))
    (@join 1860697 4131 4139
    (@join 1860697 2062 2069
    (@join 1860697 1031 1031
    (of_tiles (s:=1860697) [259,256,256,260] (by decide +kernel))
    (of_tiles (s:=1861728) [259,256,260,256] (by decide +kernel)))
    (@join 1862759 1040 1029
    (of_tiles (s:=1862759) [259,261,256,264] (by decide +kernel))
    (of_tiles (s:=1863799) [258,256,259,256] (by decide +kernel))))
    (@join 1864828 2071 2068
    (@join 1864828 1034 1037
    (of_tiles (s:=1864828) [260,257,261,256] (by decide +kernel))
    (of_tiles (s:=1865862) [262,258,260,257] (by decide +kernel)))
    (@join 1866899 1030 1038
    (of_tiles (s:=1866899) [256,256,262,256] (by decide +kernel))
    (of_tiles (s:=1867929) [260,256,266,256] (by decide +kernel))))))
    (@join 1868967 8275 8280
    (@join 1868967 4140 4135
    (@join 1868967 2078 2062
    (@join 1868967 1033 1045
    (of_tiles (s:=1868967) [258,256,260,259] (by decide +kernel))
    (of_tiles (s:=1870000) [259,263,264,259] (by decide +kernel)))
    (@join 1871045 1031 1031
    (of_tiles (s:=1871045) [256,257,262,256] (by decide +kernel))
    (of_tiles (s:=1872076) [256,261,256,258] (by decide +kernel))))
    (@join 1873107 2056 2079
    (@join 1873107 1027 1029
    (of_tiles (s:=1873107) [259,256,256,256] (by decide +kernel))
    (of_tiles (s:=1874134) [258,256,259,256] (by decide +kernel)))
    (@join 1875163 1036 1043
    (of_tiles (s:=1875163) [256,268,256,256] (by decide +kernel))
    (of_tiles (s:=1876199) [261,261,262,259] (by decide +kernel)))))
    (@join 1877242 4148 4132
    (@join 1877242 2068 2080
    (@join 1877242 1041 1027
    (of_tiles (s:=1877242) [258,256,258,269] (by decide +kernel))
    (of_tiles (s:=1878283) [257,256,258,256] (by decide +kernel)))
    (@join 1879310 1037 1043
    (of_tiles (s:=1879310) [256,264,258,259] (by decide +kernel))
    (of_tiles (s:=1880347) [262,265,256,260] (by decide +kernel))))
    (@join 1881390 2067 2065
    (@join 1881390 1032 1035
    (of_tiles (s:=1881390) [262,256,258,256] (by decide +kernel))
    (of_tiles (s:=1882422) [264,258,257,256] (by decide +kernel)))
    (@join 1883457 1034 1031
    (of_tiles (s:=1883457) [256,262,256,260] (by decide +kernel))
    (of_tiles (s:=1884491) [260,256,259,256] (by decide +kernel)))))))
    (@join 1885522 16549 16574
    (@join 1885522 8289 8260
    (@join 1885522 4149 4140
    (@join 1885522 2076 2073
    (@join 1885522 1039 1037
    (of_tiles (s:=1885522) [258,261,256,264] (by decide +kernel))
    (of_tiles (s:=1886561) [263,257,259,258] (by decide +kernel)))
    (@join 1887598 1037 1036
    (of_tiles (s:=1887598) [258,266,256,257] (by decide +kernel))
    (of_tiles (s:=1888635) [259,257,259,261] (by decide +kernel))))
    (@join 1889671 2065 2075
    (@join 1889671 1029 1036
    (of_tiles (s:=1889671) [257,260,256,256] (by decide +kernel))
    (of_tiles (s:=1890700) [261,256,258,261] (by decide +kernel)))
    (@join 1891736 1046 1029
    (of_tiles (s:=1891736) [262,259,268,257] (by decide +kernel))
    (of_tiles (s:=1892782) [256,260,257,256] (by decide +kernel)))))
    (@join 1893811 4127 4133
    (@join 1893811 2065 2062
    (@join 1893811 1032 1033
    (of_tiles (s:=1893811) [261,257,256,258] (by decide +kernel))
    (of_tiles (s:=1894843) [256,256,264,257] (by decide +kernel)))
    (@join 1895876 1028 1034
    (of_tiles (s:=1895876) [256,260,256,256] (by decide +kernel))
    (of_tiles (s:=1896904) [262,257,256,259] (by decide +kernel))))
    (@join 1897938 2075 2058
    (@join 1897938 1041 1034
    (of_tiles (s:=1897938) [258,256,261,266] (by decide +kernel))
    (of_tiles (s:=1898979) [257,261,256,260] (by decide +kernel)))
    (@join 1900013 1033 1025
    (of_tiles (s:=1900013) [259,256,262,256] (by decide +kernel))
    (of_tiles (s:=1901046) [257,256,256,256] (by decide +kernel))))))
    (@join 1902071 8272 8302
    (@join 1902071 4133 4139
    (@join 1902071 2067 2066
    (@join 1902071 1036 1031
    (of_tiles (s:=1902071) [264,256,260,256] (by decide +kernel))
    (of_tiles (s:=1903107) [257,256,257,261] (by decide +kernel)))
    (@join 1904138 1029 1037
    (of_tiles (s:=1904138) [256,260,257,256] (by decide +kernel))
    (of_tiles (s:=1905167) [257,263,259,258] (by decide +kernel))))
    (@join 1906204 2081 2058
    (@join 1906204 1045 1036
    (of_tiles (s:=1906204) [256,256,271,262] (by decide +kernel))
    (of_tiles (s:=1907249) [256,256,264,260] (by decide +kernel)))
    (@join 1908285 1027 1031
    (of_tiles (s:=1908285) [256,257,256,258] (by decide +kernel))
    (of_tiles (s:=1909312) [256,257,256,262] (by decide +kernel)))))
    (@join 1910343 4139 4163
    (@join 1910343 2065 2074
    (@join 1910343 1029 1036
    (of_tiles (s:=1910343) [256,256,260,257] (by decide +kernel))
    (of_tiles (s:=1911372) [256,260,259,261] (by decide +kernel)))
    (@join 1912408 1031 1043
    (of_tiles (s:=1912408) [258,260,256,257] (by decide +kernel))
    (of_tiles (s:=1913439) [269,256,262,256] (by decide +kernel))))
    (@join 1914482 2093 2070
    (@join 1914482 1040 1053
    (of_tiles (s:=1914482) [264,258,262,256] (by decide +kernel))
    (of_tiles (s:=1915522) [266,259,266,262] (by decide +kernel)))
    (@join 1916575 1033 1037
    (of_tiles (s:=1916575) [256,264,257,256] (by decide +kernel))
    (of_tiles (s:=1917608) [258,256,264,259] (by decide +kernel))))))))
    (@join 1918645 33082 33023
    (@join 1918645 16536 16546
    (@join 1918645 8274 8262
    (@join 1918645 4141 4133
    (@join 1918645 2074 2067
    (@join 1918645 1040 1034
    (of_tiles (s:=1918645) [256,264,262,258] (by decide +kernel))
    (of_tiles (s:=1919685) [256,263,256,259] (by decide +kernel)))
    (@join 1920719 1029 1038
    (of_tiles (s:=1920719) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=1921748) [258,256,258,266] (by decide +kernel))))
    (@join 1922786 2056 2077
    (@join 1922786 1027 1029
    (of_tiles (s:=1922786) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=1923813) [256,258,256,259] (by decide +kernel)))
    (@join 1924842 1032 1045
    (of_tiles (s:=1924842) [258,260,256,258] (by decide +kernel))
    (of_tiles (s:=1925874) [262,257,260,266] (by decide +kernel)))))
    (@join 1926919 4131 4131
    (@join 1926919 2071 2060
    (@join 1926919 1043 1028
    (of_tiles (s:=1926919) [263,261,259,260] (by decide +kernel))
    (of_tiles (s:=1927962) [256,256,256,260] (by decide +kernel)))
    (@join 1928990 1029 1031
    (of_tiles (s:=1928990) [257,256,260,256] (by decide +kernel))
    (of_tiles (s:=1930019) [258,260,257,256] (by decide +kernel))))
    (@join 1931050 2061 2070
    (@join 1931050 1026 1035
    (of_tiles (s:=1931050) [258,256,256,256] (by decide +kernel))
    (of_tiles (s:=1932076) [259,259,256,261] (by decide +kernel)))
    (@join 1933111 1039 1031
    (of_tiles (s:=1933111) [257,256,269,257] (by decide +kernel))
    (of_tiles (s:=1934150) [256,256,256,263] (by decide +kernel))))))
    (@join 1935181 8281 8265
    (@join 1935181 4149 4132
    (@join 1935181 2079 2070
    (@join 1935181 1043 1036
    (of_tiles (s:=1935181) [270,258,259,256] (by decide +kernel))
    (of_tiles (s:=1936224) [257,261,262,256] (by decide +kernel)))
    (@join 1937260 1036 1034
    (of_tiles (s:=1937260) [256,267,257,256] (by decide +kernel))
    (of_tiles (s:=1938296) [265,256,256,257] (by decide +kernel))))
    (@join 1939330 2071 2061
    (@join 1939330 1041 1030
    (of_tiles (s:=1939330) [264,259,262,256] (by decide +kernel))
    (of_tiles (s:=1940371) [256,257,261,256] (by decide +kernel)))
    (@join 1941401 1031 1030
    (of_tiles (s:=1941401) [261,256,258,256] (by decide +kernel))
    (of_tiles (s:=1942432) [256,259,258,257] (by decide +kernel)))))
    (@join 1943462 4143 4122
    (@join 1943462 2062 2081
    (@join 1943462 1027 1035
    (of_tiles (s:=1943462) [257,257,256,257] (by decide +kernel))
    (of_tiles (s:=1944489) [267,256,256,256] (by decide +kernel)))
    (@join 1945524 1051 1030
    (of_tiles (s:=1945524) [266,259,259,267] (by decide +kernel))
    (of_tiles (s:=1946575) [256,257,256,261] (by decide +kernel))))
    (@join 1947605 2065 2057
    (@join 1947605 1028 1037
    (of_tiles (s:=1947605) [256,256,256,260] (by decide +kernel))
    (of_tiles (s:=1948633) [264,256,256,261] (by decide +kernel)))
    (@join 1949670 1029 1028
    (of_tiles (s:=1949670) [256,258,256,259] (by decide +kernel))
    (of_tiles (s:=1950699) [256,256,256,260] (by decide +kernel)))))))
    (@join 1951727 16512 16511
    (@join 1951727 8271 8241
    (@join 1951727 4136 4135
    (@join 1951727 2077 2059
    (@join 1951727 1042 1035
    (of_tiles (s:=1951727) [257,258,270,257] (by decide +kernel))
    (of_tiles (s:=1952769) [262,256,258,259] (by decide +kernel)))
    (@join 1953804 1029 1030
    (of_tiles (s:=1953804) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=1954833) [258,256,260,256] (by decide +kernel))))
    (@join 1955863 2064 2071
    (@join 1955863 1035 1029
    (of_tiles (s:=1955863) [260,261,257,257] (by decide +kernel))
    (of_tiles (s:=1956898) [256,256,261,256] (by decide +kernel)))
    (@join 1957927 1036 1035
    (of_tiles (s:=1957927) [256,257,259,264] (by decide +kernel))
    (of_tiles (s:=1958963) [256,259,256,264] (by decide +kernel)))))
    (@join 1959998 4118 4123
    (@join 1959998 2061 2057
    (@join 1959998 1030 1031
    (of_tiles (s:=1959998) [257,257,260,256] (by decide +kernel))
    (of_tiles (s:=1961028) [258,259,257,257] (by decide +kernel)))
    (@join 1962059 1027 1030
    (of_tiles (s:=1962059) [256,257,257,257] (by decide +kernel))
    (of_tiles (s:=1963086) [256,262,256,256] (by decide +kernel))))
    (@join 1964116 2058 2065
    (@join 1964116 1029 1029
    (of_tiles (s:=1964116) [257,256,260,256] (by decide +kernel))
    (of_tiles (s:=1965145) [261,256,256,256] (by decide +kernel)))
    (@join 1966174 1039 1026
    (of_tiles (s:=1966174) [260,256,262,261] (by decide +kernel))
    (of_tiles (s:=1967213) [256,258,256,256] (by decide +kernel))))))
    (@join 1968239 8256 8255
    (@join 1968239 4135 4121
    (@join 1968239 2071 2064
    (@join 1968239 1031 1040
    (of_tiles (s:=1968239) [261,256,258,256] (by decide +kernel))
    (of_tiles (s:=1969270) [259,257,268,256] (by decide +kernel)))
    (@join 1970310 1031 1033
    (of_tiles (s:=1970310) [258,259,257,257] (by decide +kernel))
    (of_tiles (s:=1971341) [256,257,259,261] (by decide +kernel))))
    (@join 1972374 2061 2060
    (@join 1972374 1027 1034
    (of_tiles (s:=1972374) [256,256,256,259] (by decide +kernel))
    (of_tiles (s:=1973401) [257,257,256,264] (by decide +kernel)))
    (@join 1974435 1029 1031
    (of_tiles (s:=1974435) [260,256,256,257] (by decide +kernel))
    (of_tiles (s:=1975464) [260,256,256,259] (by decide +kernel)))))
    (@join 1976495 4118 4137
    (@join 1976495 2067 2051
    (@join 1976495 1034 1033
    (of_tiles (s:=1976495) [257,264,256,257] (by decide +kernel))
    (of_tiles (s:=1977529) [260,256,258,259] (by decide +kernel)))
    (@join 1978562 1024 1027
    (of_tiles (s:=1978562) [256,256,256,256] (by decide +kernel))
    (of_tiles (s:=1979586) [257,256,258,256] (by decide +kernel))))
    (@join 1980613 2066 2071
    (@join 1980613 1037 1029
    (of_tiles (s:=1980613) [264,259,257,257] (by decide +kernel))
    (of_tiles (s:=1981650) [256,256,261,256] (by decide +kernel)))
    (@join 1982679 1028 1043
    (of_tiles (s:=1982679) [256,258,258,256] (by decide +kernel))
    (of_tiles (s:=1983707) [269,257,258,259] (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tiles1984750 : Block 1984750 15250 :=
  (@join 1984750 7235 8015
    (@join 1984750 3101 4134
    (@join 1984750 1039 2062
    (of_tiles (s:=1984750) [256,258,263,262] (by decide +kernel))
    (@join 1985789 1037 1025
    (of_tiles (s:=1985789) [257,258,266,256] (by decide +kernel))
    (of_tiles (s:=1986826) [256,256,256,257] (by decide +kernel))))
    (@join 1987851 2069 2065
    (@join 1987851 1032 1037
    (of_tiles (s:=1987851) [256,258,256,262] (by decide +kernel))
    (of_tiles (s:=1988883) [261,256,264,256] (by decide +kernel)))
    (@join 1989920 1030 1035
    (of_tiles (s:=1989920) [256,256,256,262] (by decide +kernel))
    (of_tiles (s:=1990950) [262,256,259,258] (by decide +kernel)))))
    (@join 1991985 4127 3888
    (@join 1991985 2059 2068
    (@join 1991985 1029 1030
    (of_tiles (s:=1991985) [256,256,261,256] (by decide +kernel))
    (of_tiles (s:=1993014) [256,256,262,256] (by decide +kernel)))
    (@join 1994044 1033 1035
    (of_tiles (s:=1994044) [262,256,259,256] (by decide +kernel))
    (of_tiles (s:=1995077) [258,256,264,257] (by decide +kernel))))
    (@join 1996112 2072 1816
    (@join 1996112 1026 1046
    (of_tiles (s:=1996112) [256,258,256,256] (by decide +kernel))
    (of_tiles (s:=1997138) [262,266,261,257] (by decide +kernel)))
    (@join 1998184 1038 778
    (of_tiles (s:=1998184) [256,261,261,260] (by decide +kernel))
    (of_tiles (s:=1999222) [257,259,262] (by decide +kernel))))))

theorem finiteRange : Block 0 2000000 :=
  (@join 0 1058566 941434
    (@join 0 529189 529377
    (@join 0 264641 264548
    (@join 0 132270 132371
    tiles0
    tiles132270)
    (@join 264641 132299 132249
    tiles264641
    tiles396940))
    (@join 529189 264586 264791
    (@join 529189 132300 132286
    tiles529189
    tiles661489)
    (@join 793775 132386 132405
    tiles793775
    tiles926161)))
    (@join 1058566 529271 412163
    (@join 1058566 264647 264624
    (@join 1058566 132312 132335
    tiles1058566
    tiles1190878)
    (@join 1323213 132354 132270
    tiles1323213
    tiles1455567))
    (@join 1587837 264622 147541
    (@join 1587837 132336 132286
    tiles1587837
    tiles1720173)
    (@join 1852459 132291 15250
    tiles1852459
    tiles1984750))))

end GridFinite


namespace GridDensity

open Finset

/-- An upper bound on the average reciprocal degree precludes a small set
    of vertices all having fewer neighbors than the size of that set. -/
private theorem thin_side {m : ℕ} (d : Fin m → ℕ)
    (pos : ∀ v, 0 < d v) (bound : ∀ v, d v ≤ m)
    (budget : (∑ v, ((m : ℝ) / d v - 1)) < m / 2)
    (s : Finset (Fin m)) (ne : s.Nonempty) (small : 2*s.card ≤ m+1) :
    ∃ v ∈ s, s.card ≤ d v := by
  by_contra! fail
  let k : ℝ := s.card
  obtain ⟨v, hv⟩ := ne
  have hkNat : 1 < s.card := lt_of_le_of_lt (pos v) (fail v hv)
  have hk : 1 < k := by dsimp [k]; exact_mod_cast hkNat
  have hs : 2*k ≤ (m : ℝ)+1 := by dsimp [k]; exact_mod_cast small
  have hm : (0 : ℝ) ≤ m := by positivity
  have hsum : k * ((m : ℝ)/(k-1)-1) ≤ ∑ v, ((m : ℝ) / d v - 1) := by
    calc
      _ = ∑ _v ∈ s, ((m : ℝ)/(k-1)-1) := by simp [k, mul_sub]
      _ ≤ ∑ v ∈ s, ((m : ℝ)/d v-1) := by
        apply sum_le_sum
        intro i hi
        have hd : (d i : ℝ) + 1 ≤ k := by dsimp [k]; exact_mod_cast (show d i + 1 ≤ s.card from fail i hi)
        exact sub_le_sub_right (div_le_div_of_nonneg_left hm (by exact_mod_cast pos i)
          (by linarith)) _
      _ ≤ _ := by
        apply sum_le_univ_sum_of_nonneg
        intro i
        have hp : (0 : ℝ) < d i := by exact_mod_cast pos i
        exact sub_nonneg.mpr ((one_le_div hp).mpr (by exact_mod_cast bound i))
  have hlt := hsum.trans_lt budget
  have hz : k-1 > 0 := by linarith
  field_simp [hz.ne'] at hlt
  nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ (m : ℝ)+1-2*k by linarith)]

/-- Either side can supply the smaller witness to a failure of Hall. -/
theorem matching_of_inverse_degrees {m : ℕ} (t : Fin m → Finset (Fin m))
    (u : Fin m → Finset (Fin m)) (transpose : ∀ x y, y ∈ t x ↔ x ∈ u y)
    (pt : ∀ x, 0 < (t x).card) (pu : ∀ y, 0 < (u y).card)
    (bt : (∑ x, ((m : ℝ)/(t x).card - 1)) < m/2)
    (bu : (∑ y, ((m : ℝ)/(u y).card - 1)) < m/2) :
    ∃ f : Equiv.Perm (Fin m), ∀ x, f x ∈ t x := by
  classical
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra! bad
    let c := (s.biUnion t)ᶜ
    have hc : c.card + (s.biUnion t).card = m := by
      have := card_le_univ (s.biUnion t)
      simp_all [c, card_compl]
    have hst : s.card + c.card > m := by omega
    have bounds (a : Finset (Fin m)) : a.card ≤ m := by simpa using card_le_univ a
    have hn (x) (hx : x ∈ s) : t x ⊆ s.biUnion t := subset_biUnion_of_mem t hx
    have ht (y) (hy : y ∈ c) : u y ⊆ sᶜ := by
      intro x hxy
      simp only [mem_compl]
      intro hx
      exact (mem_compl.mp hy) (hn x hx ((transpose x y).mpr hxy))
    by_cases hs : 2*s.card ≤ m+1
    · obtain ⟨x,hx,hd⟩ := thin_side _ pt (fun i => bounds (t i)) bt s
          (card_pos.mp (by omega)) hs
      exact (not_lt_of_ge (hd.trans (card_le_card (hn x hx)))) bad
    · let k := m+1-s.card
      have hkc : k ≤ c.card := by dsimp [k]; omega
      obtain ⟨a, ha, hk⟩ := exists_subset_card_eq hkc
      have hsm := bounds s
      have hpos : 0 < a.card := by dsimp [k] at hk; omega
      have hsize : 2*a.card ≤ m+1 := by dsimp [k] at hk; omega
      obtain ⟨y, hy, hd⟩ := thin_side _ pu (fun i => bounds (u i)) bu a
          (card_pos.mp hpos) hsize
      have hc' := card_le_card (ht y (ha hy))
      rw [card_compl, Fintype.card_fin] at hc'
      dsimp [k] at hk
      omega
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h⟩

/-- A complete residue class has discrepancy less than one on [0,m). -/
theorem residue_error (m q r : ℕ) (hq : 0 < q) :
    |((m.count (fun x => x ≡ r [MOD q]) : ℕ) : ℝ) - m/(q:ℝ)| ≤ 1 := by
  let z : ℚ := ((m:ℚ) - (r%q:ℕ))/q
  have hz := Nat.count_modEq_card_eq_ceil m hq r
  change _ = ⌈z⌉ at hz
  have lower := Int.le_ceil z
  have upper := Int.ceil_lt_add_one z
  rw [← hz] at lower upper
  push_cast at lower upper
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hr' : ((r%q:ℕ):ℚ) < q := by exact_mod_cast Nat.mod_lt r hq
  have h : |((m.count (fun x => x ≡ r [MOD q])):ℚ) - m/(q:ℚ)| ≤ 1 := by
    rw [abs_le]
    unfold z at lower upper
    constructor
    · have hl := (div_le_iff₀ hq').mp lower
      have ha : (m:ℚ)/q ≤ (m.count (fun x => x ≡ r [MOD q])) + 1 :=
        (div_le_iff₀ hq').mpr (by nlinarith)
      linarith
    · have h := sub_lt_iff_lt_add.mpr upper
      rw [lt_div_iff₀ hq'] at h
      have hb := Nat.cast_nonneg (α := ℚ) (r%q)
      rw [sub_le_iff_le_add]
      have he : ((m.count (fun x => x ≡ r [MOD q])):ℚ) - 1 ≤ m/q :=
        (le_div_iff₀ hq').mpr (by linarith)
      linarith
  have hc : ((|((m.count (fun x => x ≡ r [MOD q])):ℚ) - m/(q:ℚ)| : ℚ) : ℝ) ≤ ((1:ℚ):ℝ) := by exact_mod_cast h
  simpa using hc

/-- Upper and lower errors add over disjoint residue classes. -/
theorem residue_set_error (m q : ℕ) (hq : 0 < q) (rs : Finset ℕ)
    (hred : ∀ r ∈ rs, r < q) :
    |(((range m).filter (fun x => x % q ∈ rs)).card : ℝ) -
      m * (rs.card / (q:ℝ))| ≤ rs.card := by
  classical
  let fiber := fun r => (range m).filter (fun x => x ≡ r [MOD q])
  have hu : (range m).filter (fun x => x % q ∈ rs) = rs.biUnion fiber := by
    ext x
    simp only [mem_filter, mem_biUnion, fiber]
    constructor
    · rintro ⟨hm, hr⟩
      exact ⟨x%q, hr, hm, by simp [Nat.ModEq]⟩
    · rintro ⟨r, hr, hm, he⟩
      have he' : x%q = r := (show x%q = r%q from he).trans (Nat.mod_eq_of_lt (hred _ hr))
      exact ⟨hm, he' ▸ hr⟩
  have disj : (rs : Set ℕ).PairwiseDisjoint fiber := by
    intro a ha b hb hn
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    have hab := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact hn ((Nat.mod_eq_of_lt (hred a ha)).symm.trans
      ((show a%q = b%q from hab).trans (Nat.mod_eq_of_lt (hred b hb))))
  rw [hu, card_biUnion disj, Nat.cast_sum]
  have heq : (m:ℝ) * (rs.card / (q:ℝ)) = ∑ _r ∈ rs, (m:ℝ)/q := by simp; ring
  rw [heq, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ rs, |((fiber r).card : ℝ) - m/(q:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ rs, (1:ℝ) := by
      apply sum_le_sum
      intro r _
      simpa [fiber, ← Nat.count_eq_card_filter_range] using residue_error m q r hq
    _ = _ := by simp

open scoped Classical in
/-- Count an entire family of congruence conditions at once. A tuple of residues
    determines one class modulo the product by the Chinese remainder theorem. -/
theorem crt_residue_error {ι : Type*} [Fintype ι] (m : ℕ) (q : ι → ℕ)
    (pos : ∀ i, 0 < q i) (cop : Pairwise (Function.onFun Nat.Coprime q))
    (allowed : ∀ i, Finset (ZMod (q i))) :
    |(((range m).filter (fun x => ∀ i, (x : ZMod (q i)) ∈ allowed i)).card : ℝ) -
       m * ((∏ i, (allowed i).card : ℕ) / (∏ i, q i : ℕ) : ℝ)| ≤
       (∏ i, (allowed i).card : ℕ) := by
  classical
  let Q := ∏ i, q i
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => pos i)
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let e : ZMod Q ≃+* (∀ i, ZMod (q i)) := ZMod.prodEquivPi q cop
  let code : (∀ i, ZMod (q i)) ↪ ℕ :=
    e.symm.toEquiv.toEmbedding.trans ⟨ZMod.val, ZMod.val_injective Q⟩
  let rs := (Fintype.piFinset allowed).map code
  have cardinal : rs.card = ∏ i, (allowed i).card := by simp [rs]
  have reduced : ∀ r ∈ rs, r < Q := by
    intro r hr
    obtain ⟨v,_,rfl⟩ := mem_map.mp hr
    exact ZMod.val_lt _
  have iff_mem (x : ℕ) : (∀ i, (x : ZMod (q i)) ∈ allowed i) ↔ x%Q ∈ rs := by
    have hx : ∀ i, e (x:ZMod Q) i = (x:ZMod (q i)) := by
      intro i
      change ZMod.prodEquivPi q cop _ i = _
      rw [ZMod.prodEquivPi_apply, map_natCast]
    constructor
    · intro ha
      refine mem_map.mpr ⟨e (x:ZMod Q), Fintype.mem_piFinset.mpr (fun i => (hx i) ▸ ha i), ?_⟩
      change (e.symm (e (x:ZMod Q))).val = x%Q
      simp [ZMod.val_natCast]
    · intro hr
      obtain ⟨v,hv,hval⟩ := mem_map.mp hr
      change (e.symm v).val = x%Q at hval
      rw [← ZMod.val_natCast] at hval
      have he := (ZMod.val_injective Q) hval
      have hv' : v = e (x:ZMod Q) := by simpa using congrArg e he
      subst v
      intro i
      simpa only [hx] using Fintype.mem_piFinset.mp hv i
  have sets : (range m).filter (fun x => ∀ i, (x : ZMod (q i)) ∈ allowed i) =
      (range m).filter (fun x => x%Q ∈ rs) := by
    ext x; simp [iff_mem x]
  rw [sets, ← cardinal]
  exact residue_set_error m Q hQ rs reduced

/-- Inclusion-exclusion with an explicit error for each intersection.
    The input e p bounds the error per prime multiplicatively. -/
theorem sieve_error {α : Type*} [Fintype α] [DecidableEq α] (s : Finset ℕ)
    (bad : ℕ → Finset α) (density errors : ℕ → ℝ)
    (h : ∀ t ∈ s.powerset,
      |((t.inf bad).card : ℝ) - Fintype.card α * ∏ p ∈ t, density p| ≤ ∏ p ∈ t, errors p) :
    |((s.inf fun p => (bad p)ᶜ).card : ℝ) -
      Fintype.card α * ∏ p ∈ s, (1 - density p)| ≤ ∏ p ∈ s, (1 + errors p) := by
  have inc := inclusion_exclusion_card_inf_compl s bad
  have inc' : ((s.inf fun p => (bad p)ᶜ).card : ℝ) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * (t.inf bad).card := by exact_mod_cast inc
  rw [inc', Finset.prod_sub (fun _ => (1:ℝ)) density, Finset.prod_one_add]
  simp only [prod_const_one, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  rw [show (-1:ℝ)^t.card * (t.inf bad).card - Fintype.card α *
        ((-1:ℝ)^t.card * ∏ p ∈ t, density p) =
      (-1:ℝ)^t.card * ((t.inf bad).card - Fintype.card α * ∏ p ∈ t, density p) by ring]
  simpa [abs_mul] using h t ht

open scoped Classical in
private def hit {m : ℕ} (p : ℕ) (s : Finset (ZMod p)) : Finset (Fin m) :=
  univ.filter (fun i => ((i.val : ℕ) : ZMod p) ∈ s)

private theorem joint_error {m : ℕ} (t : Finset ℕ) (prime : ∀ p ∈ t, Nat.Prime p)
    (a : ∀ p, Finset (ZMod p)) :
    |((t.inf fun p => hit (m := m) p (a p)).card : ℝ) -
       m * ∏ p ∈ t, ((a p).card / (p:ℝ))| ≤ ∏ p ∈ t, ((a p).card : ℝ) := by
  classical
  let q : t → ℕ := (↑)
  have hp (i : t) : Nat.Prime (q i) := prime _ i.property
  have cop : Pairwise (Function.onFun Nat.Coprime q) := by
    intro i j hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hij (Subtype.ext he))
  let ok := fun x : ℕ => ∀ i : t, (x : ZMod (q i)) ∈ a (q i)
  have eqc : (t.inf fun p => hit (m := m) p (a p)).card = ((range m).filter ok).card := by
    apply card_bij (fun (i : Fin m) _ => i.val)
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩
      intro p
      have hi' := (Finset.mem_inf.mp hi) p.val p.property
      exact (mem_filter.mp hi').2
    · intro i _ j _ h; exact Fin.ext h
    · intro x hx
      obtain ⟨hm,ha⟩ := mem_filter.mp hx
      refine ⟨⟨x,mem_range.mp hm⟩, ?_, rfl⟩
      apply Finset.mem_inf.mpr
      intro p hpt
      exact mem_filter.mpr ⟨mem_univ _, ha ⟨p,hpt⟩⟩
  rw [eqc]
  have h := crt_residue_error m q (fun i => (hp i).pos) cop (fun i => a (q i))
  have cnt : (∏ i : t, (a i.val).card) = ∏ p ∈ t, (a p).card :=
    Finset.prod_coe_sort t (fun p => (a p).card)
  have moduli : (∏ i : t, q i) = ∏ p ∈ t, p := Finset.prod_coe_sort t id
  change |(((range m).filter ok).card : ℝ) - m * ((∏ i : t, (a i.val).card : ℕ) /
    (∏ i : t, q i : ℕ) : ℝ)| ≤ (∏ i : t, (a i.val).card : ℕ) at h
  simpa only [cnt, moduli, Nat.cast_prod, Finset.prod_div_distrib] using h

/-- Uniform sieve estimate for any finite set of distinct prime moduli and
    any specified forbidden residues at each prime. -/
theorem prime_sieve {m : ℕ} (s : Finset ℕ) (prime : ∀ p ∈ s, Nat.Prime p)
    (a : ∀ p, Finset (ZMod p)) :
    |((s.inf fun p => (hit (m := m) p (a p))ᶜ).card : ℝ) -
       m * ∏ p ∈ s, (1-(a p).card/(p:ℝ))| ≤ ∏ p ∈ s, (1+(a p).card : ℝ) := by
  classical
  have general := sieve_error (α := Fin m) s (fun p => hit p (a p))
    (fun p => (a p).card/(p:ℝ)) (fun p => ((a p).card : ℝ))
  rw [Fintype.card_fin] at general
  apply general
  intro t ht
  exact joint_error t (fun p hp => prime p (mem_powerset.mp ht hp)) a

theorem lower_count_of_sieve {m w : ℕ} (s : Finset ℕ)
    (primes : ∀ p ∈ s, Nat.Prime p) (size : ∀ p ∈ s, w ≤ p)
    (roots : ∀ p, Finset (ZMod p)) (few : ∀ p ∈ s, (roots p).card ≤ w)
    (good : Finset (Fin m))
    (sufficient : ∀ x : Fin m, (∀ p ∈ s, (x.val : ZMod p) ∉ roots p) → x ∈ good) :
    (m:ℝ) * (∏ p ∈ s, (1-w/(p:ℝ))) - (1+w : ℝ)^s.card ≤ good.card := by
  classical
  let ok := s.inf (fun p => (hit (m := m) p (roots p))ᶜ)
  have hs : ok ⊆ good := by
    intro x hx
    apply sufficient x
    intro p hp
    have hn := Finset.mem_compl.mp ((Finset.mem_inf.mp hx) p hp)
    simpa [hit] using hn
  have base := prime_sieve (m := m) s primes roots
  have mainTerm : (∏ p ∈ s, (1-w/(p:ℝ))) ≤ ∏ p ∈ s, (1-(roots p).card/(p:ℝ)) := by
    apply prod_le_prod
    · intro p hp
      exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (primes p hp).pos)).mpr
        (by exact_mod_cast size p hp))
    · intro p hp
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_right (by exact_mod_cast few p hp) (Nat.cast_nonneg _)
  have error : (∏ p ∈ s, (1+(roots p).card : ℝ)) ≤ (1+w : ℝ)^s.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    exact add_le_add_right (by exact_mod_cast few p hp) _
  have lower := (abs_le.mp base).1
  change -_ ≤ (ok.card:ℝ)-_ at lower
  have mono := mul_le_mul_of_nonneg_left mainTerm (Nat.cast_nonneg m (α := ℝ))
  have card : (ok.card:ℝ) ≤ good.card := by exact_mod_cast card_le_card hs
  linarith

/-- Average an inverse local-density product by summing over intersections
    of the bad residue sets. Empty intersections automatically have weight zero. -/
theorem weighted_count {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ℕ) (bad : ℕ → Finset α) (w : ℕ → ℝ) :
    (∑ x : α, ∏ p ∈ s, (1 + if x ∈ bad p then w p else 0)) =
      ∑ t ∈ s.powerset, (∏ p ∈ t, w p) * (t.inf bad).card := by
  classical
  simp only [prod_one_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp only [prod_ite_zero, ← Finset.mem_inf, ← sum_filter]
  simp [mul_comm]

/-- Separate the main Euler product from only those rounding errors whose
    intersection is inhabited. Keeping this restriction permits the harmonic
    cutoff at the size of the input integer in the argument on paper. -/
theorem weighted_upper {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ℕ) (bad : ℕ → Finset α) (w v e : ℕ → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hv : ∀ p ∈ s, 0 ≤ v p)
    (hcount : ∀ t ∈ s.powerset, ((t.inf bad).card : ℝ) ≤
      Fintype.card α * (∏ p ∈ t, v p) + ∏ p ∈ t, e p) :
    (∑ x : α, ∏ p ∈ s, (1 + if x ∈ bad p then w p else 0)) ≤
      Fintype.card α * (∏ p ∈ s, (1 + w p * v p)) +
      ∑ t ∈ s.powerset.filter (fun t => (t.inf bad).Nonempty), ∏ p ∈ t, (w p * e p) := by
  classical
  rw [weighted_count, prod_one_add, mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have ht' := mem_powerset.mp ht
  have hwp := prod_nonneg (fun p hp => hw p (ht' hp))
  simp only [prod_mul_distrib]
  split_ifs with hn
  · have hh := mul_le_mul_of_nonneg_left (hcount t ht) hwp
    linarith only [hh]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hwp (prod_nonneg (fun p hp => hv p (ht' hp))))

/-- If a reciprocal Euler product has sum of positive local increments below c,
    its product is bounded by 1/(1-c). -/
theorem product_bound_of_sum {s : Finset ℕ} (t : ℕ → ℝ)
    (ht : ∀ p ∈ s, 0 ≤ t p) (small : ∑ p ∈ s, t p < 1) :
    (∏ p ∈ s, (1+t p)) ≤ 1/(1-∑ p ∈ s, t p) := by
  have aux : ∀ u ⊆ s, (∏ p ∈ u, (1+t p)) * (1-∑ p ∈ u, t p) ≤ 1 := by
    intro u hu
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      have hus : u ⊆ s := (subset_insert a u).trans hu
      have ih' := ih hus
      have hta := ht a (hu (mem_insert_self a u))
      have hsum := sum_nonneg (fun i hi => ht i (hus hi))
      have hprod := prod_nonneg (fun i hi => show 0 ≤ 1+t i by linarith [ht i (hus hi)])
      rw [prod_insert ha, sum_insert ha]
      calc
        _ = (∏ p ∈ u, (1+t p)) * ((1+t a) * (1-(t a + ∑ p ∈ u, t p))) := by ring
        _ ≤ (∏ p ∈ u, (1+t p)) * (1-∑ p ∈ u, t p) := by
          apply mul_le_mul_of_nonneg_left _ hprod
          nlinarith [mul_nonneg hta hsum, sq_nonneg (t a)]
        _ ≤ _ := ih'
  exact (le_div_iff₀ (by linarith)).mpr (aux s Subset.rfl)

/-- Pass from relative individual degree bounds and an inverse-density mean
    bound to the strict sum used in Hall's criterion. -/
theorem inverse_degree_budget {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ)
    (a : Fin m → ℝ) {c b : ℝ} (hc : 0 < c) (apos : ∀ i, 0 < a i)
    (degrees : ∀ i, c * m * a i ≤ d i)
    (mean : ∑ i, (a i)⁻¹ ≤ m*b) (margin : b/c < 3/2) :
    (∀ i, 0 < d i) ∧ (∑ i, ((m:ℝ)/d i-1)) < m/2 := by
  have hmr : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have pd (i : Fin m) : (0:ℝ) < d i := (mul_pos (mul_pos hc hmr) (apos i)).trans_le (degrees i)
  refine ⟨fun i => Nat.cast_pos.mp (pd i), ?_⟩
  have each (i : Fin m) : (m:ℝ)/d i ≤ (a i)⁻¹ / c := by
    rw [div_le_div_iff₀ (pd i) hc]
    have h := mul_le_mul_of_nonneg_left (degrees i) (inv_nonneg.mpr (apos i).le)
    have eq : (a i)⁻¹ * (c * m * a i) = m * c := by field_simp [(apos i).ne']
    rwa [eq] at h
  have le := sum_le_sum (fun (i : Fin m) (_ : i ∈ univ) => each i)
  rw [← sum_div] at le
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have le' := le.trans (div_le_div_of_nonneg_right mean hc.le)
  have h' := mul_lt_mul_of_pos_left margin hmr
  rw [← mul_div_assoc] at h'
  linarith

/-- Exact rational checks of the finite products and prime sums in the sieve. -/
private def primesBelow (N : ℕ) := (Ico 7 N).filter Nat.Prime

theorem index_product_constant :
    (∏ p ∈ primesBelow 23, ((4*(p : ℚ))^2 / (p*(p-3)^2))) < 9^2 := by decide +kernel

theorem column_product_constant :
    (∏ p ∈ primesBelow 71, ((2*(p : ℚ))^6 / (p*(p-1)^6))) < 17^6 := by decide +kernel

theorem index_sum_constant :
    (∑ p ∈ primesBelow 101, (3 : ℚ)/(p*(p-3))) + 1/98 + 1/99 + 1/100 < 1/4 := by decide +kernel

theorem column_sum_constant :
    (∑ p ∈ primesBelow 101, (3 : ℚ)/(p*(p-1))) + 3/100 < 1/5 := by decide +kernel

private theorem restrict_product (s t : Finset ℕ) (f : ℕ → ℚ)
    (pos : ∀ p ∈ s, 0 ≤ f p) (large : ∀ p ∈ s, p ∉ t → f p ≤ 1)
    (small : ∀ p ∈ t, 1 ≤ f p) : ∏ p ∈ s, f p ≤ ∏ p ∈ t, f p := by
  calc
    _ ≤ ∏ p ∈ s ∩ t, f p := prod_le_prod_of_subset_of_le_one inter_subset_left pos
      (fun i hi hn => large i hi (fun ht => hn (mem_inter.mpr ⟨hi,ht⟩)))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right
      (fun _ hi => pos _ (mem_inter.mp hi).1) (fun i hi _ => small i hi)

private theorem ratio_bound {s : Finset ℕ} (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p)
    {w e C N : ℕ} (hw : w < 7) (hN : 7 ≤ N)
    (endpt : (((w+1:ℕ):ℚ) * N / (N-w))^e ≤ N)
    (small : ∀ p : Fin N, 7 ≤ p.val → Nat.Prime p.val →
      1 ≤ (((w+1:ℕ):ℚ)*p.val)^e / (p.val*((p.val:ℚ)-w)^e))
    (constant : (∏ p ∈ primesBelow N, (((w+1:ℕ):ℚ)*p)^e / (p*((p:ℚ)-w)^e)) < C^e) :
    (∏ p ∈ s, (((w+1:ℕ):ℚ)*p/((p:ℚ)-w)))^e ≤ (C:ℚ)^e * ∏ p ∈ s, (p:ℚ) := by
  let r := fun p : ℕ => (((w+1:ℕ):ℚ)*p)^e / (p*((p:ℚ)-w)^e)
  have localRatio (p : ℕ) (hp : 7 ≤ p) :
      r p = ((((w+1:ℕ):ℚ)*p/((p:ℚ)-w))^e) / p := by dsimp [r]; rw [div_pow]; ring
  have rpos (p : ℕ) (hp : 7 ≤ p) : 0 ≤ r p := by
    have hd : (0:ℚ) < p-w := by apply sub_pos.mpr; exact_mod_cast (show w < p by omega)
    dsimp [r]; positivity
  have hNp : (w:ℚ) < N := by exact_mod_cast (show w < N by omega)
  have large (p : ℕ) (hp : p ∈ s) (hn : p ∉ primesBelow N) : r p ≤ 1 := by
    obtain ⟨h7,prime⟩ := h p hp
    have hle : N ≤ p := by
      by_contra! hf
      exact hn (mem_filter.mpr ⟨mem_Ico.mpr ⟨h7,hf⟩,prime⟩)
    have hnq : (N:ℚ) ≤ p := by exact_mod_cast hle
    have ph : (0:ℚ) < p := by positivity
    have hfrac : (((w+1:ℕ):ℚ)*p/(p-w)) ≤ ((w+1:ℕ):ℚ)*N/(N-w) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hdiff : 0 ≤ (p-N : ℚ) * w * (w+1) := by
        apply mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
      push_cast
      nlinarith
    rw [localRatio _ h7, div_le_one ph]
    exact (pow_le_pow_left₀ (by apply div_nonneg (by positivity); linarith) hfrac e).trans
      (endpt.trans hnq)
  have cr := restrict_product s (primesBelow N) r (fun p hp => rpos p (h p hp).1) large
    (fun p hp => small ⟨p,(mem_Ico.mp (mem_filter.mp hp).1).2⟩
      (mem_Ico.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2)
  have prodpos : (0:ℚ) < ∏ p ∈ s, (p:ℚ) := by
    apply prod_pos; intro p hp; exact_mod_cast (show 0 < p by have := (h p hp).1; omega)
  apply (div_le_iff₀ prodpos).mp
  rw [← prod_pow, ← prod_div_distrib]
  have rewriteProd : (∏ p ∈ s, ((((w+1:ℕ):ℚ)*p/(p-w))^e)/p) = ∏ p ∈ s, r p :=
    prod_congr rfl (fun p hp => (localRatio p (h p hp).1).symm)
  rw [rewriteProd]
  exact cr.trans constant.le

theorem index_error_squared (s : Finset ℕ) (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p) :
    (∏ p ∈ s, (4*(p:ℚ)/(p-3)))^2 ≤ 9^2 * ∏ p ∈ s, (p:ℚ) := by
  apply ratio_bound h (w := 3) (N := 23) (by decide) (by decide) (by norm_num)
    (by decide +kernel) index_product_constant

theorem column_error_sixth (s : Finset ℕ) (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p) :
    (∏ p ∈ s, (2*(p:ℚ)/(p-1)))^6 ≤ 17^6 * ∏ p ∈ s, (p:ℚ) := by
  apply ratio_bound h (w := 1) (N := 71) (by decide) (by decide) (by norm_num)
    (by decide +kernel) column_product_constant

private def delta₃ (p : ℕ) : ℚ := 3 / (p*((p:ℚ)-3))
private def delta₁ (p : ℕ) : ℚ := 3 / (p*((p:ℚ)-1))
private def tail₃ (p : ℕ) : ℚ := 1/((p:ℚ)-3)+1/((p:ℚ)-2)+1/((p:ℚ)-1)
private def tail₁ (p : ℕ) : ℚ := 3/((p:ℚ)-1)

private theorem small_prime_sum {s : Finset ℕ} (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p)
    (delta tail : ℕ → ℚ) (delta_pos : ∀ p, 7 ≤ p → 0 ≤ delta p)
    (tail_pos : ∀ p, 101 ≤ p → 0 ≤ tail p)
    (step : ∀ p, 101 ≤ p → delta p = tail p - tail (p+1)) :
    ∑ p ∈ s, delta p ≤ (∑ p ∈ primesBelow 101, delta p) + tail 101 := by
  let N := 101 + s.sup id
  have hN : 101 ≤ N := by dsimp [N]; omega
  have tel : ∀ n ≥ 101, (∑ p ∈ Ico 101 n, delta p) = tail 101 - tail n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [sum_Ico_succ_top hn, ih, step n hn]; ring
  let small := s.filter (· < 101)
  let big := s.filter (fun p => ¬p < 101)
  have hs : small ⊆ primesBelow 101 := by
    intro i hi
    obtain ⟨his,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(h i his).1,hi'⟩,(h i his).2⟩
  have hb : big ⊆ Ico 101 N := by
    intro i hi
    obtain ⟨his,hi'⟩ := mem_filter.mp hi
    have hl : i ≤ s.sup id := le_sup (f := id) his
    exact mem_Ico.mpr ⟨by omega,by dsimp [N]; omega⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f := delta) hs
    (fun _ hi _ => delta_pos _ (mem_Ico.mp (mem_filter.mp hi).1).1)
  have hr := sum_le_sum_of_subset_of_nonneg (f := delta) hb
    (fun _ hi _ => delta_pos _ (by have := (mem_Ico.mp hi).1; omega))
  have add : ∑ p ∈ small, delta p + ∑ p ∈ big, delta p = ∑ p ∈ s, delta p :=
    sum_filter_add_sum_filter_not s _ _
  rw [tel N hN] at hr
  linarith [tail_pos N hN]

theorem index_euler_sum (s : Finset ℕ) (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p) :
    ∑ p ∈ s, (3:ℚ)/(p*(p-3)) < 1/4 := by
  have hs := small_prime_sum h delta₃ tail₃
    (by
      intro p hp
      have hq : (7:ℚ) ≤ p := by exact_mod_cast hp
      unfold delta₃
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith)))
    (by
      intro p hp
      have hq : (101:ℚ) ≤ p := by exact_mod_cast hp
      unfold tail₃
      repeat' apply add_nonneg
      all_goals apply div_nonneg (by norm_num) (by linarith))
    (by intro p hp; unfold delta₃ tail₃; push_cast
        have h : (3:ℚ) < p := by exact_mod_cast (show 3 < p by omega)
        have h0 : (p:ℚ) ≠ 0 := by linarith
        have h1 : (p:ℚ)-1 ≠ 0 := by linarith
        have h101 : (101:ℚ) ≤ p := by exact_mod_cast hp
        have h2 : (p:ℚ)-2 ≠ 0 := by linarith
        have h3 : (p:ℚ)-3 ≠ 0 := by linarith
        ring_nf
        field_simp [show -3+(p:ℚ) ≠ 0 by linarith, show -2+(p:ℚ) ≠ 0 by linarith, show -1+(p:ℚ) ≠ 0 by linarith, h0]; ring)
  unfold delta₃ tail₃ at hs
  push_cast at hs
  linarith [index_sum_constant]

theorem column_euler_sum (s : Finset ℕ) (h : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p) :
    ∑ p ∈ s, (3:ℚ)/(p*(p-1)) < 1/5 := by
  have hs := small_prime_sum h delta₁ tail₁
    (by
      intro p hp
      have hq : (7:ℚ) ≤ p := by exact_mod_cast hp
      unfold delta₁
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith)))
    (by
      intro p hp
      have hq : (101:ℚ) ≤ p := by exact_mod_cast hp
      unfold tail₁
      exact div_nonneg (by norm_num) (by linarith))
    (by intro p hp; unfold delta₁ tail₁; push_cast
        have h : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
        have h0 : (p:ℚ) ≠ 0 := by linarith
        have h1 : (p:ℚ)-1 ≠ 0 := by linarith
        have h101 : (101:ℚ) ≤ p := by exact_mod_cast hp
        have h2 : (p:ℚ)-2 ≠ 0 := by linarith
        have h3 : (p:ℚ)-3 ≠ 0 := by linarith
        ring_nf
        field_simp [show -3+(p:ℚ) ≠ 0 by linarith, show -2+(p:ℚ) ≠ 0 by linarith, show -1+(p:ℚ) ≠ 0 by linarith, h0]; ring)
  unfold delta₁ tail₁ at hs
  push_cast at hs
  linarith [column_sum_constant]

private theorem sum_le_sum_of_injOn {ι α : Type*} [DecidableEq α]
    {f : ι → ℝ} {g : α → ℝ} {s : Finset ι} {t : Finset α}
    (e : ι → α) (he : Set.InjOn e s) (ht : s.image e ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ a ∈ t, a ∉ s.image e → 0 ≤ g a) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht hg)
  rw [sum_image he]
  exact sum_le_sum h

/-- A weighted subset count grows at most like the corresponding power of
    its uncolored sum. Color the primes in the subset; separating one color
    injects the sum into the product of two sums over smaller subsets. -/
theorem colored_subsets (D : Finset (Finset ℕ)) (down : ∀ t ∈ D, ∀ u ⊆ t, u ∈ D)
    (w : ℕ → ℝ) (pos : ∀ p, 0 ≤ w p) (k : ℕ) :
    (∑ t ∈ D, (k:ℝ)^t.card * ∏ p ∈ t, w p) ≤
      (∑ t ∈ D, ∏ p ∈ t, w p)^k := by
  classical
  let W := fun t : Finset ℕ => ∏ p ∈ t, w p
  have wp (t : Finset ℕ) : 0 ≤ W t := prod_nonneg (fun i _ => pos i)
  change (∑ t ∈ D, (k:ℝ)^t.card * W t) ≤ (∑ t ∈ D, W t)^k
  induction k with
  | zero =>
    by_cases he : ∅ ∈ D
    · simp [zero_pow_eq, W, he]
    · simp [zero_pow_eq, W, he]
  | succ k ih =>
    let src := D.sigma (fun t => t.powerset)
    let split := fun z : (Σ _ : Finset ℕ, Finset ℕ) => (z.2, z.1 \ z.2)
    have restore (z : (Σ _ : Finset ℕ, Finset ℕ)) (hz : z ∈ src) :
        (split z).1 ∪ (split z).2 = z.1 :=
      union_sdiff_of_subset (mem_powerset.mp (mem_sigma.mp hz).2)
    have inj : Set.InjOn split src := by
      intro u hu v hv he
      have h1 : u.1 = v.1 := by rw [← restore u hu, ← restore v hv, he]
      have h2 : u.2 = v.2 := congrArg Prod.fst he
      cases u; cases v; simp_all
    have land : src.image split ⊆ D ×ˢ D := by
      rintro _ hz
      obtain ⟨z, hzsrc, rfl⟩ := mem_image.mp hz
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hzsrc
      exact mem_product.mpr ⟨down _ h₁ _ (mem_powerset.mp h₂), down _ h₁ _ sdiff_subset⟩
    have aux := sum_le_sum_of_injOn
      (f := fun z => (k:ℝ)^z.2.card * W z.1)
      (g := fun (ab : Finset ℕ × Finset ℕ) => ((k:ℝ)^ab.1.card * W ab.1)*W ab.2) split inj land
      (fun z hz => by
        have hu := mem_powerset.mp (mem_sigma.mp hz).2
        have hW : W (z.1 \ z.2) * W z.2 = W z.1 := prod_sdiff hu
        change _ ≤ _ * W (z.1 \ z.2)
        rw [← hW]; dsimp [split]; ring_nf; rfl)
      (fun ab _ _ => mul_nonneg (mul_nonneg (by positivity) (wp _)) (wp _))
    have lhs : (∑ z ∈ src, (k:ℝ)^z.2.card * W z.1) = ∑ t ∈ D, ((k+1:ℕ):ℝ)^t.card * W t := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro t _
      change (∑ u ∈ t.powerset, (k:ℝ)^u.card * W t) = _
      rw [← sum_mul]
      congr 1
      simpa only [prod_const, Nat.cast_add, Nat.cast_one, add_comm (k:ℝ) 1] using
        (prod_one_add (f := fun _ : ℕ => (k:ℝ)) t).symm
    rw [lhs, sum_product] at aux
    simp only [← mul_sum, ← sum_mul] at aux
    rw [pow_succ]
    exact aux.trans (mul_le_mul_of_nonneg_right ih (sum_nonneg (fun i _ => wp i)))

/-- The finite harmonic sum omitting multiples of 2, 3 or 5. -/
noncomputable def restrictedHarmonic (X : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 X).filter (Nat.Coprime 30), (a:ℝ)⁻¹

theorem divisor_weights (s : Finset ℕ) (hp : ∀ p ∈ s, 7 ≤ p ∧ p.Prime)
    (X k : ℕ) :
    (∑ t ∈ s.powerset.filter (fun t => (∏ p ∈ t, p) ≤ X),
        (k:ℝ)^t.card * ∏ p ∈ t, (p:ℝ)⁻¹) ≤ (restrictedHarmonic X)^k := by
  classical
  let D := s.powerset.filter (fun t => (∏ p ∈ t, p) ≤ X)
  have good (t : Finset ℕ) (ht : t ∈ D) : ∀ p ∈ t, 7 ≤ p ∧ Nat.Prime p :=
    fun p h => hp p (mem_powerset.mp (mem_filter.mp ht).1 h)
  have prodpos (t : Finset ℕ) (ht : t ∈ D) : 0 < ∏ p ∈ t, p :=
    prod_pos (fun p h => (good t ht p h).2.pos)
  have down : ∀ t ∈ D, ∀ u ⊆ t, u ∈ D := by
    intro t ht u hu
    exact mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (mem_powerset.mp (mem_filter.mp ht).1)),
      (Nat.le_of_dvd (prodpos t ht) (prod_dvd_prod_of_subset u t id hu)).trans (mem_filter.mp ht).2⟩
  apply (colored_subsets D down (fun p => (p:ℝ)⁻¹) (by intros; positivity) k).trans
  apply pow_le_pow_left₀ (sum_nonneg (fun t _ => prod_nonneg (fun p _ => by positivity)))
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have recov (t : Finset ℕ) (ht : t ∈ D) : (f t).primeFactors = t :=
    Nat.primeFactors_prod (fun p h => (good t ht p h).2)
  apply sum_le_sum_of_injOn f (fun t ht u hu h => by rw [← recov t ht, ← recov u hu, h])
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨prodpos t ht,(mem_filter.mp ht).2⟩, ?_⟩
    by_contra hn
    obtain ⟨p,hp,h30,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hin := hp.mem_primeFactors hd (prodpos t ht).ne'
    change p ∈ (f t).primeFactors at hin
    rw [recov t ht] at hin
    have h7 := (good t ht p hin).1
    have h' : p ∣ (2*3)*5 := h30
    rcases hp.dvd_mul.mp h' with h|h
    · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have := Nat.le_of_dvd (by decide) h; omega
  · intro t ht; simp [f]
  · intros; positivity


theorem restrictedHarmonic_le (X : ℕ) :
    restrictedHarmonic X ≤ 2+(4/15:ℝ)*Real.log X := by
  let D := (Icc 1 X).filter (Nat.Coprime 30)
  let R := (range 30).filter (Nat.Coprime 30)
  let small := D.filter (· < 30)
  let large := D.filter (fun a => ¬a < 30)
  have rcard : R.card = 8 := by decide +kernel
  have base : (∑ i ∈ R, (i:ℝ)⁻¹) ≤ 151/100 := by
    have exactRat : (∑ i ∈ R, (i:ℚ)⁻¹) ≤ 151/100 := by decide +kernel
    have := (Rat.cast_le (K:=ℝ)).mpr exactRat
    simpa using this
  have sub : small ⊆ R := by
    intro a ha
    obtain ⟨haD,hlt⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr hlt,(mem_filter.mp haD).2⟩
  have hsmall := (sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)⁻¹) sub
    (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))).trans base
  let f := fun a : ℕ => (a%30,a/30)
  have inj : Set.InjOn f large := by
    intro a _ b _ h
    have h₁ : a%30 = b%30 := congrArg Prod.fst h
    have h₂ : a/30 = b/30 := congrArg Prod.snd h
    omega
  have lands : large.image f ⊆ R ×ˢ Icc 1 X := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨haD, hlt⟩ := mem_filter.mp ha
    obtain ⟨hI,hc⟩ := mem_filter.mp haD
    have hm : Nat.Coprime 30 (a%30) := by
      change Nat.gcd 30 (a%30) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hc
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),hm⟩,
      mem_Icc.mpr ⟨by change 1 ≤ a/30; omega, (Nat.div_le_self _ _).trans (mem_Icc.mp hI).2⟩⟩
  have hlarge := sum_le_sum_of_injOn (f:=fun a : ℕ => (a:ℝ)⁻¹)
    (g:=fun (y:ℕ × ℕ) => (1/30:ℝ)*(y.2:ℝ)⁻¹) f inj lands
    (fun a ha => by
      have h := (mem_filter.mp ha).2
      have hp : (0:ℝ) < (a/30:ℕ) := by exact_mod_cast (show 0 < a/30 by omega)
      have he : (30:ℝ)*(a/30:ℕ) ≤ a := by exact_mod_cast (show 30*(a/30) ≤ a by omega)
      change _ ≤ (1/30:ℝ)*((a/30:ℕ):ℝ)⁻¹
      rw [show (1/30:ℝ)*((a/30:ℕ):ℝ)⁻¹ = (30*(a/30:ℕ):ℝ)⁻¹ by simp; ring]
      exact inv_anti₀ (by positivity) he)
    (by intros; positivity)
  rw [sum_product] at hlarge
  simp only [← mul_sum, sum_const, nsmul_eq_mul, rcard, Nat.cast_ofNat] at hlarge
  have harmonic_bound := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at harmonic_bound
  push_cast at harmonic_bound
  have both : (∑ i ∈ small, (i:ℝ)⁻¹) + (∑ i ∈ large, (i:ℝ)⁻¹) = restrictedHarmonic X :=
    sum_filter_add_sum_filter_not D _ _
  linarith


/-- Weighted sieve on a progression. Contributions from divisors above X
    vanish because every simultaneously hit prime divides the same positive K. -/
theorem arithmetic_mean {m X q : ℕ} (K : Fin m → ℕ)
    (pos : ∀ x, 0 < K x) (cap : ∀ x, K x ≤ X)
    (s : Finset ℕ) (hp : ∀ p ∈ s, 7 ≤ p ∧ Nat.Prime p)
    (roots : ∀ p, Finset (ZMod p)) (few : ∀ p ∈ s, (roots p).card ≤ q)
    (hits : ∀ p ∈ s, ∀ x : Fin m, p ∣ K x → (x.val : ZMod p) ∈ roots p)
    (w : ℕ → ℝ) (wp : ∀ p ∈ s, 0 ≤ w p) {C : ℝ} (hC : 0 ≤ C)
    (weight : ∀ t ⊆ s, (∏ p ∈ t, w p * q) ≤ C * ∏ p ∈ t, (4*(p:ℝ)⁻¹)) :
    (∑ x : Fin m, ∏ p ∈ s, (1 + if p ∣ K x then w p else 0)) ≤
      m * (∏ p ∈ s, (1+w p*(q/(p:ℝ)))) + C * restrictedHarmonic X ^4 := by
  classical
  let bad := fun p : ℕ => univ.filter (fun x : Fin m => p ∣ K x)
  have hc (t : Finset ℕ) (ht : t ∈ s.powerset) :
      ((t.inf bad).card : ℝ) ≤ m * (∏ p ∈ t, (q/(p:ℝ))) + ∏ _p ∈ t, (q:ℝ) := by
    have sub := mem_powerset.mp ht
    have incl : t.inf bad ⊆ t.inf (fun p => hit p (roots p)) := by
      intro x hx
      apply mem_inf.mpr
      intro p hpt
      have hx' := mem_inf.mp hx p hpt
      exact mem_filter.mpr ⟨mem_univ _,hits p (sub hpt) x (mem_filter.mp hx').2⟩
    have h := (abs_le.mp (joint_error (m := m) t (fun p h => (hp _ (sub h)).2) roots)).2
    have h₁ : (∏ p ∈ t, (roots p).card/(p:ℝ)) ≤ ∏ p ∈ t, (q/(p:ℝ)) := by
      apply prod_le_prod (fun p _ => by positivity)
      intro p h
      exact div_le_div_of_nonneg_right (by exact_mod_cast few p (sub h)) (Nat.cast_nonneg _)
    have h₂ : (∏ p ∈ t, ((roots p).card:ℝ)) ≤ ∏ _p ∈ t, (q:ℝ) :=
      prod_le_prod (fun p _ => Nat.cast_nonneg _) (fun p h => by exact_mod_cast few p (sub h))
    have h₃ : ((t.inf bad).card:ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card incl)
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m (α:=ℝ))]
  have bound := weighted_upper s bad w (fun p => q/(p:ℝ)) (fun _ => (q:ℝ)) wp
    (fun p _ => by positivity) (by simpa only [Fintype.card_fin] using hc)
  simp only [bad,mem_filter,mem_univ,true_and,Fintype.card_fin] at bound
  apply bound.trans
  apply add_le_add_right
  let D := s.powerset.filter (fun t => (∏ p ∈ t, p) ≤ X)
  let inhabited := s.powerset.filter (fun t => (t.inf bad).Nonempty)
  have incl : inhabited ⊆ D := by
    intro t ht
    obtain ⟨hts,x,hx⟩ := mem_filter.mp ht
    have fac : t ⊆ (K x).primeFactors := by
      intro p h
      exact (hp _ (mem_powerset.mp hts h)).2.mem_primeFactors
        (mem_filter.mp (mem_inf.mp hx p h)).2 (pos x).ne'
    exact mem_filter.mpr ⟨hts,(Nat.le_of_dvd (pos x) ((prod_dvd_prod_of_subset _ _ id fac).trans
      (Nat.prod_primeFactors_dvd _))).trans (cap _)⟩
  calc
    _ ≤ ∑ t ∈ inhabited, C * ∏ p ∈ t, (4*(p:ℝ)⁻¹) := by
      apply sum_le_sum
      intro t ht
      exact weight t (mem_powerset.mp (mem_filter.mp ht).1)
    _ ≤ ∑ t ∈ D, C * ∏ p ∈ t, (4*(p:ℝ)⁻¹) := sum_le_sum_of_subset_of_nonneg incl
      (fun t _ _ => mul_nonneg hC (prod_nonneg (fun p _ => by positivity)))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [prod_mul_distrib,prod_const,Nat.cast_ofNat] using divisor_weights s hp X 4


end GridDensity

namespace GridLarge

open Finset GridMatching

/-- The absolute product of the three potential neighbors, in zero-based column j.
    At the left boundary the extra factor 2 imposes a sufficient condition. -/
def neighborProduct (j : ℕ) :=
  (3*j+2) * (3*j+4) * (if j = 0 then 2 else 3*j-2)

noncomputable def density (w x : ℕ) : ℝ :=
  ∏ p ∈ x.primeFactors.filter (7 ≤ ·), (1 - w/(p:ℝ))

private theorem density_pos {w x : ℕ} (hw : w < 7) : 0 < density w x := by
  apply prod_pos
  intro p hp
  have h7 := (mem_filter.mp hp).2
  have hwp : (w:ℝ) < p := by exact_mod_cast (lt_of_lt_of_le hw h7)
  have hpos : (0:ℝ) < p := by positivity
  exact sub_pos.mpr ((div_lt_one hpos).mpr hwp)

/-- A pair of one-based progressions with initial terms a+1 and b+1. -/
def Paired (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 3 ∧ b = 9) ∨ (a = 9 ∧ b = 3)

/-- Every common prime factor on one of the four progressions is at least seven. -/
theorem large_common_primes {a b : ℕ} (pair : Paired a b) {x i p : ℕ} (hp : p.Prime)
    (hi : p ∣ 10*i+b+1) (hk : p ∣ neighborProduct (10*x+a)) : 7 ≤ p := by
  by_contra! small
  simp only [neighborProduct, hp.dvd_mul] at hk
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    interval_cases p <;> norm_num [Nat.prime_def_lt] at hp <;> split_ifs at hk <;> omega

/-- The factor 2 used in the first column is an extra restriction. For all
    columns the single product coprimality test implies every actual slot test. -/
theorem good_of_coprime_product {j i : ℕ} (h : Nat.Coprime (i+1) (neighborProduct j)) :
    GoodAt j i := by
  rw [neighborProduct, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · simpa [fixedOuter,Nat.mul_add,Nat.add_assoc] using h.1.2
  · intro hj
    have heq : fixedOuter (j-1) = 3*j-2 := by unfold fixedOuter; omega
    simpa [heq,show j ≠ 0 by omega] using h.2

private def root (p d c : ℕ) (target : ZMod p) : ZMod p :=
  (target-c)*(d:ZMod p)⁻¹

/-- The index progression forbids one residue. The column progression forbids
    at most three, arising from the constants 1, -1 and 5. -/
def indexRoots (b p : ℕ) : Finset (ZMod p) := {root p 10 (b+1) 0}
def columnRoots (a p : ℕ) : Finset (ZMod p) :=
  {root p 30 (3*(a+1)) 1, root p 30 (3*(a+1)) (-1), root p 30 (3*(a+1)) 5}

theorem roots_card (a b p : ℕ) :
    (indexRoots b p).card = 1 ∧ (columnRoots a p).card ≤ 3 := by
  classical
  constructor
  · simp [indexRoots]
  · unfold columnRoots
    have h₁ := card_insert_le (root p 30 (3*(a+1)) 1)
      ({root p 30 (3*(a+1)) (-1), root p 30 (3*(a+1)) 5} : Finset _)
    have h₂ := card_insert_le (root p 30 (3*(a+1)) (-1)) {root p 30 (3*(a+1)) 5}
    simp only [card_singleton] at h₂
    omega

private theorem eq_root {p d c : ℕ} (hp : Nat.Prime p) (hd : ¬ p ∣ d)
    {y t : ZMod p} (eq : (d : ZMod p)*y+c=t) : y = root p d c t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd' := mt (ZMod.natCast_eq_zero_iff d p).mp hd
  unfold root
  rw [← eq, add_sub_cancel_right]
  field_simp

theorem index_root_of_dvd {b i p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p)
    (hd : p ∣ 10*i+b+1) : (i : ZMod p) ∈ indexRoots b p := by
  have h10 : ¬ p ∣ 10 := by
    intro h
    have h' : p ∣ 2*5 := h
    rcases hp.dvd_mul.mp h' with h|h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  apply mem_singleton.mpr
  apply eq_root hp h10
  push_cast at he ⊢
  linear_combination he

def indicesForColumn (m a b : ℕ) (x : Fin m) : Finset (Fin m) :=
  univ.filter (fun i => GoodAt (10*x.val+a) (10*i.val+b))

def columnsForIndex (m a b : ℕ) (i : Fin m) : Finset (Fin m) :=
  univ.filter (fun x => GoodAt (10*x.val+a) (10*i.val+b))

theorem column_root_of_dvd {a x p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p)
    (hd : p ∣ neighborProduct (10*x+a)) : (x : ZMod p) ∈ columnRoots a p := by
  have h30 : ¬ p ∣ 30 := by
    intro h
    have h' : p ∣ (2*3)*5 := h
    rcases hp.dvd_mul.mp h' with h|h
    · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have := Nat.le_of_dvd (by decide) h; omega
  simp only [neighborProduct, hp.dvd_mul] at hd
  simp only [columnRoots, mem_insert, mem_singleton]
  rcases hd with (h|h)|h
  · left
    apply eq_root hp h30
    have eq := (ZMod.natCast_eq_zero_iff _ p).mpr h
    push_cast at eq ⊢
    linear_combination eq
  · right; left
    apply eq_root hp h30
    have eq := (ZMod.natCast_eq_zero_iff _ p).mpr h
    push_cast at eq ⊢
    linear_combination eq
  · split_ifs at h with isZero
    · have := Nat.le_of_dvd (by decide) h; omega
    · right; right
      apply eq_root hp h30
      have le : 2 ≤ 3*(10*x+a) := by omega
      have eq := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub le] at eq
      push_cast at eq ⊢
      linear_combination eq

private def factors (x : ℕ) := x.primeFactors.filter (7 ≤ ·)

private theorem neighbor_pos (j : ℕ) : 0 < neighborProduct j := by
  unfold neighborProduct
  split_ifs <;> apply Nat.mul_pos (by positivity) (by omega)

theorem index_degree_error {m a b : ℕ} (pair : Paired a b) (i : Fin m) :
    (m:ℝ)*density 3 (10*i.val+b+1) - 4^(factors (10*i.val+b+1)).card ≤
      (columnsForIndex m a b i).card := by
  let K := 10*i.val+b+1
  rw [show (4:ℝ) = 1+((3:ℕ):ℝ) by norm_num]
  apply GridDensity.lower_count_of_sieve (m := m) (w := 3) (factors K)
    (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp => by have h7 : 7 ≤ p := (mem_filter.mp hp).2; omega) (columnRoots a)
    (fun p _ => (roots_card a b p).2)
  intro x no
  apply mem_filter.mpr
  refine ⟨mem_univ _, good_of_coprime_product ?_⟩
  by_contra hn
  obtain ⟨p,hp,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have h7 := large_common_primes pair hp hi hj
  exact no p (mem_filter.mpr ⟨hp.mem_primeFactors hi (by omega),h7⟩)
    (column_root_of_dvd hp h7 hj)

theorem column_degree_error {m a b : ℕ} (pair : Paired a b) (x : Fin m) :
    (m:ℝ)*density 1 (neighborProduct (10*x.val+a)) -
      2^(factors (neighborProduct (10*x.val+a))).card ≤ (indicesForColumn m a b x).card := by
  let K := neighborProduct (10*x.val+a)
  rw [show (2:ℝ) = 1+((1:ℕ):ℝ) by norm_num]
  apply GridDensity.lower_count_of_sieve (m := m) (w := 1) (factors K)
    (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp => by have h7 : 7 ≤ p := (mem_filter.mp hp).2; omega) (indexRoots b)
    (fun p _ => (roots_card a b p).1.le)
  intro i no
  apply mem_filter.mpr
  refine ⟨mem_univ _, good_of_coprime_product ?_⟩
  by_contra hn
  obtain ⟨p,hp,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have h7 := large_common_primes pair hp hi hj
  exact no p (mem_filter.mpr ⟨hp.mem_primeFactors hj (neighbor_pos _).ne',h7⟩)
    (index_root_of_dvd hp h7 hi)

private theorem factor_primes {x p : ℕ} (hp : p ∈ factors x) : 7 ≤ p ∧ p.Prime :=
  ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩

private theorem rad_le {x : ℕ} (hx : 0 < x) : (∏ p ∈ factors x, p) ≤ x := by
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd x)

private theorem error_ratio {w x : ℕ} (hw : w < 7) :
    ((1+w:ℝ)^(factors x).card / density w x) =
      ∏ p ∈ factors x, ((w+1:ℝ)*p / (p-w)) := by
  change _ / (∏ p ∈ factors x, (1-w/(p:ℝ))) = _
  rw [← prod_const (s := factors x), ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  obtain ⟨h7,_⟩ := factor_primes hp
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have pw : (w:ℝ) < p := by exact_mod_cast (show w < p by omega)
  field_simp
  ring

private theorem relative_index_error {m k : ℕ} (hm : 10^6 ≤ m) (hk : 0 < k) (hkm : k ≤ 10*m) :
    (4:ℝ)^(factors k).card / density 3 k ≤ (3/100:ℝ)*m := by
  have h := GridDensity.index_error_squared (factors k) (fun _ hp => factor_primes hp)
  have hcast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hcast
  have hr : (∏ p ∈ factors k, (p:ℝ)) ≤ 10*m := by
    rw [← Nat.cast_prod]
    exact_mod_cast (rad_le hk).trans hkm
  have hnum : (10^6:ℝ) ≤ m := by exact_mod_cast hm
  have ratio := error_ratio (x := k) (w := 3) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, reduceCtorEq, show (1:ℝ)+3 = 4 by norm_num,
    show (3:ℝ)+1 = 4 by norm_num, show (1:ℝ)+1 = 2 by norm_num] at ratio
  rw [ratio]
  apply (pow_le_pow_iff_left₀ (prod_nonneg (fun p hp => by
    have hp' := (factor_primes hp).1
    have : (3:ℝ) < p := by exact_mod_cast (show 3 < p by omega)
    positivity)) (by positivity) (by decide : 2 ≠ 0)).mp
  nlinarith [mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (sub_nonneg.mpr hnum)]

private theorem relative_column_error {m k : ℕ} (hm : 10^6 ≤ m) (hk : 0 < k)
    (hkm : k ≤ (31*m)^3) :
    (2:ℝ)^(factors k).card / density 1 k ≤ (1/10:ℝ)*m := by
  have h := GridDensity.column_error_sixth (factors k) (fun _ hp => factor_primes hp)
  have hcast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hcast
  have hr : (∏ p ∈ factors k, (p:ℝ)) ≤ (31*m)^3 := by
    rw [← Nat.cast_prod]
    exact_mod_cast (rad_le hk).trans hkm
  have hnum : (10^6:ℝ) ≤ m := by exact_mod_cast hm
  have ratio := error_ratio (x := k) (w := 1) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, reduceCtorEq, show (1:ℝ)+3 = 4 by norm_num,
    show (3:ℝ)+1 = 4 by norm_num, show (1:ℝ)+1 = 2 by norm_num] at ratio
  rw [ratio]
  apply (pow_le_pow_iff_left₀ (prod_nonneg (fun p hp => by
    have hp' := (factor_primes hp).1
    have : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    positivity)) (by positivity) (by decide : 6 ≠ 0)).mp
  calc
    _ ≤ (17:ℝ)^6 * (31*m)^3 := hcast.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ = ((17:ℝ)^2 * (31*m))^3 := by ring
    _ ≤ (((1/10:ℝ)*m)^2)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (sub_nonneg.mpr hnum)]
    _ = _ := by ring

private theorem offset_bounds {a b : ℕ} (h : Paired a b) : a ≤ 9 ∧ b ≤ 9 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem min_index_degree {m a b : ℕ} (hm : 10^6 ≤ m) (pair : Paired a b) (i : Fin m) :
    (97/100:ℝ)*m*density 3 (10*i.val+b+1) ≤ (columnsForIndex m a b i).card := by
  have bounds := offset_bounds pair
  have rel := relative_index_error (k := 10*i.val+b+1) hm (by omega) (by have := i.isLt; omega)
  have hd := (div_le_iff₀ (density_pos (by decide))).mp rel
  have low := index_degree_error pair i
  linarith

theorem min_column_degree {m a b : ℕ} (hm : 10^6 ≤ m) (pair : Paired a b) (x : Fin m) :
    (9/10:ℝ)*m*density 1 (neighborProduct (10*x.val+a)) ≤ (indicesForColumn m a b x).card := by
  have bounds := offset_bounds pair
  have cap : neighborProduct (10*x.val+a) ≤ (31*m)^3 := by
    unfold neighborProduct
    have h := x.isLt
    rw [pow_succ, pow_two]
    apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    split_ifs <;> omega
  have rel := relative_column_error hm (neighbor_pos _) cap
  have hd := (div_le_iff₀ (density_pos (by decide))).mp rel
  have low := column_degree_error pair x
  linarith

/-- The four explicit estimates established in the draft, using zero-based indices.
    This predicate records exactly what the large-width assembly takes as input. -/
def DegreeEstimates (m a b : ℕ) : Prop :=
  (∀ x : Fin m, (9/10 : ℝ)*m*density 1 (neighborProduct (10*x.val+a)) ≤
    (indicesForColumn m a b x).card) ∧
  (∀ i : Fin m, (97/100 : ℝ)*m*density 3 (10*i.val+b+1) ≤
    (columnsForIndex m a b i).card) ∧
  (∑ x : Fin m, (density 1 (neighborProduct (10*x.val+a)))⁻¹) ≤ m*(5/4+8/100 : ℝ) ∧
  (∑ i : Fin m, (density 3 (10*i.val+b+1))⁻¹) ≤ m*(4/3+1/100 : ℝ)

theorem block_of_estimates {m a b : ℕ} (hm : 0 < m) (h : DegreeEstimates m a b) :
    BlockMatch m a b := by
  obtain ⟨dl,dr,ml,mr⟩ := h
  obtain ⟨pl,bl⟩ := GridDensity.inverse_degree_budget hm _ _ (by norm_num : (0:ℝ) < 9/10)
    (fun _ => density_pos (by decide)) dl ml (by norm_num)
  obtain ⟨pr,br⟩ := GridDensity.inverse_degree_budget hm _ _ (by norm_num : (0:ℝ) < 97/100)
    (fun _ => density_pos (by decide)) dr mr (by norm_num)
  obtain ⟨f,hf⟩ := GridDensity.matching_of_inverse_degrees
    (indicesForColumn m a b) (columnsForIndex m a b)
    (fun x i => by simp [indicesForColumn,columnsForIndex]) pl pr bl br
  exact ⟨f,fun x => (mem_filter.mp (hf x)).2⟩

theorem large_widths (estimates : ∀ m a b, 10^6 ≤ m → Paired a b → DegreeEstimates m a b)
    (n : ℕ) (hn : 10^7 ≤ n) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  apply prime_grid_of_four_matchings
  all_goals
    apply block_of_estimates (by omega)
    apply estimates <;> first | omega | decide +revert | simp [Paired]

/-- The residual analytic input consists only of mean inverse Euler products.
    The degree inequalities used in the matching criterion are unconditional. -/
def MeanBounds (m a b : ℕ) : Prop :=
  (∑ x : Fin m, (density 1 (neighborProduct (10*x.val+a)))⁻¹) ≤ m*(5/4+8/100 : ℝ) ∧
  (∑ i : Fin m, (density 3 (10*i.val+b+1))⁻¹) ≤ m*(4/3+1/100 : ℝ)

end GridLarge

namespace GridLarge

open Finset GridMatching

private def primeRange (X : ℕ) := (Icc 7 X).filter Nat.Prime

private theorem range_good {X p : ℕ} (h : p ∈ primeRange X) : 7 ≤ p ∧ Nat.Prime p :=
  ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

private theorem inverse_product {w k X : ℕ} (hw : w < 7) (hk : 0 < k) (hX : k ≤ X) :
    (density w k)⁻¹ = ∏ p ∈ primeRange X, (1 + if p ∣ k then (w:ℝ)/(p-w) else 0) := by
  classical
  let s := k.primeFactors.filter (7 ≤ ·)
  have sub : s ⊆ primeRange X := by
    intro p h
    obtain ⟨hpf,h7⟩ := mem_filter.mp h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h7,(Nat.le_of_dvd hk hd).trans hX⟩,hp⟩
  change (∏ p ∈ s, (1 - w/(p:ℝ)))⁻¹ = _
  rw [← prod_inv_distrib]
  calc
    _ = ∏ p ∈ s, (1 + if p ∣ k then (w:ℝ)/(p-w) else 0) := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hd,h7⟩ := mem_filter.mp hp
      rw [if_pos (Nat.dvd_of_mem_primeFactors hd)]
      have ppos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have pw : (w:ℝ) < p := by exact_mod_cast (show w < p by omega)
      field_simp [sub_ne_zero.mpr (ne_of_gt pw)]
      ring
    _ = _ := (prod_subset sub (by
      intro p hp hn
      have hg := range_good hp
      have hd : ¬ p ∣ k := fun h => hn (mem_filter.mpr ⟨hg.2.mem_primeFactors h hk.ne',hg.1⟩)
      simp [hd]))

private theorem euler_bound {w q : ℕ} {X : ℕ} (hw : w < 7) {D : ℝ}
    (hd : 0 < D) (bound : (∑ p ∈ primeRange X, (w:ℝ)/(p-w)*(q/p)) < 1-1/D) :
    (∏ p ∈ primeRange X, (1+(w:ℝ)/(p-w)*(q/p))) ≤ D := by
  let t := fun p : ℕ => (w:ℝ)/(p-w)*(q/p)
  have small : ∑ p ∈ primeRange X, t p < 1 := by
    dsimp [t]; linarith [one_div_pos.mpr hd]
  apply (GridDensity.product_bound_of_sum t (by
    intro p hp
    have h7 := (range_good hp).1
    have pw : (w:ℝ) < p := by exact_mod_cast (show w < p by omega)
    dsimp [t]; positivity) small).trans
  apply (div_le_iff₀ (sub_pos.mpr small)).mpr
  have b := (div_le_iff₀ hd).mp (show 1/D ≤ 1-∑ p ∈ primeRange X, t p by
    dsimp [t]; linarith)
  linarith

private theorem index_main (X : ℕ) :
    (∏ p ∈ primeRange X, (1+(3:ℝ)/(p-3)*(1/p))) ≤ 4/3 := by
  apply (by simpa only [Nat.cast_ofNat,Nat.cast_one] using euler_bound (X:=X) (D:=4/3) (w:=3) (q:=1) (by decide) (by norm_num))
  have h := (Rat.cast_lt (K:=ℝ)).mpr (GridDensity.index_euler_sum (primeRange X) (fun _ => range_good))
  push_cast at h
  calc
    _ = ∑ p ∈ primeRange X, (3:ℝ)/(p*(p-3)) := by
      apply sum_congr rfl; intro p _; simp [div_eq_mul_inv]; ring
    _ < _ := by linarith

private theorem column_main (X : ℕ) :
    (∏ p ∈ primeRange X, (1+(1:ℝ)/(p-1)*(3/p))) ≤ 5/4 := by
  apply (by simpa only [Nat.cast_ofNat,Nat.cast_one] using euler_bound (X:=X) (D:=5/4) (w:=1) (q:=3) (by decide) (by norm_num))
  have h := (Rat.cast_lt (K:=ℝ)).mpr (GridDensity.column_euler_sum (primeRange X) (fun _ => range_good))
  push_cast at h
  calc
    _ = ∑ p ∈ primeRange X, (3:ℝ)/(p*(p-1)) := by
      apply sum_congr rfl; intro p _; simp [div_eq_mul_inv]; ring
    _ < _ := by linarith

private theorem index_weights {X : ℕ} (t : Finset ℕ) (sub : t ⊆ primeRange X) :
    (∏ p ∈ t, (3:ℝ)/(p-3)*1) ≤ 2 * ∏ p ∈ t, (4*(p:ℝ)⁻¹) := by
  let f := fun p : ℕ => (3:ℝ)*p/(4*(p-3))
  let exc : Finset ℕ := {7,11}
  have fp p (h : p ∈ t) : 0 ≤ f p := by
    have hg := (range_good (sub h)).1
    have hh : (3:ℝ) < p := by exact_mod_cast (show 3 < p by omega)
    dsimp [f]; positivity
  have bound : (∏ p ∈ t, f p) ≤ ∏ p ∈ exc, f p := by
    apply (prod_le_prod_of_subset_of_le_one (s:=t ∩ exc) (t:=t) inter_subset_left fp ?_).trans
    · apply prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ h => fp _ (mem_inter.mp h).1)
      intro p hp _
      simp only [exc,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> norm_num [f]
    · intro p hp hn
      obtain ⟨h7,hprime⟩ := range_good (sub hp)
      have ne : p ∉ exc := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
      have h12 : 12 ≤ p := by
        by_contra! h
        interval_cases p <;> first | solve | simp [exc] at ne | norm_num [Nat.prime_def_lt] at hprime
      have hh : (12:ℝ) ≤ p := by exact_mod_cast h12
      apply (div_le_iff₀ (show 0 < 4*((p:ℝ)-3) by linarith)).mpr
      linarith
  have small : (∏ p ∈ exc, f p) ≤ 2 := by norm_num [exc,f]
  have eq : (∏ p ∈ t, (3:ℝ)/(p-3)*1) = (∏ p ∈ t, f p) * ∏ p ∈ t, (4*(p:ℝ)⁻¹) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hg := (range_good (sub hp)).1
    have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    dsimp [f]; field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right (bound.trans small) (prod_nonneg (fun _ _ => by positivity))

private theorem harmonic_errors {m : ℕ} (hm : 10^6 ≤ m) :
    2 * GridDensity.restrictedHarmonic (10*m)^4 ≤ m*(1/100:ℝ) ∧
    GridDensity.restrictedHarmonic ((31*m)^3)^4 ≤ m*(8/100:ℝ) := by
  have hmR : (10^6:ℝ) ≤ m := by exact_mod_cast hm
  let y := Real.sqrt (Real.sqrt ((m:ℝ)/10^6))
  have yfour : y^4 = (m:ℝ)/10^6 := by
    dsimp [y]
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have y1 : 1 ≤ y := by
    apply le_of_not_gt
    intro lt
    have h := pow_lt_pow_left₀ lt y0 (by decide : 4 ≠ 0)
    rw [yfour,one_pow] at h
    linarith
  have ylog := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
  have expLower : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have endpoint {k : ℕ} {A : ℝ} (ha : 0 < A) (h : A < (27/10:ℝ)^k) : Real.log A < k := by
    apply (Real.log_lt_iff_lt_exp ha).mpr
    simpa using (h.trans_le (pow_le_pow_left₀ (by norm_num) expLower k)).trans_eq
      (Real.exp_nat_mul 1 k).symm
  have bound {c : ℕ} (hc : 0 < c) {L : ℝ} (hlog : Real.log ((c:ℝ)*10^6) ≤ L) :
      Real.log ((c*m:ℕ):ℝ) ≤ L+4*(y-1) := by
    have ey : ((c*m:ℕ):ℝ) = ((c:ℝ)*10^6)*y^4 := by push_cast; rw [yfour]; ring
    rw [ey, Real.log_mul (by positivity) (by positivity : y^4 ≠ 0),Real.log_pow]
    norm_num only [Nat.cast_ofNat] at hlog ⊢
    linarith
  have h10 := bound (c:=10) (by decide) ((endpoint (k:=17) (by norm_num) (by norm_num)).le)
  have h31 := bound (c:=31) (by decide) ((endpoint (k:=18) (by norm_num) (by norm_num)).le)
  have hA := GridDensity.restrictedHarmonic_le (10*m)
  have hB := GridDensity.restrictedHarmonic_le ((31*m)^3)
  rw [Nat.cast_pow,Real.log_pow] at hB
  norm_num only [Nat.cast_ofNat] at h10 h31 hB
  have hA' : GridDensity.restrictedHarmonic (10*m) ≤ (2+4*17/15)*y := by linarith
  have hB' : GridDensity.restrictedHarmonic ((31*m)^3) ≤ (2+4*18/5)*y := by linarith
  have nonneg (X : ℕ) : 0 ≤ GridDensity.restrictedHarmonic X :=
    sum_nonneg (fun _ _ => by positivity)
  have a := pow_le_pow_left₀ (nonneg _) hA' 4
  have b := pow_le_pow_left₀ (nonneg _) hB' 4
  rw [mul_pow _ y,yfour] at a b
  constructor <;> linarith

theorem mean_bounds {m a b : ℕ} (hm : 10^6 ≤ m) (pair : Paired a b) : MeanBounds m a b := by
  have bounds : a ≤ 9 ∧ b ≤ 9 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨errA,errB⟩ := harmonic_errors hm
  have capA (i : Fin m) : 10*i.val+b+1 ≤ 10*m := by have := i.isLt; omega
  have posB (x : Fin m) : 0 < neighborProduct (10*x.val+a) := by
    unfold neighborProduct; split_ifs <;> apply Nat.mul_pos (by positivity) (by omega)
  have capB (x : Fin m) : neighborProduct (10*x.val+a) ≤ (31*m)^3 := by
    unfold neighborProduct
    have h := x.isLt
    rw [pow_succ,pow_two]
    apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    split_ifs <;> omega
  have A := GridDensity.arithmetic_mean (q:=1) (C:=2) (fun i : Fin m => 10*i.val+b+1)
    (by intro i; omega) capA (primeRange (10*m)) (fun _ => range_good) (indexRoots b)
    (fun p _ => (roots_card a b p).1.le)
    (fun _ hp _ h => index_root_of_dvd (range_good hp).2 (range_good hp).1 h)
    (fun p => (3:ℝ)/(p-3)) (by
      intro p hp; have hg := (range_good hp).1
      have : (3:ℝ) < p := by exact_mod_cast (show 3 < p by omega)
      positivity) (by norm_num) (by simpa only [Nat.cast_one] using (index_weights (X:=10*m)))
  have B := GridDensity.arithmetic_mean (q:=3) (C:=1)
    (fun x : Fin m => neighborProduct (10*x.val+a)) posB capB
    (primeRange ((31*m)^3)) (fun _ => range_good) (columnRoots a)
    (fun p _ => (roots_card a b p).2)
    (fun _ hp _ h => column_root_of_dvd (range_good hp).2 (range_good hp).1 h)
    (fun p => (1:ℝ)/(p-1)) (by
      intro p hp; have hg := (range_good hp).1
      have : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      positivity) (by norm_num) (by
      intro t ht
      rw [one_mul]
      apply prod_le_prod
      · intro p h; have hg := (range_good (ht h)).1
        have : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
        positivity
      · intro p h; have hg := (range_good (ht h)).1
        have hh : (7:ℝ) ≤ p := by exact_mod_cast hg
        norm_num only [Nat.cast_ofNat]
        rw [mul_comm (1/((p:ℝ)-1)) 3, mul_one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at A B
  constructor
  · calc
      _ = _ := sum_congr rfl (fun x _ => inverse_product (w:=1) (by decide) (posB x) (capB x))
      _ ≤ _ := by simpa only [Nat.cast_one] using B
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (column_main ((31*m)^3)) (Nat.cast_nonneg m (α:=ℝ))]
  · calc
      _ = _ := sum_congr rfl (fun i _ => inverse_product (w:=3) (by decide) (by omega) (capA i))
      _ ≤ _ := by simpa only [Nat.cast_ofNat] using A
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (index_main (10*m)) (Nat.cast_nonneg m (α:=ℝ))]

/-- An unconditional prime labeling for every three-row grid of width at least ten million. -/
theorem prime_grid_large (n : ℕ) (hn : 10^7 ≤ n) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  apply large_widths _ n hn
  intro m a b hm h
  exact ⟨min_column_degree hm h, min_index_degree hm h, mean_bounds hm h⟩

end GridLarge

/-- Every three-row rectangular grid admits a bijection with the labels 1,…,3n
    for which adjacent labels are coprime. -/
theorem three_row_prime_labeling (n : ℕ) :
    ∃ f : Fin 3 × Fin n ≃ Fin (3*n), ∀ p q, GridMatching.GridAdj p q →
      Nat.Coprime ((f p).val+1) ((f q).val+1) := by
  rcases lt_or_ge n (10^7) with hn|hn
  · exact GridFinite.grids_of_block GridFinite.finiteRange (by omega)
  · exact GridLarge.prime_grid_large n hn

theorem OMA.solution : OMA.R_grid_prime_labeling_R1_H2_R1.H1 := by
  intro n _
  exact three_row_prime_labeling n
