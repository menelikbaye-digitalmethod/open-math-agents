import FormalConjectures.GreensOpenProblems.«14»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-! Exact mixed van der Waerden numbers as tabulated by Ahmed, Kullmann and Snevily,
https://arxiv.org/abs/1102.5433, Appendix A.
The order and certificate bridge below are adapted from Dominic
Dabish’s Apache-2.0 Green14 proofs, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf
of https://github.com/DomTheDeveloper/formal-conjectures. Credit: @Deldor14. -/

open Set
open scoped Classical

namespace Green14

theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
theorem W_ge_succ_of_not_mem (k r N : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

end Green14

open Set
open scoped Classical

namespace Green14.FunctionCertificateBridge

/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
private def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j+1 => starts m d j &&& (m >>> ((j+1)*d))

private theorem start_bit {m d a j : Nat}
    (h : ∀ i ≤ j, m.testBit (a + i*d) = true) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero => simpa [starts] using h 0 le_rfl
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (Nat.le_succ_of_le hi), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

private def clear (N k m : Nat) : Bool :=
  (List.range ((N-1)/(k-1))).all fun d => starts m (d+1) (k-1) == 0

private lemma mismatch {N k m : Nat} (hk : 2 ≤ k) (hc : clear N k m = true)
    {a d : Nat} (hd : 0 < d) (he : a + (k-1)*d < N) :
    ∃ i < k, m.testBit (a+i*d) = false := by
  by_contra! h
  have hmul : d*(k-1) ≤ N-1 := by rw [Nat.mul_comm]; omega
  have hle := (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).mpr hmul
  have hz := List.all_eq_true.mp hc (d-1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d by omega)] at hz
  have H := start_bit (a := a) (j := k-1) (m := m) (d := d) (by
    intro i hi
    simpa using h i (by omega))
  simp [hz] at H

def boolColor : Bool → Fin 2
  | false => 0
  | true => 1

lemma boolColor_injective : Function.Injective boolColor := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolColor]

def certificateColoring (N : Nat) (coloring : Nat → Bool) : Icc 1 N → Fin 2 :=
  fun x => boolColor (coloring (x.1 - 1))

private lemma mem_coe_finset_set_iff {N : Nat} {s : Finset (Icc 1 N)} {z : Nat} :
    z ∈ ({(x : Nat) | x ∈ s} : Set Nat) ↔ ∃ x ∈ s, (x : Nat) = z := by
  simp

lemma no_monoAP_of_hasAP_eq_false
    {N k mask : Nat} {coloring : Nat → Bool} {color : Bool}
    (hk : 2 ≤ k) (hcheck : clear N k mask = true)
    (hmask : ∀ i < N, coloring i = color → mask.testBit i = true) :
    ¬ ∃ s : Finset (Icc 1 N),
        ({(x : Nat) | x ∈ s}).IsAPOfLength k ∧
          ∀ x ∈ s, certificateColoring N coloring x = boolColor color := by
  rintro ⟨s, hAP, hmono⟩
  rcases hAP with ⟨start, step, hWith⟩
  let T : Set Nat := {(x : Nat) | x ∈ s}
  have hT : T.IsAPOfLengthWith k start step := hWith
  have term_mem (i : Nat) (hi : i < k) : start + i * step ∈ T := by
    rw [hT.2]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
  have start_mem : start ∈ T := by simpa using term_mem 0 (by omega)
  have last_mem : start + (k - 1) * step ∈ T := term_mem (k - 1) (by omega)
  rcases (mem_coe_finset_set_iff.mp start_mem) with ⟨x0, hx0s, hx0⟩
  rcases (mem_coe_finset_set_iff.mp last_mem) with ⟨xlast, hxlasts, hxlast⟩
  have hstart_lo : 1 ≤ start := by simpa [hx0] using x0.2.1
  have hstart_hi : start ≤ N := by simpa [hx0] using x0.2.2
  have hlast_hi : start + (k - 1) * step ≤ N := by simpa [hxlast] using xlast.2.2
  have hstep_pos : 0 < step := by
    by_contra hnot
    have hstep : step = 0 := Nat.eq_zero_of_not_pos hnot
    have hTsingle : T = {start} := by
      rw [hT.2]
      ext z
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hstep]
      · intro hz
        have hz' : z = start := by simpa using hz
        subst z
        refine ⟨0, ?_, by simp [hstep]⟩
        exact_mod_cast (show 0 < k by omega)
    have hcard : (k : ℕ∞) = 1 := by
      rw [← hT.1, hTsingle]
      simp
    have : k = 1 := by exact_mod_cast hcard
    omega
  have hend0 : start - 1 + (k - 1) * step < N := by omega
  obtain ⟨i, hi, hmismatch⟩ :=
    mismatch hk hcheck hstep_pos hend0
  have hiterm : start + i * step ∈ T := term_mem i hi
  rcases (mem_coe_finset_set_iff.mp hiterm) with ⟨x, hxs, hx⟩
  have hxindex : x.1 - 1 = start - 1 + i * step := by
    have hxval : x.1 = start + i * step := hx
    omega
  have hcolor := hmono x hxs
  have hbool : coloring (start - 1 + i * step) = color := by
    apply boolColor_injective
    simpa [certificateColoring, hxindex] using hcolor
  have hbound := Nat.mul_le_mul_right step (show i ≤ k-1 by omega)
  have ht := hmask _ (by omega) hbool
  simp_all

end Green14.FunctionCertificateBridge

open Green14.FunctionCertificateBridge
namespace OMA.VDW
open Set Green14
private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)

private def clauses (N k : Nat) (b : Bool) : List (Std.Sat.CNF.Clause Nat) :=
  (List.range N).flatMap fun j =>
    (List.range (N-(k-1)*(j+1))).map fun a =>
      (List.range k).map fun i => (a+i*(j+1),b)

private def formula (N r : Nat) : Std.Sat.CNF Nat :=
  ⟨(clauses N 3 true ++ clauses N r false).toArray⟩

private lemma block_forces {N k : Nat} (c : Icc 1 N → Fin 2) (b : Bool) (v : Fin 2)
    (bits : Nat → Bool)
    (hc : ∀ i (hi : i < N), bits i ≠ b → c ⟨i+1,by constructor <;> omega⟩ = v)
    (bad : ¬ ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = v) :
    ∀ C ∈ clauses N k b, Std.Sat.CNF.Clause.eval bits C = true := by
  intro C hC
  obtain ⟨j,_,a,ha,rfl⟩ := (by simpa [clauses] using hC :
    ∃ j < N, ∃ a < N-(k-1)*(j+1), (List.range k).map (fun i => (a+i*(j+1),b)) = C)
  by_contra h
  apply bad
  apply progression_at (d := j+1) (a := a) (by omega) c v
  · intro i
    have hle := Nat.mul_le_mul_right (j+1) (show i.val ≤ k-1 by omega)
    omega
  · intro i hi
    apply hc _ hi
    intro heq
    apply h
    apply List.any_eq_true.mpr
    exact ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,by simpa using heq⟩

private theorem of_unsat {N r : Nat} (hu : (formula N r).Unsat) :
    N ∈ Green14.mixedMonoAPGuaranteeSet 3 r := by
  intro c
  by_contra h
  rw [not_or] at h
  let bits (i : Nat) := if hi : i < N then decide (c ⟨i+1,by constructor <;> omega⟩ = 1) else false
  have hb (i : Nat) (hi : i < N) : bits i = decide (c ⟨i+1,by constructor <;> omega⟩ = 1) := by simp [bits,hi]
  have hval : (formula N r).eval bits = true := by
    apply Array.all_eq_true'.mpr
    intro C hC
    have hmem : C ∈ clauses N 3 true ∨ C ∈ clauses N r false := by simpa [formula] using hC
    rcases hmem with hr | hb'
    · apply block_forces c true 0 bits ?_ h.1 C hr
      intro i hi hn
      rw [hb i hi] at hn
      have hne : c ⟨i+1,by constructor <;> omega⟩ ≠ 1 := by simpa using hn
      exact (show ∀ x : Fin 2, x ≠ 1 → x = 0 by decide) _ hne
    · apply block_forces c false 1 bits ?_ h.2 C hb'
      intro i hi hn
      rw [hb i hi] at hn
      simpa using hn
  simpa [hu bits] using hval

end OMA.VDW

namespace OMA.VDW
open Std.Sat

/-- The positive and negative literals of a clause are two bit sets. -/
private abbrev Masks := Nat × Nat
private def holds (v : Nat → Bool) (c : Masks) : Prop :=
  ∃ i, (if v i then c.1 else c.2).testBit i = true

private def masks : CNF.Clause Nat → Masks
  | [] => (0,0)
  | (i,s)::xs =>
    let c := masks xs
    if s then (c.1 ||| 2^i,c.2) else (c.1,c.2 ||| 2^i)

private lemma literal_in_masks {x : Nat × Bool} {C : CNF.Clause Nat} (hx : x ∈ C) :
    (if x.2 then (masks C).1 else (masks C).2).testBit x.1 = true := by
  induction C with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · cases x with | mk i b => cases b <;> simp [masks,Nat.testBit_two_pow]
    · have hh := ih ht
      obtain ⟨i,b⟩ := y
      obtain ⟨j,c⟩ := x
      cases b <;> cases c <;> simp_all [masks]

/- The input encoding and the 31-site coloring are retained from the previous proof.
The 32-site upper bound uses a new finite search. Each branch tries both values
of one site. A branch ends only after an original progression clause has all
of its literals falsified. The kernel checks all 3,003 actions. -/

/-- A pair records which variables have already been set true and false. -/
private def agrees (v : Nat → Bool) (s : Masks) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧
    (∀ i, s.2.testBit i = true → v i = false)

private def splitState (s : Masks) (i : Nat) (b : Bool) : Masks :=
  if b then (s.1 ||| 2^i, s.2) else (s.1, s.2 ||| 2^i)

private theorem agrees_split (v : Nat → Bool) (s : Masks) (h : agrees v s) (i : Nat) :
    agrees v (splitState s i (v i)) := by
  obtain ⟨ht,hf⟩ := h
  cases hi : v i <;> simp only [agrees,splitState,if_true,if_false,Bool.false_eq_true]
  · refine ⟨ht,fun j hj => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with H|rfl
    · exact hf _ H
    · exact hi
  · refine ⟨fun j hj => ?_,hf⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with H|rfl
    · exact ht _ H
    · exact hi

private def conflict (s c : Masks) : Bool :=
  decide (c.1 &&& s.2 = c.1 ∧ c.2 &&& s.1 = c.2)

private theorem consistent {s c : Masks} {v : Nat → Bool}
    (h : agrees v s) (hc : holds v c) : conflict s c = false := by
  apply decide_eq_false
  rintro ⟨ht,hf⟩
  obtain ⟨i,hi⟩ := hc
  cases hv : v i with
  | false =>
    have ha := congrArg (fun n : Nat => n.testBit i) hf
    simp [hv] at hi
    simp [Nat.testBit_and,hi] at ha
    simpa [hv] using h.1 i ha
  | true =>
    have ha := congrArg (fun n : Nat => n.testBit i) ht
    simp [hv] at hi
    simp [Nat.testBit_and,hi] at ha
    simpa [hv] using h.2 i ha

/-- A small opcode splits on that variable. A larger one closes the current
branch with the indicated input clause. -/
private def advance (n : Nat) (rows : Array Masks) (op : Nat) : List Masks → List Masks
  | [] => []
  | s :: todo =>
    if op < n then splitState s op false :: splitState s op true :: todo
    else if h : op-n < rows.size then
      if conflict s rows[op-n] then todo else s :: todo
    else s :: todo

private def run (n : Nat) (rows : Array Masks) : Nat → Nat → List Masks → List Masks
  | 0, _, states => states
  | k+1, code, states => run n rows k (code >>> 9) (advance n rows (code % 512) states)

private theorem run_sound {n : Nat} {rows : Array Masks} {v : Nat → Bool}
    (allrows : ∀ j (hj : j < rows.size), holds v rows[j]) (k code : Nat) (states : List Masks)
    (live : ∃ s ∈ states, agrees v s) : ∃ s ∈ run n rows k code states, agrees v s := by
  induction k generalizing code states with
  | zero => exact live
  | succ k ih =>
    apply ih
    obtain ⟨s,hm,hs⟩ := live
    cases states with
    | nil => simp at hm
    | cons first more =>
      let op := code % 512
      change ∃ t ∈ advance n rows op (first::more), agrees v t
      by_cases hx : op < n
      · simp only [advance,if_pos hx,List.mem_cons] at *
        rcases hm with rfl|hm
        · exact ⟨_, by cases h : v op <;> simp [h], agrees_split v s hs op⟩
        · exact ⟨s,Or.inr (Or.inr hm),hs⟩
      · simp only [advance,if_neg hx]
        split
        next h =>
          rcases List.mem_cons.mp hm with rfl|hm
          · simp only [consistent hs (allrows _ h),Bool.false_eq_true,if_false]
            exact ⟨s,by simp,hs⟩
          · split <;> exact ⟨s,by simp [hm],hs⟩
        next => exact ⟨s,hm,hs⟩

private def rows32 : Array Masks := (formula 32 6).clauses.map masks

private def tape : Nat := 0x4723b349b556868e0110c0a270401e9c9e0e14c32350b05dc81e6d80c2ae10db600009a2d89f21d47008ee03228240ec10cae8082a0502e8d3fb19b432167d079dc1c3c0108c0a0457a4d57288542ef20b36012006986d96036086574041502816c20d2ec0a320a04d5c1854018240c8f4d66f52a33c8168c02802888f019100c2804821ca1f6e0102ce20e364020aa3d02c86e0d05df61f77874f2052382c12c30daf00c330a8528d637d0791e033c0108c0a0457e4f582905830f30bb6414016a07198046186d78061985428c20d2ec0a2b058315e195481c2749accc657626c02400d40e33008ae0c238040c7c8754601308280ec30daf00c500b0c82614a953e493a4f84c30f903b542a1d82069e416004b6c06103829c61d6d009861b5e018a0161904c28c10cae80847048ac180b4c85d28080903637339ad52848d0090808260381a9a9d0d94830340a859c61d6d00828e00d02289617c0711a013b00888080330030b9018a4120aa2cfac46c0c055f21d7686cee03228240f62895588808033e40ee30a075a41a6500980185c80c52090530432ba020c426125685d4e0505d1e6b4a6006172033b008c2072202014f80e2f0280698d6a2f5d7686d4601128140f63608657404538151a0105bd004c70f862041e7c07178140355625565e0511a010330432ba0229c0a0b6906994026006172033081c14990ba5010310984902153e8241b48aace67f5f720543cd20d32804a803278381279805661d358502ec00c2e40646040a8160aaac5a44bc0a2a0245a0001a1a1f5c8291e0801cb27351aa3e00c560d071f8007a0098e1f600286e190c015e6017480d661d4c848d6140ba042a7d048ac160dac5724b39500503340985091a0105abc1aa00a0658e1f4f874e41b0c4b260e90680de601598755a0b4386cd6140bc2008fa04079f01c51000c009034b2be6003025c41c6c80580185c80c8c081502c14c20d2ec0a4f0a8c424134c0592607060463f369c54e8ef3062340c01a2a400845038a414096e8142ee30eb68040ba453ac2f501a243a530b865e01e73000f4062403014c40e2f40e340b0568f647d87d20043c8148e0b04d8251592985c32f40c36816026a8759a05620717a071a0582ac30daf00c2c06035601a5502029489b52d82195d010ee03310208a0905be43abd0aad800079d556475275011681e1c068315f5e019601a5007828f90ead800077e805ea036082c335a8ad648e0b04b0c36bc032c034146a8759a05620717a07360602a990ba50102c0603504163f028254aad4ca59636c82802d50eb340aaf0ca3c060d7d07948023102c10c40e2f40e510b8cc2815ab45e30a90696c02075d02c09329fd06aef50c9040a030d40c3ef90eaf42ab6000980c077d079dc1c52009280d3102c10820b1f814320a04aa7578acb91a0b034ae77505007828a80923416065b0011c022d8100f2eb20980c077d079541452008f0043102c10f501ad43e6d0b0660a1b7985c032e8ad855012510000cf10fb9c02d30d988100b72079b603620717a072885c66140ab0834bb02920142c0683134184a824274a91c626128a0bd406197686d6c00130180ee00d29004086e815661d4f071320d0ba082c7e050c426129853ab29d0da08241680875ba1702b1038bd03a1432810693c2615ab508500a1381c10d10cb24029509a40087d068268b52b238034a40109c122603021da1b5e8556c0003cb688940923c0608a8c8a2f105b0004a0503ad03c9404049fa017a80c701a1b85c32f80e3382c067a00902153e8241aea0231c3ec0052682618a44c176054d0612a0927854621209a602c9303920142c06830d0143282c220ea3d2a2f18af50ebb2963079661d1b0582ef80e3b436c70f8456c0e2d00c00f40128c026709835be19128140f219950c4a0503b8838d900a7c3a1360045581653010f40e3b008c80d0534010840a061d81a4902c0d389d55686f50723c105d0300dfa016f81c3279029901447058369b22b33ec3e6807051ee057681d3a160dc8a7d618380e02050eac8389d0d9503416680218e1f6002908140c34432c9009f41a118d55124062281c1761a1d81ee1b46000820702ae4225d0300dc41c6c8054c041482c5008053bc3a95071a82c670684d7e175c008131a994d298510b8cc28136f8640f43b03dc368c001d40243038157e175c008500804d127b613585c28f80e1d804440401a4d557681c36c900afc2eb8010a01009600617203428649e1308ab02ca60202a6132ac93c26117b86dba1702d56b3669ed8dac1e560282d0d08bec281f82805ee053786037070ebd4325d0300d7e175c0092a134801012c40e2f40e0ea656178064206068160a5718c1e5f824a6191a8582f558bcb5700248010ba0604bd4328f0400e2f63550514802043a406c60f2fc12530c8d42c17620717a07073543acd02a04226709990140d4e0692e0b0ad1a933490d406c180b3a406cd0a990140d798058c1e5f8242ef70daec260590cae7150a9bdc0a8b0f954321b798058c1e5f8246c180b811e40074009641c0b561841a5d814d41609a5c2a92030ac1a2a0502e45589824816600481a7ae20e36402c00c2e406a6020a8160a610697605338342716ae3b034a20001a59625d84d180002b0030b901a98086406829e601630797e09598755a0b0bd5659298b5898018460001500023e00c1c7b86c0af300afc12b30e85dc81e6d80d381a4b82d0a19408349e130aa602c930384500143e020940e06526354c690699402560594c04220185009053b838d00c320007c060226534ad9442a137c875be1903b183cbf04a783817a4a642e940419c266405036af5b924e13e130c4fe5f414600014ae0627c2618630793c1c388682f2b97ba0180279001641c560290c1a3504c2d0701be40e1d8487dee1b2f8200b2baf17c0a087086db0005f85d70022281c520a04cbd28083384cc80a23824560c06b0432ba0225c2a920302c9c1426038601109042914b9148ebf18a936000c908a9406095b820b60400b780cb40f0e034187c874cc0c09466734c1c06830e40f36c068e010317a0e5886d5609448750a11348482aeb02a6c28196785cf60b03cc667568c50e50f80e34432c900845c21b6c000ba0304ae81640010900a04810790c1a34854a014093783006a2c562d6579000ca1105bac32dd0b88c06057b069d41848024091895d860c1c7f06804a501a400843028259e175e8556c003d82c0ed60f3380c820903a415b4d864a4180a58693667887dce013d81c16c4071c0321c72079b6035886c6a171a0502ae80126022660918c120c628757c080b4826f4623020540b0651a9f527b011141e2a06034f2003c43ee7009ec0e2a0602d8a1d5f0206a170b53a5d613102016f501a243a530b866295a7506008d60f3143abe040d42e16620717a073d018900c072c436ab04856733bab3d808e004068f4063282c900c0755ab5659757d920155854130a073c8160083009f0063806439080f3d8345e038118a1d5f0213a1b4c0302cc00c2e40611a1d5d82195d010f6071482417535b80488061402411569756abef8032782e1c7086db00068865920104c203cba059780e0488cb1740b3a000bc07023b838be0b2dc0244030a0120860061720308b4834ca011f81c690a99818124b05122050552699378cd084e0704bb838d2051a42a127b011840c0d3e83cbe0b2dc02088ccce8142ac3d83474001080c040dbe83cbe0b2dc022703821f61f778754a0304d5d760531824189b0ca5814330a8c824148c54eaf3b4d850da160cc2c3b050d8065cdb01b1038bd03ac436330a055841a5d814cc1206492a6eb02ad43e199dd81840c5087c34c40e2f40eb10d9a424157d0797c165b80554145200811539649e29605f05810fe013d808a10f869ea1901af40eb10d855c41c6c8052c1448814fc123d018900c0526830950483906173f82c9a1109d1a41494185c26eb0cb342a91051e412059bce6a8f4013780c183c010c6092302818be0b2dc028f0182292990ba5010690a9981812aa5622d2f470300f2c9e545421f0aaa4268e0601d6e014780cb805044be79407787426b70089c0e087d87d56155280cf205318301304003d8086e0b86a0c1c7a060052f8b5895213518040ee801350386304831ca1f6e0118a1d5f020a4181a0542d314a020d21533030a0161904c24c30daf00c9b0ca58141425844920b168381b46a4c5a2f5c943143ab20e0d42a167980544003304818ec0d378302402019ae1f6781d8c1e5f82506130bbdc36eb0ca441405a648e4953882e004a5018a0140975815be075a87c721b0cbe83c670684dec047601938150d466596283875fe1b01a980891029100c0a90d71381a298642a940923c066405035ae1f6781d8c1e5f82506130bb4030c8002f82cb7009f018088cd52b13c4e054dc170d4303d060e00a5edc023143abe042c838340a859861b5e018ce1306c96a8ec0306a79616183436c50eaf810b20e1a826167d87d7e175c00956155280c129b0ca5814840c200184e09052435797a44145f0401678e10db6000bf0bae004a5018a41409608657404330302515adbac320595d857412022fc2eb801294066306025e400628757c0859071580a0b55257288ad857e1704bfc06f70286dec1a023c800be042c8381671875b4024d8652c0a42061000c2704828970aa480c7f099ec0e490682c5e1117038200f

set_option maxRecDepth 8000 in
private theorem exhausted : run 32 rows32 3003 tape [(0,0)] = [] := by decide +kernel

private theorem forced : 32 ∈ Green14.mixedMonoAPGuaranteeSet 3 6 := by
  apply of_unsat
  intro v
  by_contra hv
  have H : (formula 32 6).eval v = true := by simpa using hv
  have allrows (i : Nat) (hi : i < rows32.size) : holds v rows32[i] := by
    have hj : i < (formula 32 6).clauses.size := by simpa [rows32] using hi
    obtain ⟨⟨j,b⟩,hm,he⟩ := List.any_eq_true.mp ((Array.all_eq_true.mp H) i hj)
    have hb : v j = b := by simpa using he
    refine ⟨j,?_⟩
    simpa [rows32,hb] using (literal_in_masks hm)
  have start : ∃ s ∈ ([(0,0)] : List Masks), agrees v s :=
    ⟨(0,0),by simp,by simp [agrees]⟩
  have live := run_sound (n := 32) allrows 3003 tape _ start
  rw [exhausted] at live
  simpa using live
end OMA.VDW

namespace OMA.GreenCertificate
private def red : Nat := 0x30620d0
private def blue : Nat := (2^31-1) ^^^ red
private def coloring (i : Nat) : Bool := !(red.testBit i)
end OMA.GreenCertificate

open OMA.GreenCertificate in
theorem OMA.solution : type_of% @Green14.W_3_6 := by
  apply le_antisymm (Nat.sInf_le OMA.VDW.forced)
  apply Green14.W_ge_succ_of_not_mem 3 6 31 (by decide) (by decide) ⟨_,OMA.VDW.forced⟩
  intro h
  rcases h (certificateColoring 31 coloring) with hr | hb
  · apply no_monoAP_of_hasAP_eq_false (k := 3) (color := false) (mask := red)
      (by decide) (by decide +kernel) ?_ hr
    intro i _ hi
    simpa [coloring] using hi
  · apply no_monoAP_of_hasAP_eq_false (k := 6) (color := true) (mask := blue)
      (by decide) (by decide +kernel) ?_ hb
    intro i hi hc
    change (((2^_ - 1 : Nat) ^^^ red).testBit i) = true
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi] <;> first | simpa [coloring] using hc | assumption
