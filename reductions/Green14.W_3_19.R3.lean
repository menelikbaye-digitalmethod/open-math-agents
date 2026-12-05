import FormalConjectures.GreensOpenProblems.«14»
import Mathlib

/-!
# Two fewer residue exclusions for W(3,19)

For a colouring of 348 sites that avoids a red three-term progression and a blue
nineteen-term progression, the residue-8 hypothesis here has five exclusions.
Residues 12 and 16 can both be left unrestricted. Enumerating the four oriented
windows leaves nine supports up to inclusion and six up to reflection. The enlarged
physical board 69950 permits interior red residues 1, 2, 3, 4, 5, 8, 12 and 16.
The binary splits and forced red sites in this file rule it out.

The explicit Ahmed–Kullmann–Snevily lower witness and progression lemmas
come from the merged reduction in PR 2262. The four-window argument and packed
red-pair geometry adapt PR 112816 and desk note 362732. This file rules out
the enlarged board 69950 with 62,473 binary splits, forced choices and empty
rows in total. Each checkpoint stores the red sites and the excluded-site mask
of each open branch. Each 13-bit action identifies a physical site to split
or a 19-term arithmetic progression. The three smaller boards already covered
in PR 112816 form a finite subgoal with mask 25662. Mask 52286 is separate.
-/

-- uses note #362732
open Set Green14
open scoped Classical

namespace OMA.R_Green14_W_3_19_R3

/-- Residue 6 is absent in each length-348 word that avoids both progressions. -/
def H1 : Prop :=
  ∀ w : ℕ → Bool,
    (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=6

/-- Seven forbidden pairs of occupied residues in an avoiding 348-site word. -/
def H2 : Prop :=
  ∀ w : ℕ → Bool,
    (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    let occupied (k : ℕ) := ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=k
    ∀ x y : ℕ, occupied x → occupied y →
      ¬ ((x=8 ∧ y∈([9,11,13,14,15] : List ℕ)) ∨ (x=11 ∧ y∈([9,13] : List ℕ)))

/-- Each listed physical board excludes an avoiding colouring. -/
def H3 : Prop :=
  ∀ m ∈ ([1342,12350,25662,131390] : List ℕ), ∀ w : ℕ → Bool,
    w 0=true → w 348=true →
    (∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true) →
    (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true) → False

/-- The physical board with interior residue mask 52286 admits no avoiding colouring. -/
def H4 : Prop :=
  ∀ w : ℕ → Bool,
    w 0=true → w 348=true →
    (∀ x : ℕ, 0<x → x<348 → w x=true → (52286 : ℕ).testBit (x%19)=true) →
    (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true) → False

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
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨emb y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]; exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨emb y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]; exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a + i.val * d < N)
    (mono : ∀ (i : Fin k) (hi : a + i.val * d < N),
      c ⟨a + i.val * d + 1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val * d + 1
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
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨point i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a + 1, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [value]; omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)

private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val - 1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k - 1) * d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val * d.val) = col := by
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i * d := by
    change a + i * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k - 1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k - 1) * d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k - 1) * d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k - 1 by omega)
  refine ⟨⟨a - 1, by omega⟩, ⟨d, by omega⟩, hpos, by change a - 1 + (k - 1) * d < N; omega, ?_⟩
  intro i
  obtain ⟨x, hx, hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val * d) = col
  convert he using 2 <;> omega

private theorem lower_witness : 348 ∉ mixedMonoAPGuaranteeSet 3 19 := by
  let red : ℕ :=
    0x200041000204014c8000840020002400100202090001000840004ca00010002080811004004208440000810
  let blue : ℕ := (2 ^ 348 - 1) ^^^ red
  let q (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
  have hred_clear :
      ((List.range 173).all fun d0 =>
        ((red &&& (red >>> (d0 + 1))) &&& (red >>> (2 * (d0 + 1)))) == 0) = true := by
    decide
  have hblue_clear :
      ((List.range 19).all fun d0 =>
        let d := d0 + 1
        (blue &&& (blue >>> d) &&& (blue >>> (2 * d)) &&& (blue >>> (3 * d)) &&&
          (blue >>> (4 * d)) &&& (blue >>> (5 * d)) &&& (blue >>> (6 * d)) &&&
          (blue >>> (7 * d)) &&& (blue >>> (8 * d)) &&& (blue >>> (9 * d)) &&&
          (blue >>> (10 * d)) &&& (blue >>> (11 * d)) &&& (blue >>> (12 * d)) &&&
          (blue >>> (13 * d)) &&& (blue >>> (14 * d)) &&& (blue >>> (15 * d)) &&&
          (blue >>> (16 * d)) &&& (blue >>> (17 * d)) &&& (blue >>> (18 * d))) == 0) = true := by
    decide
  intro h
  rcases h (fun x => q (x.val - 1)) with hr | hb
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    have hd_lt : d.val - 1 < 173 := by omega
    have hz := List.all_eq_true.mp hred_clear (d.val - 1) (List.mem_range.mpr hd_lt)
    simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d.val by omega)] at hz
    have hbit (t : Fin 3) : red.testBit (t.val * d.val + a.val) = true := by
      have hct := hc t
      dsimp only [q] at hct
      rw [Nat.add_comm]
      by_cases htb : red.testBit (a.val + t.val * d.val)
      · exact htb
      · simp [htb] at hct
    have hall :
        (((red &&& (red >>> d.val)) &&& (red >>> (2 * d.val))).testBit a.val) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      exact ⟨⟨by simpa using hbit ⟨0, by decide⟩, by simpa using hbit ⟨1, by decide⟩⟩,
        by simpa using hbit ⟨2, by decide⟩⟩
    rw [hz, Nat.zero_testBit] at hall
    cases hall
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 19) q 1 hb
    have hd_lt : d.val - 1 < 19 := by omega
    have hz := List.all_eq_true.mp hblue_clear (d.val - 1) (List.mem_range.mpr hd_lt)
    simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d.val by omega)] at hz
    have hbit (t : Fin 19) : blue.testBit (t.val * d.val + a.val) = true := by
      have hct := hc t
      have hlt : a.val + t.val * d.val < 348 := by
        have := Nat.mul_le_mul_right d.val (show t.val ≤ 18 by omega)
        omega
      dsimp only [q] at hct
      have hrfalse : red.testBit (a.val + t.val * d.val) = false := by
        by_cases htb : red.testBit (a.val + t.val * d.val)
        · simp [htb] at hct
        · exact Bool.eq_false_iff.mpr htb
      rw [Nat.add_comm]
      dsimp only [blue]
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), hrfalse]
      rfl
    have hall :
        ((blue &&& (blue >>> d.val) &&& (blue >>> (2 * d.val)) &&& (blue >>> (3 * d.val)) &&&
          (blue >>> (4 * d.val)) &&& (blue >>> (5 * d.val)) &&& (blue >>> (6 * d.val)) &&&
          (blue >>> (7 * d.val)) &&& (blue >>> (8 * d.val)) &&& (blue >>> (9 * d.val)) &&&
          (blue >>> (10 * d.val)) &&& (blue >>> (11 * d.val)) &&& (blue >>> (12 * d.val)) &&&
          (blue >>> (13 * d.val)) &&& (blue >>> (14 * d.val)) &&& (blue >>> (15 * d.val)) &&&
          (blue >>> (16 * d.val)) &&& (blue >>> (17 * d.val)) &&&
          (blue >>> (18 * d.val))).testBit a.val) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simpa using hbit ⟨0, by decide⟩
      · simpa using hbit ⟨1, by decide⟩
      · simpa using hbit ⟨2, by decide⟩
      · simpa using hbit ⟨3, by decide⟩
      · simpa using hbit ⟨4, by decide⟩
      · simpa using hbit ⟨5, by decide⟩
      · simpa using hbit ⟨6, by decide⟩
      · simpa using hbit ⟨7, by decide⟩
      · simpa using hbit ⟨8, by decide⟩
      · simpa using hbit ⟨9, by decide⟩
      · simpa using hbit ⟨10, by decide⟩
      · simpa using hbit ⟨11, by decide⟩
      · simpa using hbit ⟨12, by decide⟩
      · simpa using hbit ⟨13, by decide⟩
      · simpa using hbit ⟨14, by decide⟩
      · simpa using hbit ⟨15, by decide⟩
      · simpa using hbit ⟨16, by decide⟩
      · simpa using hbit ⟨17, by decide⟩
      · simpa using hbit ⟨18, by decide⟩
    rw [hz, Nat.zero_testBit] at hall
    cases hall

private lemma idx_val (i : ℕ) (hi : i < 349) : (Fin.ofNat 349 i).val = i :=
  Nat.mod_eq_of_lt hi

/-- A translate of a shorter interval inherits both avoidance conditions. -/
theorem shift_window {N K s : ℕ} {r : ℕ → Bool} (bounds : s+K ≤ N)
    (no3 : ∀ a d : ℕ, 0 < d → a+2*d < N →
      ¬ (r a=true ∧ r (a+d)=true ∧ r (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0 < d → a+18*d < N →
      ∃ i : Fin 19, r (a+i.val*d)=true) :
    (∀ a d : ℕ, 0 < d → a+2*d < K →
      ¬ (r (s+a)=true ∧ r (s+(a+d))=true ∧ r (s+(a+2*d))=true)) ∧
    (∀ a d : ℕ, 0 < d → a+18*d < K →
      ∃ i : Fin 19, r (s+(a+i.val*d))=true) := by
  constructor
  · intro a d hd h
    simpa only [Nat.add_assoc] using no3 (s+a) d hd (by omega)
  · intro a d hd h
    simpa only [Nat.add_assoc] using hit19 (s+a) d hd (by omega)

/-- Reversing an interval preserves the two progression conditions. -/
theorem reverse_window {M : ℕ} {r : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0 < d → a+2*d < M+1 →
      ¬ (r a=true ∧ r (a+d)=true ∧ r (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0 < d → a+18*d < M+1 →
      ∃ i : Fin 19, r (a+i.val*d)=true) :
    (∀ a d : ℕ, 0 < d → a+2*d < M+1 →
      ¬ (r (M-a)=true ∧ r (M-(a+d))=true ∧ r (M-(a+2*d))=true)) ∧
    (∀ a d : ℕ, 0 < d → a+18*d < M+1 →
      ∃ i : Fin 19, r (M-(a+i.val*d))=true) := by
  constructor
  · intro a d hd bound h
    apply no3 (M-(a+2*d)) d hd (by omega)
    exact ⟨h.2.2,by simpa only [show M-(a+2*d)+d=M-(a+d) by omega] using h.2.1,
      by simpa only [show M-(a+2*d)+2*d=M-a by omega] using h.1⟩
  · intro a d hd bound
    obtain ⟨i,hi⟩ := hit19 (M-(a+18*d)) d hd (by omega)
    have il : i.val ≤ 18 := by omega
    have le := Nat.mul_le_mul_right d il
    refine ⟨⟨18-i.val,by omega⟩,?_⟩
    change r (M-(a+(18-i.val)*d))=true
    rw [Nat.sub_mul]
    rwa [show M-(a+(18*d-i.val*d))=M-(a+18*d)+i.val*d by omega]

/-- An interior colored position appears in all four oriented length-348
windows. The physical residue maps to k, 5-k, k-1, and 6-k modulo 19. -/
theorem four_hits {r : ℕ → Bool} {k : ℕ}
    (hit : ∃ a : ℕ, 0<a ∧ a<348 ∧ r a=true ∧ a%19=k) :
    (∃ a : ℕ, a<348 ∧ r a=true ∧ a%19=k) ∧
    (∃ a : ℕ, a<348 ∧ r (347-a)=true ∧ a%19=(24-k)%19) ∧
    (∃ a : ℕ, a<348 ∧ r (1+a)=true ∧ a%19=(18+k)%19) ∧
    (∃ a : ℕ, a<348 ∧ r (1+(347-a))=true ∧ a%19=(25-k)%19) := by
  obtain ⟨a,apos,alt,ha,rfl⟩ := hit
  refine ⟨⟨a,alt,ha,rfl⟩,⟨347-a,by omega,?_,by omega⟩,
    ⟨a-1,by omega,?_,by omega⟩,⟨348-a,by omega,?_,by omega⟩⟩
  · rwa [show 347-(347-a)=a by omega]
  · rwa [show 1+(a-1)=a by omega]
  · rwa [show 1+(347-(348-a))=a by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
/-- The ten optional residues have nine maximal compatible supports. -/
theorem enumerate_masks :
    let bad (x y : ℕ) := (x=8 ∧ y ∈ ([9,11,13,14,15] : List ℕ)) ∨
      (x=11 ∧ y ∈ ([9,13] : List ℕ))
    let masks : List ℕ := [1342,12350,25662,38974,52286,69950,131390,139838,163902]
    ∀ v : Fin 1024,
      (∀ i j : Fin 10, v.val.testBit i.val = true → v.val.testBit j.val = true →
        let x := i.val+8
        let y := j.val+8
        ¬bad x y ∧ ¬bad ((24-x)%19) ((24-y)%19) ∧
          ¬bad ((18+x)%19) ((18+y)%19) ∧ ¬bad ((25-x)%19) ((25-y)%19)) →
      ∃ k : Fin 9, ∀ i : Fin 10, v.val.testBit i.val = true →
        (masks.getD k.val 0).testBit (i.val+8) = true := by
  decide +kernel

/-- All masks contain the five residues which are unaffected by the pair tests. -/
theorem basic_mask_bits :
    ∀ (k : Fin 9) (i : Fin 6), 0 < i.val →
      (([1342,12350,25662,38974,52286,69950,131390,139838,163902] : List ℕ).getD k.val 0).testBit i.val = true := by
  decide +kernel

/-- The nine masks form six orbits under reversal of 0,…,348. -/
theorem mask_reflection :
    let all : List ℕ := [1342,12350,25662,38974,52286,69950,131390,139838,163902]
    let reps : List ℕ := [69950,1342,12350,25662,52286,131390]
    ∀ k : Fin 9, ∃ j : Fin 6,
      ((all.getD k.val 0) = (reps.getD j.val 0)) ∨
      (∀ x : Fin 19, (all.getD k.val 0).testBit x.val = (reps.getD j.val 0).testBit ((25-x.val)%19)) := by
  decide +kernel

/-- Pack the existential occupancy of each of the ten optional residues. -/
theorem mask_of_predicate (occupied : ℕ → Prop) :
    ∃ v : Fin 1024, ∀ i : Fin 10, v.val.testBit i.val = true ↔ occupied (i.val+8) := by
  classical
  let flags : List Bool := List.ofFn fun i : Fin 10 => decide (occupied (i.val+8))
  let bits := BitVec.ofBoolListLE flags
  have bound : bits.toNat < 1024 := by simpa [bits,flags] using bits.isLt
  refine ⟨⟨bits.toNat,bound⟩,?_⟩
  intro i
  change (BitVec.ofBoolListLE flags).getLsbD i.val = true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> simp [flags,List.getD_eq_getElem?_getD]

theorem interior_mask_cover {r : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 →
      ¬ (r a=true ∧ r (a+d)=true ∧ r (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, r (a+i.val*d)=true)
    (rules : ∀ w : ℕ → Bool,
      (∀ a d : ℕ, 0<d → a+2*d<348 → ¬ (w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
      (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ i : Fin 19, w (a+i.val*d)=true) →
      let hit (k : ℕ) := ∃ a : ℕ, a<348 ∧ w a=true ∧ a%19=k
      ¬hit 6 ∧ ∀ x y : ℕ, hit x → hit y →
        ¬ ((x=8 ∧ y∈([9,11,13,14,15] : List ℕ)) ∨
           (x=11 ∧ y∈([9,13] : List ℕ)))) :
    r 0=true ∧ r 348=true ∧
    (∀ k : Fin 6, 0<k.val → ∃ a : ℕ, 0<a ∧ a<348 ∧ r a=true ∧ a%19=k.val) ∧
    ∃ k : Fin 9, ∀ a : ℕ, 0<a → a<348 → r a=true →
      (([1342,12350,25662,38974,52286,69950,131390,139838,163902] : List ℕ).getD k.val 0).testBit (a%19)=true := by
  let H (w : ℕ → Bool) (k : ℕ) := ∃ a : ℕ, a<348 ∧ w a=true ∧ a%19=k
  let bad (x y : ℕ) := (x=8 ∧ y ∈ ([9,11,13,14,15] : List ℕ)) ∨
    (x=11 ∧ y ∈ ([9,13] : List ℕ))
  let rule (w : ℕ → Bool) := ¬H w 6 ∧ ∀ x y : ℕ, H w x → H w y → ¬bad x y
  have window (s : ℕ) (hs : s ≤ 1) :
      rule (fun a => r (s+a)) ∧ rule (fun a => r (s+(347-a))) := by
    obtain ⟨h3,h19⟩ := shift_window (K:=348) (s:=s) (by omega) no3 hit19
    have rev := reverse_window (M:=347) (r:=fun a => r (s+a)) h3 h19
    exact ⟨rules _ h3 h19,rules _ rev.1 rev.2⟩
  obtain ⟨f0,r0⟩ := window 0 (by decide)
  obtain ⟨f1,r1⟩ := window 1 (by decide)
  let occupied (k : ℕ) := ∃ a : ℕ, 0<a ∧ a<348 ∧ r a=true ∧ a%19=k
  have four {k : ℕ} (h : occupied k) :
      H (fun a => r (0+a)) k ∧ H (fun a => r (0+(347-a))) ((24-k)%19) ∧
      H (fun a => r (1+a)) ((18+k)%19) ∧ H (fun a => r (1+(347-a))) ((25-k)%19) := by
    simpa only [H,Nat.zero_add] using four_hits h
  have banned {k : ℕ} (h : occupied k) : k≠0 ∧ k≠6 ∧ k≠7 ∧ k≠18 := by
    have ⟨u,v,w,z⟩ := four h
    exact ⟨fun e => by subst k; exact r1.1 z,fun e => by subst k; exact f0.1 u,
      fun e => by subst k; exact f1.1 w,fun e => by subst k; exact r0.1 v⟩
  have first : r 0=true := by
    obtain ⟨i,red⟩ := hit19 0 19 (by decide) (by decide)
    by_cases z : i.val=0
    · simpa [z] using red
    · have o : occupied 0 := ⟨i.val*19,by omega,by omega,by simpa using red,by omega⟩
      exact ((banned o).1 rfl).elim
  have last : r 348=true := by
    obtain ⟨i,red⟩ := hit19 6 19 (by decide) (by decide)
    by_cases z : i.val=18
    · simpa [z] using red
    · have o : occupied 6 := ⟨6+i.val*19,by omega,by omega,red,by omega⟩
      exact ((banned o).2.1 rfl).elim
  refine ⟨first,last,?_,?_⟩
  · intro k pos
    obtain ⟨i,red⟩ := hit19 k.val 19 (by decide) (by omega)
    exact ⟨k.val+i.val*19,by omega,by omega,red,by omega⟩
  · obtain ⟨v,bits⟩ := mask_of_predicate occupied
    obtain ⟨k,hk⟩ := enumerate_masks v (by
      intro i j hi hj
      have ⟨a,b,c,d⟩ := four ((bits i).mp hi)
      have ⟨e,f,g,h⟩ := four ((bits j).mp hj)
      exact ⟨f0.2 _ _ a e,r0.2 _ _ b f,f1.2 _ _ c g,r1.2 _ _ d h⟩)
    refine ⟨k,?_⟩
    intro a ap al ar
    have o : occupied (a%19) := ⟨a,ap,al,ar,rfl⟩
    obtain ⟨n0,n6,n7,n18⟩ := banned (k:=a%19) o
    by_cases small : a%19 < 6
    · exact basic_mask_bits k ⟨a%19,small⟩ (Nat.pos_of_ne_zero n0)
    · let j : Fin 10 := ⟨a%19-8,by omega⟩
      have res : j.val+8=a%19 := by dsimp [j]; omega
      have e := hk j ((bits j).mpr (res ▸ o))
      rwa [res] at e

/-- Passing to a reflected word if necessary leaves six possible boards. -/
theorem six_boards {r : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(r a=true ∧ r (a+d)=true ∧ r (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, r (a+i.val*d)=true)
    (rules : ∀ w : ℕ → Bool,
      (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
      (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ i : Fin 19, w (a+i.val*d)=true) →
      let hit (k : ℕ) := ∃ a : ℕ, a<348 ∧ w a=true ∧ a%19=k
      ¬hit 6 ∧ ∀ x y : ℕ, hit x → hit y →
        ¬ ((x=8 ∧ y∈([9,11,13,14,15] : List ℕ)) ∨
           (x=11 ∧ y∈([9,13] : List ℕ)))) :
    ∃ (w : ℕ → Bool) (j : Fin 6),
      (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) ∧
      (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true) ∧
      w 0=true ∧ w 348=true ∧ ∀ a : ℕ, 0<a → a<348 → w a=true →
        (([69950,1342,12350,25662,52286,131390] : List ℕ).getD j.val 0).testBit (a%19)=true := by
  obtain ⟨first,last,_,k,cover⟩ := interior_mask_cover no3 hit19 rules
  obtain ⟨j,direct|reflected⟩ := mask_reflection k
  · exact ⟨r,j,no3,hit19,first,last,fun a ap al h => direct ▸ cover a ap al h⟩
  · have rev := reverse_window (M:=348) no3 hit19
    refine ⟨fun a => r (348-a),j,rev.1,rev.2,by simpa using last,by simpa using first,?_⟩
    intro a ap al h
    have red := cover (348-a) (by omega) (by omega) h
    let i : Fin 19 := ⟨(348-a)%19,Nat.mod_lt _ (by decide)⟩
    have eqn := reflected i
    change _ = (List.getD ([69950,1342,12350,25662,52286,131390] : List ℕ) j.val 0).testBit ((25-((348-a)%19))%19) at eqn
    rwa [← show (25-((348-a)%19))%19=a%19 by omega,←eqn]

theorem single_bit (x j : ℕ) : ((1 : ℕ) <<< x).testBit j = decide (x=j) := by
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]

/-- The bit mask contains exactly the in-range possible third points of a red pair,
with out-of-range high bits harmless. -/
theorem pair_excludes {red : ℕ → Prop}
    (no3 : ∀ a d : ℕ, 0<d → ¬ (red a ∧ red (a+d) ∧ red (a+2*d)))
    (i k j : ℕ) (hi : red i) (hk : red k) :
    let lo := min i k
    let up := max i k
    let bit := fun n : ℕ => (1 : ℕ) <<< n
    (if i=k then 0 else bit (2*up-lo) ||| (if up≤2*lo then bit (2*lo-up) else 0) |||
      (if (lo+up)%2=0 then bit ((lo+up)/2) else 0)).testBit j=true → ¬red j := by
  let lo := min i k
  let up := max i k
  have a : red lo := by rcases le_total i k with h|h <;> simp_all [lo]
  have b : red up := by rcases le_total i k with h|h <;> simp_all [up]
  by_cases eq : i=k
  · simp [eq]
  have lt : lo<up := by dsimp [lo,up]; omega
  change ((if i=k then 0 else ((1:ℕ) <<< (2*up-lo)) ||| (if up≤2*lo then 1 <<< (2*lo-up) else 0) |||
    (if (lo+up)%2=0 then 1 <<< ((lo+up)/2) else 0))).testBit j=true → ¬red j
  rw [if_neg eq]
  simp only [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  rintro ((e|e)|e) h
  · apply no3 lo (up-lo) (by omega)
    exact ⟨a,by rwa [show lo+(up-lo)=up by omega],by rwa [show lo+2*(up-lo)=j by omega]⟩
  · split at e <;> simp only [single_bit,decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true] at e
    apply no3 j (lo-j) (by omega)
    exact ⟨h,by rwa [show j+(lo-j)=lo by omega],by rwa [show j+2*(lo-j)=up by omega]⟩
  · split at e <;> simp only [single_bit,decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true] at e
    apply no3 lo (j-lo) (by omega)
    exact ⟨a,by rwa [show lo+(j-lo)=j by omega],by rwa [show lo+2*(j-lo)=up by omega]⟩

theorem midpoint_forbidden {red : ℕ → Prop}
    (none3 : ∀ a d : ℕ, 0<d → ¬(red a ∧ red (a+d) ∧ red (a+2*d)))
    {a b c : ℕ} (ha : red a) (hb : red b) (hc : red c) (different : a≠c)
    (equation : a+c=2*b) : False := by
  rcases lt_or_gt_of_ne different with forward|backward
  · apply none3 a (b-a) (by omega)
    exact ⟨ha,by rwa [show a+(b-a)=b by omega],by rwa [show a+2*(b-a)=c by omega]⟩
  · apply none3 c (b-c) (by omega)
    exact ⟨hc,by rwa [show c+(b-c)=b by omega],by rwa [show c+2*(b-c)=a by omega]⟩

/-- The reverse, doubled, even-halved and odd-halved masks permit all three
orientations of a new red pair to be removed with a fixed number of shifts. -/
theorem packed_ban {red : ℕ → Prop}
    (none3 : ∀ a d : ℕ, 0<d → ¬(red a ∧ red (a+d) ∧ red (a+2*d)))
    (M rev dbl evenHalf oddHalf : ℕ)
    (hRev : ∀ t : ℕ, rev.testBit t=true → t≤M ∧ red (M-t))
    (hDbl : ∀ t : ℕ, dbl.testBit t=true → ∃ k, t=2*k ∧ red k)
    (hEven : ∀ t : ℕ, evenHalf.testBit t=true → red (2*t))
    (hOdd : ∀ t : ℕ, oddHalf.testBit t=true → red (2*t+1))
    {i j : ℕ} (hi : red i) (diff : j≠i) :
    ((((rev <<< (2*i)) >>> M) ||| (dbl >>> i)) |||
      ((if i%2=0 then evenHalf else oddHalf) <<< ((i+1)/2))).testBit j=true → ¬red j := by
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rintro ((⟨ge,h⟩|h)|⟨ge,h⟩) hj
  · obtain ⟨bound,hk⟩ := hRev _ h
    exact midpoint_forbidden none3 hk hi hj (by omega) (by omega)
  · obtain ⟨k,eq,hk⟩ := hDbl _ h
    exact midpoint_forbidden none3 hi hk hj (by omega) (by omega)
  · split at h
    · have hk := hEven _ h
      exact midpoint_forbidden none3 hi hj hk (by omega) (by omega)
    · have hk := hOdd _ h
      exact midpoint_forbidden none3 hi hj hk (by omega) (by omega)

/-- A 19-AP fits in the low 349 bits precisely on the interval under consideration.
The finite geometric quotient supplies a packed mask for its offsets. -/
theorem packed_row_hit {red : ℕ → Prop}
    (hit : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, red (a+t.val*d))
    {a d blue : ℕ} (hblue : ∀ j : ℕ, blue.testBit j=true → ¬red j)
    (hd : 0<d) (bound : a+18*d<349) :
    let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
    ∃ j : ℕ, (row ^^^ (row &&& blue)).testBit j=true ∧ red j := by
  have offsets : ∀ (d : Fin 20) (t : Fin 19), 0<d.val →
      ((((1 <<< (19*d.val))-1)/((1 <<< d.val)-1)) : ℕ).testBit (t.val*d.val)=true := by decide +kernel
  obtain ⟨t,ht⟩ := hit a d hd bound
  refine ⟨a+t.val*d,?_,ht⟩
  have blueOff : blue.testBit (a+t.val*d)=false := by
    cases eq : blue.testBit (a+t.val*d) with
    | false => rfl
    | true => exact (hblue _ eq ht).elim
  have off := offsets ⟨d,by omega⟩ t hd
  simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,blueOff,off]

private theorem certificate_sound {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true)
    (first : w 0=true) (last : w 348=true) (m : ℕ)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true)
    (b0 : ℕ) (shape : ∀ k : Fin 349, b0.testBit k.val=true →
      k.val=174 ∨ (0<k.val ∧ k.val<348 ∧ m.testBit (k.val%19)=false))
    (cert :
      let bit (x : ℕ) := Nat.shiftLeft 1 x
      let full : ℕ := (1 <<< 349) - 1
      let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
        (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
         if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
         if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
      let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
        let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
          ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
        raw ^^^ (raw &&& bit i)
      let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
        ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
      let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
      let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
      let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          let poss := row ^^^ (row &&& s.2)
          if poss=0 then tail
          else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
          else s::tail
        else s::tail
      let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
        match stack with
        | [] => []
        | s::tail =>
          if token<7000 then forceRow s tail (token%349) (token/349)
          else paint s (token-7000) :: forbid s (token-7000) :: tail
      let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
        Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
          (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
      let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
        ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
      ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P (initial b0) →
      (∀ n c s, P s → P (run n c s)) → P []) : False := by
  let bit (x : ℕ) := Nat.shiftLeft 1 x
  let full : ℕ := (1 <<< 349) - 1
  let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
    (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
     if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
     if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
  let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
    let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
      ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
    raw ^^^ (raw &&& bit i)
  let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
    ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
  let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
  let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
  let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    if 0<d ∧ a+18*d<349 then
      let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
      let poss := row ^^^ (row &&& s.2)
      if poss=0 then tail
      else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
      else s::tail
    else s::tail
  let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
    match stack with
    | [] => []
    | s::tail =>
      if token<7000 then forceRow s tail (token%349) (token/349)
      else paint s (token-7000) :: forbid s (token-7000) :: tail
  let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
    Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
      (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
  let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
    ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
  let red (x : ℕ) := x<349 ∧ w x=true
  have red3 : ∀ x d : ℕ, 0<d → ¬(red x ∧ red (x+d) ∧ red (x+2*d)) := by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩

  let blueOK (b : ℕ) := ∀ j : ℕ, b.testBit j=true → ¬red j
  let planes (v : ℕ × ℕ × ℕ × ℕ) :=
    (∀ t : ℕ, v.1.testBit t=true → t≤348 ∧ red (348-t)) ∧
    (∀ t : ℕ, v.2.1.testBit t=true → ∃ k, t=2*k ∧ red k) ∧
    (∀ t : ℕ, v.2.2.1.testBit t=true → red (2*t)) ∧
    (∀ t : ℕ, v.2.2.2.testBit t=true → red (2*t+1))
  let good (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := planes s.1.1 ∧ blueOK s.2
  let alive (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) := ∃ s ∈ stack, good s
  have mergeOK {x y : ℕ} (hx : blueOK x) (hy : blueOK y) : blueOK (x ||| y) := by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have added (v k j : ℕ) : (v ||| bit k).testBit j=true ↔ v.testBit j=true ∨ k=j := by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have planted (v : ℕ × ℕ × ℕ × ℕ) (hv : planes v) (i : ℕ) (hi : red i) : planes (plant v i) := by
    have bound := hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (added _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (added _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev : i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (added _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [plant,if_neg ev] using ht)
    · intro t ht
      by_cases ev : i%2=0
      · exact hv.2.2.2 t (by simpa only [plant,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (added _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have excluded (v : ℕ × ℕ × ℕ × ℕ) (hv : planes v) (i : ℕ) (hi : red i) : blueOK (exclude v i) := by
    intro j hj
    simp only [exclude,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _ = _ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq : i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban red3 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have painted (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) (ok : good s) (hr : red x) : good (paint s x) := by
    refine ⟨planted s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| exclude s.1.1 x) &&& full).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact mergeOK ok.2 (excluded s.1.1 ok.1 x hr) j hj.1
  have forbidden (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) (ok : good s) (hr : ¬red x) : good (forbid s x) := by
    refine ⟨ok.1,mergeOK ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d : ℕ) (hd : 0<d) (bound : a+18*d<349) : ∃ t : Fin 19, red (a+t.val*d) := by
    obtain ⟨t,ht⟩ := hit19 a d hd bound
    have le := Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have forceOK (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) (live : alive (s::tail)) :
      alive (forceRow s tail a d) := by
    unfold forceRow
    split <;> rename_i bound
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩ := packed_row_hit hit ok.2 bound.1 bound.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,painted s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have nextAlive (s : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c : ℕ) (live : alive s) : alive (step s c) := by
    cases s with
    | nil => exact live
    | cons h tail =>
      by_cases row : c<7000
      · simpa only [step,if_pos row] using forceOK h tail (c%349) (c/349) live
      · simp only [step,if_neg row]
        obtain ⟨v,hv,ok⟩ := live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr : red (c-7000)
          · exact ⟨_,List.mem_cons_self,painted h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,forbidden h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have keep (n code : ℕ) (s : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h : alive s) : alive (run n code s) := by
    induction n generalizing code s with
    | zero => exact h
    | succ n ih =>
      exact ih _ _ (nextAlive _ _ h)
  have start : alive (initial b0) := by
    refine ⟨_,List.mem_cons_self,?_,?_⟩
    · apply planted _ _ 348 ⟨by decide,last⟩
      apply planted _ _ 0 ⟨by decide,first⟩
      simp [planes]
    · intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have empty := cert alive start keep
  simp [alive] at empty

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_1 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := (initial 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0)
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,42,107,118,136,138,164,183,198,212,240,348] 0x177771efec5dfdb7ffb177f61eeff5dfde7ffbd777edfeedddffa7ffb1777fdeffd5dfd9bbfb077f72feec4,snapshot [0,118,136,138,164,183,198,212,240,348] 0x177770efec5dfd97ffb177761eeff5ddda7ffb5777ecfeedddffa7ffb177f7cefec5dfd9bbbb077770eeec0,snapshot [0,118,136,164,183,198,212,240,348] 0x177770efec5dfd93ffb177761eeff5ddda7ffb5777e4feedddffe3ffb177778efec1ddd9bbbb077770eeec0,snapshot [0,118,164,183,198,212,240,348] 0x77770efec5dfd83ffb177761eeff1ddda7ffb4777e4feed5dff93ffb177768efec1ddd8bbbb077770eeec0,snapshot [0,118,164,183,198,240,348] 0x77770efec1dfd83ffb077761eeff1dddb7ffb4777e4feed1dff83ffb077768efec1ddd8bbbb077760eeec0,snapshot [0,118,164,183,240,348] 0x77770efec1dfd83bbb077761eefe1ddd87fff4777e4eeec1dff83ffb077760efec1ddd8bbbb077760eeec0,snapshot [0,118,164,183,348] 0x77770eeec1ddd83bbb077761effe1ddd87bfb077764eeec1dff83fbb077760eeec1ddd8bbbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,117,130,164,183,192,193,206,212,217,230,244,255,348] 0x4f7779eeecbddfa3fbbff776befffbffd8bbffcff7e7feffdffd9bbbf1ff7e5eefc3fdf83fbbe77764feef0,snapshot [0,117,130,164,183,192,193,206,244,348] 0x77771eeec3ddd83fbb7f7763effe3fdd9bbff4ff766fefc9dfd9bbbf0777e1eefc3ddf83fbb677760feec0,snapshot [0,117,130,164,183,192,206,244,348] 0x77771eeec3ddd83fbb5f7763effc3fdd8bbff27f764fefc1dfd93bbf0777e1eefc3ddf83fbb477760feec0,snapshot [0,130,164,183,192,206,244,348] 0x77771eeec3ddd83fbb577761effc3fdd83bff07f764fefc1dfd93bbf2777e1eefc3ddf83fbb077760feec0,snapshot [0,130,164,183,192,206,348] 0x77770eeec1ddd83fbb577761fffc3ddd83bff077764fefc1dfd93bbf0777e1eeec3ddf83fbb077760eeec0,snapshot [0,130,164,183,206,348] 0x77770eeec1ddd83fbb077761effc3ddd83bff177764fefc1dfd83bbf0777e1eeec3ddf83fbb077760eeec0,snapshot [0,130,164,183,348] 0x77770eeec1ddd83bbb077760eefc1ddd83fff077764eeec1dfd83bbb077761eeec3ddf83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x1ca9934477c2c24e08b04cae1fe20f06779bc4c4de0c51bcd5d63251e66bf030ce374d88b462d22e6471779c46a22c47145f45cc18842d89f671422606da38a314dd82422124b0638fc700b3e4410c31d75c5d6088496f391e8724247ee9b779bcf38f96ccb463050dd5cc0dfe6012edeeed3ae6ff0dd6fc43846011a287a0b461bfde75cf03746ff2775cda407bcb23b110437f0923899bfc8821c10dfb6d18ccaed375864037e1e724e28aceba4350c3706f72bbce9b10f211e9ba6deb0d0c3d01c10dfdcdb753bcfdda1ea2c1030c2209c7d760231dd327cf7695d63ae88c446f1d2de738b847f1d29b170e45a82cc0c3c716badbb0de1f1938313626f341890e134c1e437e92388ce50388c78c9c6e85b6e991110928316fd15ea3100d93d14e285c822086bf78688325a128932230d0e0a644b99bcb8f7ac190ae5a32266f399d64b77b30969efa2697b6ad01610360b9f2870a2c5139b0cca4a2650a78526f1b505c8393d763799c5498df19f83032b193cca46c1be0e15efd442a75f3a5ad028f250a2220ed88822f650d99b076c840dd4b355987608aec715219989411bb30d2045c8b047193830f5b1181bc4b905385a0c2c53a15e17ad8c30c0af208f88eec4f827410ab1386201c919998bc4e8215dfaeeed6f3c05ddcb2c96f4b061e96fca6c5c390f598bca069d010af0c78813621189928ee63603a5ef8380f32998dcd8464e31fb9e385ce826d558f28214385162898d826c232b193f19f7eb73c1b04d858d3be1dca9e244ca84050e1c9ee823605802c786c1be08e422d84d87989b15cc4b8e1eb4f9a0c9e151e90c826f2395c07dddf131e149b5de76ea1e8849c84841e0938f44524c1b38983bf0f4127388074b1880ccf7c1bcfde6f0677c5092438418a12107845b2c20b68310627a10088236052aaecb87d1f1df971023904410ce28046c1362df02c7932a75d3ac0b9433819b3cb136ceb11d23bd0d808ac59f4c690d778fc5b17c8b9c6c01ba36d312f753ba8afc41e0e2653037f9131354b007819c4f751c405042d477c04762355d0b7e3ba7de76f8a16c8885c50d812148ce50407a0e4e7137ad99a1402b7a1b06f838808bc26dc7c6394b7a58422d96826156592deb880f251b06f838a7c64df16e9b827c48e136f6b81fbfc
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,24,78,100,116,130,137,164,168,183,194,214,244,348] 0x77771fefc3ddd93bbf87776ceefd3dddb3fff0ff7f5eefffffd97bbf8f7f63fffd3ddfd7bff1f7760ffec0,snapshot [0,116,130,137,164,183,194,348] 0x77770eeec1ddd83bbf87776cfefd3ddd93fff0f77e5eefc9dfd87bbb077f63eeed3ddf87bbb177760eeec0,snapshot [0,130,137,164,183,194,348] 0x77770eeec1ddd83bbf877768eefc3ddd83fff0f77e5eefc1dfd87bbb177f63eeed3ddf83bbb177760eeec0,snapshot [0,130,164,183,194,348] 0x77770eeec1ddd83bbb877760eefc1ddd83fff0777e5eeec1dfda7bbb077f63eeec3ddf83bbb177760eeec0,snapshot [0,130,164,183,348] 0x77770eeec1ddd83bbb077760eefc1ddd83fff477764eeec1dfd83bbb077761eeec3ddf83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x179327561106c57c37a90e0773df0180468a37e3af9d283d0dea6eb187189e2571d81dc8b0074a25b9d744763b09933e316cdc2b24e2865f18e205b31d2b80fc18dd87133799be15b32cf994c62030e3880e941e56530d0f82edda44121c091ef472c417203ca1e0185079c5f41af110879c5f1bbc0d6ef8780098e16608813a07132e441e20c1be23a58880b9230a4416fe38109d70d726f165dbe55976fd387d1cb25b86151a07737041871bd53621c72db86fd1de25ba2db87dc18b9e927193ac8b83622d91642e698f22f2bc131e0f306643122d299d2de3751be0e1632c8c1a5c91180dcc44275e25b98046921eb63c9c3139070c2e0cd8637fb95dfa99dc83e1af0d75cc26c2c79df6f0ae396b4130691404622214593d1d6dc63a50d9374443c3ee0987a09a28dc45f472f833c40deb6f0f834de64e7a2c90e038e30e2de1690a07166273d6308b24440d81b50727580227c6e633123e3228e4e4d13a5eea117c8b21662220e9649c3a0c2f09d0db479026791103b81358dcc3923a49b171bb7c4a147b6b1e5926f20e0cefd561058e16a2c7b7c0da8393d7d9111bb0e15289c9a28be459704f834360dfa71026490608483820b1c5762940b92396f663363d6dc6c660b9b0be83462478e58bbb8c9c4046822f871c3a285242038548b624e4cd163d07443871520c07412241b568f9074441429374dc080e11c9db508b6122a89dbf48b6279936c7207a465937e87705029b13811bf547c3cc1368ef51ca65971477c5c76e207104748e045844d8963c8708494d7908031499a22db858b1e513ae521991c5de76f88b441e7644b1de66891aaee2e516106383306f5b8a53614e7a6ea65331b37e9104ebaa278e51270daab1e47a38da44e3de529ac204cbc7850e4d8544e7581d813bd3791ca8de9d60c2a4b7119dcf99835f84de12dc467c52e16719f7ea3b0132bc2a6bd1ca8dea8bb80fb95df138cceba4da3ac1e64468a66468f06d9d64b724e2de545c8e339908b04ca4c94eb9c9c39222c26489949dfbb967ef104f2c3733c29324477c794f988ec3d662f5adf0c780f35ee0270166bc4b49af12dcb661ba8de14049deda8513f1519d7c2edfa8cc53ae8f43cb08ed45ca274da8ec0476625264ae2f863c2ce03ad8cf2c23b5171d6144e651
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,99,126,130,138,157,164,183,191,192,210,230,248,278,348] 0x47f774eeed3ddde7fbf7ff774fffc3ffd9bfff67f77dfefd7dffb7bbfcff7e5effd3dffb7fff6777e5efed2,snapshot [0,99,126,130,138,164,183,192,210,230,348] 0x77770eeec1ddde3fbb5f7774effc3ddd8bfff4ff774feed7dff97bbf4f7765effc3dff93bff477764eeec0,snapshot [0,126,130,138,164,183,192,210,348] 0x77770eeec1dddc3fbb477770effc5ddd83fff47f774feed5dfd97bbf477761effc3dff93bfb477760eeec0,snapshot [0,126,130,164,183,210,348] 0x77770eeec1dddc3bbb077770effc1ddd83fff57f774feed1dfd97bbf477761efec3dff83bfb477760eeec0,snapshot [0,130,164,183,210,348] 0x77770eeec1dddc3bbb077760eefc1ddd83fff47f774eeed1dfd93bfb477761eeec3ddf83bfb077760eeec0,snapshot [0,130,164,183,348] 0x77770eeec1ddd83bbb077760eefc1ddd87fff477764eeec1dfd83bbb077761eeec3ddf83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x24e0ed2bb83a4e0bbc2b87c5fa64f12f99130a68356fcb831bd60f411f20e906a59f17e86c9be08f297ea14d0a48402db8bf438e1219c7c882f0d18547c4bf5bbc8351366149c409b12804bf45b40d38bea149080dfc71b967c88239b88554025fae17220a6c5bde799acae95b5da0f397ea1002474381c7c42ab2e5930c31bd5c00df9225442a9b50e4d1f0daa9bb389ef3d65cf0d4196f5988d33484015e965dbf218641e1e1ab2e64eef337c5c3ee0470a9b8eda939947703844584cf11f10bab352e4b1453e89b538a1bb061acd6845c1fcf0d08b0e12d0786bbf2191b82188c9d023eb8237e47140e0c1a476e2e52359c5377e47d1218881b9eb41de76f3f7da5bde09dcf06561c222c2678b8247c437a175918476658215f775bf359c96f6e724572648709096b41dd48c7c61bbed4e822c88fab391859704b7bbcfdfab3584426252648dcc974f1226a983468705d5a0ac66e862321bb88877e3c1323b0780374b663ca92dcf0c86f2eda175106333de7c1b593dbf3e1ff0c5428b41312b39c5904dd4381e54f0c3957ca215c9689cc38887810e04a2e0bf0ff862f2d7911d7891e17d7bcbc49636af1585a12f80ab413ca88dc9b906de18b23374ea01455acad3ae2206466fd1b62b39574a345136b53595e22c666b1911028053ae75422c08837e3c132510798f0c86f42e91f3797c41e170d0c6661e80dd0c15e1c4c9471a345672b19585a12de44b41264a38d1a389d52ab3a19ac8ef5b713566c4b41500ad050bbbcee1771e782622126d23de0ba89b1a4ad0787bba9af0a344975bf14e817b496824542bbe51efc888132966c60a1badfc70c786ab5345f21bde24f07268923c4405df42ba12f79dc19de6a75c6fc9bc30e1c9d6111c8235b79b7c045818506b56107453b9893848f362279bc486fc8d13b993744ca252e18f1337e8b6e1bf5ceceb1c2edf06f3e8fcb3e59726d4bbe1c5deb275c8b1c0864631c69564dc45ec22e0fecb0a3f57b1610dbc30e22c91115dc0d3bd1f8015ec44471237c0b6e45b193047638e9b113c1bb47733afa8d89a262fa4c32c0a0731b4d487aebf708b83ff197859c4ce3370d7774c9d1c70884f0c62026da339178b0858007ac5e458ce0041e18f023f1c94c9a3bd0cc2799883760dea4446f8385c1eb
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x625ef0f7c534e3342ca9381bf37a3a7d16d448fdf0ef83859c1e848225115475f23727cb7c0b5259517b9bd41e84f315f539c75d644128a95472648e13ccf671ca50e6f2f832490a3b86fd1543604efd219e4077a2d19bf5ba62fa17b06ad6f51da8661dcd31e6d58ddef1f777c00dfabd6c6142f86eb424042a36038bb26cfa08bd640470832906c8e01c303d1be1e1aef7f7695d245519189d0b4145e278e37a3605bd22f0e97c19df0701f7c46251c89de93eca066441d246661e43af88544621942740626634dd6ae927db7c3c0745eb220c025ed44a08577eaf03df9b86c4584db4c7b7a53ec8bde0cb200e2e1a7afc1d7dbd4dd6af11c99192f035c571009d1bed90b8dfcc9a737274320382e50027bd264f5708b1f70a4c7bd0604d4c74b921c5f6441804bdb0cc79c22506c1c4cdfaefcca004f7a4c9eaf7dae36866706786bbf2e1321c112833619923d89b8c8c3d593a08b647c1a19c5379fc26df9076213c9f4224220d6821e68fc2799129bf1df011d835ec6d3a4e28311cc7162b6f893c69ce3a807a2bf04dc1c147e1bd48aa39187a18db47d83c3cb5b8090a45e0cc93e8b41e266fd784cb411999d043a81d8df96f30e9463a2782428e8a63ae2033103a973c2e4b85f79e1d8a4eb2c6e789e63a49121e8c1e8e03ef377c1c192c80df86641afafc41e20d934d0f43c384401e85846ed28f4f1e24822a866d88e796b2d49ab0cc7101d28e8b5f8e131632bd1c08e266fcb77988e3d9a471610af83a29c9e0c01ba64636b0b986682c60b495f0336dde702388109e831225076c3b0134a79891fc1edf06f87835c48de70df06d86026d89d60ee621f2ff08746c91c946c0eb20bcb7a799915489871324e26f0dfec71992087d1b0b7a5846f313c249c63886416108f41776f5b768e205933dc4f2e7b71d223d05e4e2e1d223d05ddbb4deb6ee8bfcb26799b6f1e2421f26ca36164d09e6de163035a45822a8c41b682ee47a2c213e7bb4deb71437e49f9504087cbfdc08e0c70ba64cc4f58407ac939bbc86622d8768b7646c321059071150e1d2940ecafe1ef0fb8995da4350795c405fadfc0d91916b3e58417e965dc046ed626042ac77a5291f0b68310e162c606c13348353c811b0b6e6593224b208b6e1671b87683b05139d5242e4b7
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_2 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,42,107,118,136,138,164,183,198,212,240,348] 0x177771efec5dfdb7ffb177f61eeff5dfde7ffbd777edfeedddffa7ffb1777fdeffd5dfd9bbfb077f72feec4,snapshot [0,118,136,138,164,183,198,212,240,348] 0x177770efec5dfd97ffb177761eeff5ddda7ffb5777ecfeedddffa7ffb177f7cefec5dfd9bbbb077770eeec0,snapshot [0,118,136,164,183,198,212,240,348] 0x177770efec5dfd93ffb177761eeff5ddda7ffb5777e4feedddffe3ffb177778efec1ddd9bbbb077770eeec0,snapshot [0,118,164,183,198,212,240,348] 0x77770efec5dfd83ffb177761eeff1ddda7ffb4777e4feed5dff93ffb177768efec1ddd8bbbb077770eeec0,snapshot [0,118,164,183,198,240,348] 0x77770efec1dfd83ffb077761eeff1dddb7ffb4777e4feed1dff83ffb077768efec1ddd8bbbb077760eeec0,snapshot [0,118,164,183,240,348] 0x77770efec1dfd83bbb077761eefe1ddd87fff4777e4eeec1dff83ffb077760efec1ddd8bbbb077760eeec0,snapshot [0,118,164,183,348] 0x77770eeec1ddd83bbb077761effe1ddd87bfb077764eeec1dff83fbb077760eeec1ddd8bbbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,116,119,138,154,155,164,176,183,206,240,244,252,348] 0x77777effd3dff83fbf17776deeff7fdddfbffdf776ffeff3dfdbffff477ff0effd7dfdc7bbb677771eeed0,snapshot [0,98,116,119,154,164,183,240,244,348] 0x77775efed3dfd83bbb17776deefd5ddd97fff177764eefc1dfd9ffff477f60effd7ddd87bbb477760eeec0,snapshot [0,98,116,119,154,164,183,244,348] 0x77771eeed3ddd83bbb17776cefed5ddd97bfb177764eefc1dfd9ffff477f60eefd7ddd87bbb477760eeec0,snapshot [0,116,119,154,164,183,244,348] 0x77771eeed3ddd83bbb07776ceeed5ddd93bfb177764eefc1dfd9ffff477764eefc7ddd87bbb077760eeec0,snapshot [0,154,164,183,244,348] 0x77771eeed3ddd83bbb077768eeec5ddd93bfb077764eefc1dfd97fff577760eefc7ddd83bbb077760eeec0,snapshot [0,154,164,183,348] 0x77770eeed1ddd83bbb077768feec5ddd93bfb077764eefc1dfd93fbb477760eeec3ddd83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eefc5dfd93fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,138,164,183,192,206,214,231,250,251,268,348] 0x177771eeed3dddd7bbfe77f73ffff7dff9fbff677775eefcfdff9ffbf1f7fe7eefd7dfddbbbb077764eefe0,snapshot [0,118,164,183,192,214,231,250,348] 0x177770eeed1ddd87bbb677769ffff5dfd97bfb077764eeecbdff9ffbb177f63eeed5ddd8bbbb077764eeee0,snapshot [0,118,164,183,231,250,348] 0x177770eeec1ddd83bbb277761ffff1ddd97bfb177764eeec1dff8bfbb177762eeec5ddd8bbbb077760eeee0,snapshot [0,118,164,183,231,348] 0x177770eeec1ddd83bbb077765ffff1ddd87bfb077764eeec1dff8bfbb077762eeec1ddd8bbbb077760eeee0,snapshot [0,118,164,183,348] 0x77770eeec1ddd83bbb077761ffff9ddd87bfb077764eeec1dff83fbb077760eeec1ddd8bbbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eeec1dfd83fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x2fb1364c71c531c5076092064d0f43cb5e68638e1f70638a5c3f2e29d244629fd79a13a046e4dc4f9095cf2e5fe27b88ec43e8d813288ec9eef29e0d0dfa932a2727ba7d8477c26e1ac85d918af2528a2a8664b2a90b9d50e94b50513a8668fc7453aa18718f1c18e0f4c6ac10708afc70223e2c71513a865155c003b91400b8a44110f0d9145c8aadfa6f8b87cf8132698e4f2223b2ff17d995c79c26c88d04584d9e1ff0796a4b2a5c80e3c4484cd1b418711b04cd1c131c492045b38bac22648a2e301087c449c1ee1f474876c8f45bd22ab84dc183c10e3c4486021c13c9517c74b11da2ab84dc0878186b5b4821f2260d90c05c003010d8043223b2482870bb3bf8504a6f20e8b9011a5761421bd68fc33ad439c3f248116c8983643017003859be2a3d1d04e6423b30e52096825c9e09ace43b823b2e096f77eaf29e0d714ce968ab25f484f80ab2a30132006d9bf29003cf06861e50f217246863332f697677e6dab3866fd77c5c0730e12d06c88aab01a944dfa224a54efb47049e34552d98c746024fa17043cc5ee790b24d6a4b2aa3dc84d6f04903af1cdf810c8a1b9a7ab87fbf3df1270091e1dc3af27ab835c1ee1670f78981d424837698e236830126d61bccc424837f16f4b941c79c989208d08f29374ce5c00e295789ed731a1b01d2c92070c23b0bb85ed31a4ef8d828ee5a33861bf48ec467a3bef0f777c00dfaf22938075d45f0d80e82490de7f098bec8e426c8df294a9fd3dbb3f98ee90227424089efc357c0f0986d836810ebe0787dbf231d12409a33600ee278c6141ad5802bc1e52c8c70842790e01d86466fe385cc4924837091b8f296d43768e4fbb0831278dbf88dc45f6f8311c3360f39241c20f81794ef87835c401be0db0c0475039d087cbfc21d1b413dc7603ac10fa3609b25feb042c021982f86ed31c55f044c1ed087c35a2f88662c23799be2e0c70b97383325ce0cdb7a48e446c1364704e0c6ed1d16c111f87c8cc69655c08ba1977c97c46b244bc35c411f8b043e47799c3e7132e711c888246c1364705be07063768e8a1e40ec4d3a1995e8aec47953c62bc4e019b11555ec0f3ac6d105c2eb046e0381079c585a1a9ba8b6a2f7123c3ccb5239347e0ebc52528c93dd3e8b6a2f76f2f7e30a664f312d918c78
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,119,134,153,160,164,183,198,348] 0x77770feec5ddd83bbb177760eefd5ddda3ffb47f7fdfeed5ffdf3fff7f7768eeed7dddc3bbb977760eeec0,snapshot [0,98,134,160,164,183,198,348] 0x77770feec1ddd83bbb177760eefd5ddda3ffb4777e4feed7ffde3fff577768eeed1dddc3bbb077760eeec0,snapshot [0,134,160,164,183,198,348] 0x77770feec1ddd83bbb177760eefd1ddda3ffb4777e4feed5ffde3fff47776ceeed1ddd83bbb077760eeec0,snapshot [0,134,160,164,183,348] 0x77770feec1ddd83bbb177760eeed1ddd83fff477764feed1ffde3ffb477760eeed1ddd83bbb077760eeec0,snapshot [0,160,164,183,348] 0x77770feec1ddd83bbb077760eeec1ddd83ffb077764feed1dfde7ffb477760eeed1ddd83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eefc1dfd83fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x2e0869d380741e040735b7885c62791ef79bbf1ddd3d19c40c8964027e510486a3a5eee091f2261e50e0b7e2f4f3a5b768e8bbdf46c281ce96624792b88387dc35df9707b7bce0c6ed3ccd8c8c5259f36f164c7274ef97648f632b59f074565d1de1b00cac3d01d158f70bb770360393d7e37bdc443a2a1d50de47c10a8da06c0b2659f16c86383332ec97243a3bbae0f6f806665d92e4874463c31c3a08d0c8c6c4b38996d062074119991a4b541cdddc6f7992e47b0f42cfb7a5c082d911d86301d30e89c50b427081a4bc35e0474118f0c7379edda6de278cc245b41887020e821cdddc6f7b7cbbe28400791f02e266f51dcd91021544a97b695a5f610aefd49749e3e163e04e6e5f610aa78d39dc401b042f1740de62fb3d64994b6e50ca7f4f04333786adb993638e263cd785f53265d00e3a6bc5b444ff103811c6ee20bca513ec885b7131b859be210a8cc43d09e123e12fb7ca9fd3af3d5f8585f6b0427f77e5c19e0222f940e5fe1c917d86205a08e5a63d20c8f4c482bc0b182f642457e0745bde41b4d4abb9bbadb86ef1eae1e559117f8bedbcce0c57b2bb8deaaf6577244cdb87811cde97847b6d5eefe377bf5dca70b13c69ce8e5891de669c025f37aa1442f62c8163214447b3db9bf45d447bb9ec29b797c52ddc4d4a6515ecaee489b85c9c06d220c0b695d8afc08dc3b87630f207704b223fe1aa81d3f24e06572d49654741e1ef143729c2ce0cd7e05ec3a242420f2bd15d85780b48b18b2ae286e58620c7141e2c887055f85d04c789b271137e919c48a3a21c93ce0c99c5231257602c21bf98f429b899bcfe486e5b77064c31c0e4a1becf229e12f915688170f87988f8349e0bb12c5ecb521c16fcf8a05b42d071323cb1cb32618a0724f211c123909d87823db9366bb0588e16713377064c3140e4a397c358dda27c8f81e81c1704f775c04391ac89e1bbcce0f6f5b7f064c31c0e8896e1e53a517f965458e0dfa78d1a88aa64508794324906624331155c26df128646d8624df93ce38a8244121aec0c488e046a136c7209d324491f4b9232f6e9a730f1a74adf0ef88f3246e3bb18706c1bf179c369c9b88c945ef0af85c3a22481891c20dde1c90e438c82457969c986d8f8179a0e28c506247c0b26d760a082741370920717
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,12,50,62,65,78,96,111,134,136,141,164,183,195,198,240,286,348] 0x57f7f2effc1ffd93ffb57f7e6feed5fdfafffb5ff775feff3ffdcbffb5f7ffcffffbfdd9ffbf4ffff5eeed0,snapshot [0,12,50,62,96,136,164,183,195,198,240,286,348] 0x577770efec1dfd83ffb47f760feed5fddafbfb5f7774fefd3ffdc7ffb577f78effdbfdd93fbb477f70eeed0,snapshot [0,62,136,164,183,195,240,286,348] 0x177770efec1dfd83bbb07f760feec5fdd8fbff577764eefc3dfd83ffb477778efed3ddd83bbb477f60eeec0,snapshot [0,62,136,164,183,195,286,348] 0x77770eeec1ddd83bbb077760ffec5fdd8fbfb177764eefc3dfd83fbb477778eeed3ddd83bbb477f60eeec0,snapshot [0,136,164,183,195,286,348] 0x77770eeec1ddd83bbb077760feec5fdd8bbfb177764eefc3dfd83fbb477760eeed3dddc3bbb477760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eefc1dfd93fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xd186fce1048fdef6259104224264dd5491fbac6ea2c886308826d51c93728e081120e0b863be2e0f71209aa38245e238c3a277a25ba2206c1c131b617d9c21c1ae203cb53344d565aa73896fc521a1970596ac7625a70bb779b965008e0844822118e7099bd0dde26a8891e34382e1898f8c254aa0e070b8392b6a31f118f7987171c1089196ab6a2f917687042241109d2c459c26df15d4c969bf2de5f12096e4b411908918ecf08e09eef0eba9f92fb128967a611e09b2d591022110c92f939c4a2e1edcf2bbe1d2a5527d1bd1c19df9cc737e336239d087cbfc21d3090da06c089419987a0b9274b18c06bde4a4633918c3035e444391eeeb796f7d1b06f886c08bedeb7099936b7817941990d446b2ed4d4a100444deb08c497c4630e01769936b786ef6ee16a4b2a790987099a4c71c11c983d675d2653c84f04773e2241d16f0dde83a0ba96f0711dde70b04642314f52deb84dbe26f518737e4db84222d489121cd5912208bb4b7a1c10c70b64b7a39187483a27412ec87ac5dcf253a0f0e77dbbcfddd6f887042311160748e2f20b70432277e5c48e0f3820704dea18e16d8b64b262510e09c10dea2ed07483a2e081bf2251bd57364ebb821bd47734352133881bc72ed3c953765c93a0ef8b79fbba65a9c8d8da844231919dbbdbf54f1a73917c2202689e14ee374e231bccf8729d03861bf77e3c196f43778e2edea0d6a121b5461c84057c377574eb9eeef37c3bd6e0d170442a88158f074839a7412ed16ca1345da1b2281c462360e136e9993661c1b0375b7bd1e58400d80c38dc2deb1d8d67d0a225b97693ae1c90f5879c39bbf15916f783d62324f992dc6c09bb8406f5b85878225f1c98e2e1eb0e94268bb4b221851c90bed09a4ddc1d3775bd6e0270ab899be08331d28e227362e0be043cacb20ec2c99128870df017c8bb43601900c703a25b644a2220b6c3823a598706401d5e02707842a75039217b491e8944416f490e01d819070637e4dda1be2250bfc3430f28791bacb2210a9d2d3c7c2cdf2a2206c10962da1c9dbb4dbc64ba1c08fc1e55916f33831c2a5952c889121e56ed22090e06db0e4a170c38dd63a5a7a8692b2b5a9281ce244694f195e88c63b617708df85d1dd27608ec9c0908dd8714b859bb8df2b13c8e4dda
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x1b01d25128e08e130bc834684a584707b891bba0e9ef31b50745393874c3a232018f6e99bb43b41be0da1b783181b070a9c6cdda1be0c506c9c006448d1443245b1773da88aa45bdd317253ae44339d1c008d26f1df8887c6f95e871b709b811bde78688dd8a5736644aba85902f73930d16e6c5c990027d83b89e1de6f0d6e6cc4c4dcaba88d3bed7c0bc796a034917cb79cf051cb11dc802190e0899a212835f352e0c71046c023158c22fa3e3c40df2a78c6f83824f198711ec8d8e1570f53a09bb392079035ef34234c200e3e99e0d6f0015d4f8179a278c65e5c1386077379b1bf4f19bb8b442fddf6f0f77785c16d5c6fde53bbfde3b77835ef032e3910f7794847c0c800e74c6d2d141a88d3beddf8a1285f48be6ef2c21600b761b00df2650e0845f0d823e29e3e20709b750b501b022fb770b2b0df98720d8c89e0f57486143641be087f801bb9deb713165c47218e074cb6c5b252896b8e82a193af8854e96a1c46716b86d9c52e20b8206d836844470137bcb504440da06c8b00182acb964c469e0d6f4896e1c56dc1c7c6c0de66da2d40e2ee0839306fc98c2fd39d168f7791f1e206f8917c9e310a9dcd1b9c00deb2338ee675f30e2d41691c1e7c0887c43a36c1b45cbd1285b65972c99b541af46e21108c6b400ee234117c2c40d3867c60a9bb17e867c35c5a2de3f003779bd6e0d2d411105b65972c98e962153142d413c68441b01d2ccc024748d0857809c406f36f58e962151b26f7b8548ce27032b844861c5a82d2383dc3d59711a50941d318e16d8b64e361ef28fd95ec9d6f30d805f5c00e17433043a36c5a070137bcaec0d39c7c6c0de65972c99b68f2d26d8891c408e038412dc44871f3a52339e8a4691641c05b55c04e3b7079630b2e1b270037a5c48e1f6fc96a4dc2378a2f1b70cb526aa78d19c4b72ec8bc98da4b4a3eefd785c6e24dd9c5d19dc076f407ae8fa36046770677a46ec1b00bd83a25b25932c7b88147d244879d1108703808c405f05f61b4312c5e5bbadeb3ce0e2e1ebdf170126397554220e2a0cd33499308b04481eb1c57079bd0dde3090da111036038ba81d110360e099768e823600e88c609b7be26ea0d803a231ce297098b1042a0d1ada8bb47bf0e88c704583824c7868d4928d8266f0bb7e498f
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_3 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,116,119,138,154,155,164,176,183,206,240,244,252,348] 0x77777effd3dff83fbf17776deeff7fdddfbffdf776ffeff3dfdbffff477ff0effd7dfdc7bbb677771eeed0,snapshot [0,98,116,119,154,164,183,240,244,348] 0x77775efed3dfd83bbb17776deefd5ddd97fff177764eefc1dfd9ffff477f60effd7ddd87bbb477760eeec0,snapshot [0,98,116,119,154,164,183,244,348] 0x77771eeed3ddd83bbb17776cefed5ddd97bfb177764eefc1dfd9ffff477f60eefd7ddd87bbb477760eeec0,snapshot [0,116,119,154,164,183,244,348] 0x77771eeed3ddd83bbb07776ceeed5ddd93bfb177764eefc1dfd9ffff477764eefc7ddd87bbb077760eeec0,snapshot [0,154,164,183,244,348] 0x77771eeed3ddd83bbb077768eeec5ddd93bfb077764eefc1dfd97fff577760eefc7ddd83bbb077760eeec0,snapshot [0,154,164,183,348] 0x77770eeed1ddd83bbb077768feec5ddd93bfb077764eefc1dfd93fbb477760eeec3ddd83bbb077760eeec0,snapshot [0,164,183,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077764eefc5dfd93fbb477760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bbb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,164,192,202,268,348] 0x177770eeed1ddd83fbb47f760efec5ddd93bbf07ff64feed1ddd97bfb577761eeed1ddd93bbb077760eeec0,snapshot [0,141,164,192,202,348] 0x77770eeec1ddd83fbb57f760efec1ddd93bbf07ff64feed1ddd93bfb477761eeed1ddd83bbb077760eeec0,snapshot [0,164,192,202,348] 0x77770eeec1ddd83bbb477760efec1ddd93bbb077f64feed1ddf93bfb077761eeec1ddd83bbb077760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb177f64feed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,136,156,164,175,202,210,232,288,348] 0x177770eefd1ddde7bbb577773efec3dffdbfbf57fff7fefc3ffdebbfb577763efed5dddc7bbb177770eeec4,snapshot [0,134,156,164,202,232,348] 0x77770eefd1dddd3bbb577771efec1ddf83bbf477fe5fefc1ffd83bfb577761eeed5ddd83bbb077760eeec0,snapshot [0,156,164,202,232,348] 0x77770eefd1dddc3bbb077771efec1ddf83bbf477fe5eefc1ddd87bfb577761eeed5ddd83bbb077760eeec0,snapshot [0,156,164,202,348] 0x77770eefc1ddd83bbb077771efed1ddd83bbb077fe5eefc1ddd83bfb077760eeec5ddd83bbb077760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb077f64eeed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x1012341600a094683d1d1365e364df0a84054760f30715078f474ddf01f121bb0e3c6f784163a45760be90909ea5b332313c620b4f5705c7481d4e0cf09a1248dc46817b89b21ab17c0bd9600af85ca19807488e4265277c4052033b3f09a13ca518490be9388a093c1b8babbdc72e262390c9c7993b3b8b9c21c64e0c1704356f536583231f0245f44bc34cbd65e358b9d24921477386128aeadbdae0bef349844b665ca8d99601d421eb195eda20b1030ba93c67372f58d5f8111e58e599807a4b008e2a8249ba76fe09b7a03a922ae0cf09b837c66de771037e9c2244c223091b32438b980843e3682ff3c5833488239387253e631818f277ce2e3366de1d143ce336e046f4b83c1d33a50cdb8546281b98929655362b0417d96a05cc4316f588f6b5245917f8bec7270f38795104870235ef9466c9a80f29de898d3628dfb2759169cf2e39c903ceb1839d3d1d4205c70ee2c4f7bfc5bdf8eee77adc1e5a42cf85a8b08500cce2638b1858316ca0bc74510a8da03a7ba65a80bd9090602388c19b7adc3e508089195e1c24dd980b7bdbe2dde120506caf258c2c210c4b225a40cd83cede70cfc201ed6f298f8ad223cbbe5df16ec263886219b2d437701eb5009158db418622b6e9df028622fb0cd8e231bf7c0acf90c5be298e6fc66c4c890f5acf96a08d86ef70b866031e6fe2d203d69f3def218b899bcbe021e64c4048923e8e4848a2431c73841bbc62011d8e0b8a0a5112332c167c3208f88da048ccb059f22f84622211b613719193521b642f16308f6e157106639bd61900c783a7c26e02f10219836827996d86401d50e9a3609b30b61b4714167c4cd118131d1b10cc441123f83dbd259c869ce111ca18f074f7c44d53a2dcf0e4909018f482f7bedda58c2c207050ccdef71214038a04f522c8c7437c1108e09e9eb1847b3841bd023726c9334b6c31c5ce2e291b1c35e2470b98a44f00e98c7b84c75d8df06b56004dc47b1ce8e2f1cb0e9c6f9e1c4580db1d14b98f315a436ab799bd2de58ea0487890625ad21b50af8e2447c63949924e40c8373bbdfe154c737e33623710bc834e70c5830668b641d30e88c8063c9f30cfad416908f61c1712165d5d80cf9bb5680b50e1316d8b5d33a1b22d203aade82c622506d01d55930df9e1a74b
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,79,97,117,156,164,168,192,202,244,255,306,316,344,348] 0x47777ffefdbddd9ffbb5f7f77efff9ddd9bfbbc77ff5eefcbfddb7bff0f7f65ffff7fddb3bbb777765efec4,snapshot [0,117,156,164,192,202,244,255,306,348] 0x477779eefd1ddd9ffbb5f7773efef9ddd9bbbbc77fe5fefc3fdd93bff077765eefc5fdd83bbb477764eeec0,snapshot [0,156,164,192,202,244,255,306,348] 0x477779eefd1ddd97fbb5f7773efef9ddd93bbb477fe5eefc3fdd93bff277765eefc5fdd83bbb077764eeec0,snapshot [0,156,164,192,202,348] 0x77770eefc1ddd93bbb577771ffed1ddd93bbb077fe5eefc1ddd93bfb077761eeec5ddd83bbb077760eeec0,snapshot [0,156,164,202,348] 0x77770eefc1ddd93bbb077771efed1ddd83bbb177fe5eefc1ddd83bfb077760eeec5ddd83bbb077760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb077f64eeed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xd686ad65dba85d819b3801bcdafc0809412e3652899b38344fb6608cbc3a8a061db2819c20a58528b8b9c2079990ba851ea6a0952089d0526bb0e0070fb883c6ee31a418526e4833657e165c2fa9ab4cb06182fa0d7c249c5c4dde0462719869c42f7707b8015de5d871cb898c7117b0e4871d60899d06503185b20e9874464031e41b17b89d04d998f23d11b0392e1ab77b79c4be1732360404a2d5b34d5b7b5bb05d8719383058417b0e4871c63831441e164c32018f32313c69ce0ea706779cb2e57c6f6b8995e82ed0e183a25b6597278c5f4386de717b8b6cc71233882f85c62030e1d254128d01012c98e7a20d468278db68b1e468478638fc19e03f1137c0c711c90e18c7062064616d98e24671c316d8b6431c4f5323379dc3ee2651f5bd031e1d170b040c2021998781388c8a39d179ee6e8a92761d620be7041999e0c4a44a25b1ef963cb1be18f07543a6749199eee3873bcb2f7bc85926db13ac1d27826da75afa71039a32b2f3978d34e5ee12187503a2b26121a7d23845eb5933c863cb1cbe0bef6a3ca9f464def7b7963334f51cdc4164a242d91e99629f526eeeed6cfc13de7f06de8e9f54ef9d7494436950498e07457552bc0c5057c31e4e25cd3899c0016906e86311bfb9a1273855bdfe02987071c70018f17693d45b20e8ac9960dbda9911bc537789078343316a072310691e8de29bb30e6f837bc63812208fcb92343199bcf046e8ab0f207988ec45b62995f1ba632bdf16fd4bb3bf34fa938132e99011defb5e0dc4c30e1c126369902e2f0ff79c3141142c989b24c73d792351a04e8a3adcd537b31ede1f0999375de1bd8d0c6661e65adb7c49025eddf9b2018ac4670ea27a8b6458e1d412d9edcf2184912f8ec1bf3ded6fb787cb262352360c4061c1d10e4848b217528a3631203b084f709b899c18aef3c01b48b26e2270d6bbd31e6d209156a1c2cde6f01f761c782db16c86309ea1069b5896c8d039c117dbbc84c2ed0744640dde18f11f937a19a58f074c3a3bbcdf12cbb774b2658f0da441624a649dd02e5ef336da323165ce2e3cc991a69dc3e84923424063140ce091e39706225b719b84c5c10f026f5e66f310d5b2308ce314597700372dbda6f32cb964dbd270819b0f3334ee1f2341c6c66438f98144604be
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,136,138,164,168,187,202,212,348] 0x77770eeec5ddd97bbb177760effe1ddf87fbf1f7ffdeefd7fdfa7ffb177f74eefc1dfd9bbbb077770eeec0,snapshot [0,118,138,164,168,202,212,348] 0x77770eeec5ddd87bbb077760effe1ddd87bbf1f7f7deefd3ddf97ffb177764eefc1dfd8bbbb077770eeec0,snapshot [0,118,138,164,168,202,348] 0x77770eeec1ddd87bbb077760effe1ddd97bbf0f7f65eefd3ddf87ffb077764eefc1dfd8bbbb077760eeec0,snapshot [0,138,164,168,202,348] 0x77770eeec1ddd83bbb077760effc1ddd83bbf077f65eefd3ddd87ffb477760eefc1dfd83bbb077760eeec0,snapshot [0,164,168,202,348] 0x77770eeec1ddd83bbb077760effc1ddd83bbb077f65eefd1dddc7ffb077760eefc1ddd83bbb077760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb077f64feed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x10597143d073226111db7d3c0ba3c8e3cb829b94558819f03bc3df011a9b5caec6ef4c6b811c2c3ae8e28984f1a1192ce5962c8483ec1956ccb3979c21d49bbbb9de6f06e0f09f524807a1e5af46e1f375cbda3330f41cdc94485f12208ff80e9ea121ef2f7dbc05e1c9bd4b8e38a3a487a112e4c2e0cf05f79dbe299d36f23c21ab5972c9abe15e06de318c985c0859f4cee63e9f618fac3cb666ee233c71ee821ac233acf9e6708b22186b08cfc05e28373d14646a233bccd67dbf5de3bccd67c6207103168e94745799930a386181625079de8d73a59f706d8c7be0de7f10774c43d16606189841890f021798ea7454fb6f393526e618f87088bec4e36b9c04e4685ede3c85435b734de6acb964d49a3b8b27d67c1c222c1b9863e2d20d68c2c35a2d21666f1cdd81eb2f3a69cbb7bcdde61d1589c4684f06f3779fba64fb27848ce2f842f0780985ba663a9721bb45d9199ad4498485e63a91f08d445022216815e9bcfdf16f80e8a45822aacf965dc2ae166e9de0e1c250c91f08cf5f0af028661248dc5933ccde249e0e02f10779edbc2da1680614848233bccc99acd5304bcc5e0bbbadde7022bc062065906b43ca211b97f02143309e8492c991b84c2dd31640b182f2108f0ab882b983104d5b761bcc5b35d003cef477989720e8a46a233bcc45a48363899720e8af94848dce836dc0550c8b31e8cf056318c53883be0de7b1d58acf466ed6f498a244531418818f2b2e0d706b4c0262026116405f4bb098c06be0bc88117c316a3bc88182f6e9b779ba99b96ec3799c3edefacf8c40e203a546fe674dbc82f07810bcc752e413356ccb3e83c0be97613182e428658ea85e5975cfa95a9fd631b144c2a60926e87806fa228e0cdd043d61e7aee701778fba6dde70fb8115dc57a286565dbe0de18ccc6624dd5a0b1d77e24c22f68cbc666c75e1cad9967c5ed0f4330c5f09f531c36f37ea1e522c27404ba259661b2c565dbe53ac07809baa2d6ed6fc5e8c22833014087483a2a431e618eab2e631b83c3d61e524e706389906d1a4dcef87bc39e1f705f7b5c003140e88724e100ea28713be8fa4682131982f0d71b12da649c66e264d390dcde66d57112c115f85bc1930c51c005d01990c70cb167b1e81e90f3231389c04d67a066d96205f42f6
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xe3246f8b5c1eb246914090284a18f0cc03a6f026ed2742106c5a43811aebbc1c92d71078631b96a410ea0745207e1cc23e106dda4e870fc8acdda4e8423f79bbe222d87ade661cd58021896341ad2d7376b7f1bc7def3769b79bf241a110532e9906de217091a47b1850be835fbe90c4ac21b78870dde36f37e5bd24386f7f83dbe5e0c41891b85ee2ed2cb91b85f27b5879ce02aee17c281d3f238e1c31881e78caf5cc1931bbccbd63aa87c476a074f727e4c99c2ae16707b7a43365038e89b7862059716d98eac6359f0c61bf85c884f2178640b66de93dade68b17123b84387bbbc3939c4db78b3e4e40c837cbc1878908c84627712612ba864031c2db0e2870c2316f42ba8ee2f3411da4091ec4f76f42ba8ee3c40de7281c64031c2db70aae5e1d8503b7a37a4f8159f0c809847715038844984cbd3a496d86401d50e988c8e2fbd2e1570146401d5df4ef95b788403102cb8b6cf81e1f1d8cc41062792a132e747713a49c98dd820b0eaf05d3dccbd6271d7845062083133ca3e3bcde0d9c983a41d5105881997bbed65e9d15e8d0927086f7d3ec8dc2229108602cbd105efa5c21c1882f0c806385b68f4998048fbd2e1570f778fbf25972c99c1862023d8735b78c4f42511c9c4074a310074f779bcc240b880e946203a2874d0ddbe98de31a4984a274fb2c4c3d04c28e57105e8cf250e107054a24a20f408353c63510df976d4a3c07e0cc85f79a1ba4ddef33873be059f37683a231e10591d88ce1d118e51f08c61d1ddd6f80b115f05cc18808e44690e9f0637989bb6ef082c3a2dda638eee785dba61a8918c4226281c5188063074931013087455d2e2016cb7781d30e90c786305b223b1c9d3dc9e043e881b7e7bbc0e8988048a4ed4853cd1e529d031c2188c41c64de66f7de002064c8abb9088dd439b8c7863884a246ae813a132631c11a448838a3107193799bcfe133880e946203a2ad999362453100e28486e10e2070989ba246108882cc40e202e406bcb21060e0470f94329fd7101d28e8a4e811d88193eaa2731c119c714206121f190c403a4220a780e265ff105881b881c2698c06bde4aa271c31880417be02c80bea63131a6ef4c69064a275d0172035f060e326ea3811bed8df891892020b3a29cd93805d91a6b2788ecc8c
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_4 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,164,192,202,268,348] 0x177770eeed1ddd83fbb47f760efec5ddd93bbf07ff64feed1ddd97bfb577761eeed1ddd93bbb077760eeec0,snapshot [0,141,164,192,202,348] 0x77770eeec1ddd83fbb57f760efec1ddd93bbf07ff64feed1ddd93bfb477761eeed1ddd83bbb077760eeec0,snapshot [0,164,192,202,348] 0x77770eeec1ddd83bbb477760efec1ddd93bbb077f64feed1ddf93bfb077761eeec1ddd83bbb077760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb177f64feed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,103,115,117,138,164,176,187,193,195,255,348] 0x477770eeec1ddd8bbbba77f73eefcdffdeffff4f7feeeeefdfff8bbbb97f773ffee1ffd87fbbeff762eeed0,snapshot [0,103,138,164,193,195,255,348] 0x477770eeec1ddd8bbbb077771eeec9fdd83ffb4f7feeeeec1fdf8bbbba7f760eeee1ffd83bbb477762eeec0,snapshot [0,164,193,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb4f7f64eeec1dddcbbbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeec1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,54,60,84,116,130,135,149,164,173,192,202,282,348] 0x577771feec1ddd97bbf7777e2ffeddddddffbf277ff5feedfdffd7bff07ff73ffec5dff8fbbf5777f0feed0,snapshot [0,84,135,164,192,202,348] 0x77770feec1ddd83bbb677762ffec1ddd93bbf277f66feed3ddfd3bfb077761eeec5ddd83bbb477760eeed0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbb177f64feed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x3938cc83ce5a136cd77b7d309e625c1896101e55972c98e945f26da079f7bdc2ae028cd86641c930093cc3ce1e55d857e16b636f3a53840e3e8302e61d16e63bbfe15f1437d3bde784324ce8a727df970790e048f6de36a138831e99a2bb0b9132416026d4e8a1d10b1cd3b7049df41b46f99647450cd074c3a248d7991c477b58984f008091e83c8e0d709b7748366591d17855bbcdc31c9d0dc31e98d3c183921c162786ff79b22222b8b3037fbce83c20c96012037172ec16ccf0ddc01c4f7b534e44a87a2648386b047010b91c08624911035d3265d841810655d858010d43d0b2e0d6b30c70cb08afc4cd264cb262d70664b4c1ae661d7e1611bbc99212048ac450e0f6dc18f0a192e08cbd3787114dab13dbbdbba0f412348f6c4fdf9ccd264d33a0cc914136a441625cce83325ae23f074964cb1e221866c5d5bce63c6e0945a1d3451b30d214e205d80f584041e80e9a6ef889c39dd36ef16361ba0db1c20df21e823f31e18cdc1edd86f337c43a819591f1b789a964e3228e8a72710108cc4d2a2747a2cf943223b3bb080967ce20e20f1c8e953264d493751e9c178e216d543220a78928b692fc2ade62bd0b9072799a42db84cf8c7c0b270e74b00393c800bde46e789124138887d6498828e9472743507250fa4813ae8d65bfac933de1ea165ca27438706f810de818f0c603921c0790bc589bbc26defc2d8eba7274fa704e92e87124846f4e9462b2ffc8a8e8a49c8e51d7668eaf550ca7d139e745dfc0d6785722a3a49d153e9c1347a14f10d4c66993322a630a2c504f09b78fc3ddf8c27863c3185801bfcb98dda6de6ec37a4a279af4cd171239932f3ccd4a26157229d811e641f42426aa42ea5159f2cb9bb4c8c198277c477bcce177014f06a2785b4278f6e1cd6ed5d016343306ed36f10e0e0432f37eae814a58df1ef08d61c52ef968d61e5e3235ef0ee803a86592472e75bc7e44f1bb74dbdaba00ea1b79bf2aef2c98dfe870de970aa3c2dda41b36a1e1ac770e9978c41420250d8ed106070c0e911a19621d2440b14f777c07dfac178daab1e0e987ad376f060e6efc77bcc777102c993e89bbde9702f7c5c41dde47586d70b662d3ccd0d4dda59f42da12432018f074d3ec7606e1870b882da81013c359369fde05ef6b7c5c26
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,135,136,138,157,164,172,191,195,198,202,288,348] 0x177770eefc1dddc3bbb7777f0ffff5fddb7fbb77fff4feedffffa7ffb9f777deeeefdfd83bbf5777e1efec0,snapshot [0,138,164,195,198,202,348] 0x77770eeec1ddd83bbb077770efed1ddd83fbb577f74feed3ddf93ffb077769eeee5dfd83bbb477760eeec0,snapshot [0,164,202,348] 0x77770eeec1ddd83bbb077760efec1ddd83bbf177f64feed1ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb077f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x1068cc43d061c85e27110b65c12dc880b7e7be0627216ce8a3430f427d040461c106b84c4766fd2e2f05f7ea9c4b9d18703d07455a818704045b9e0bef79136202df9ef7f77149712e9e263c23de1d418a0e270bc228312d4121b21c30c60e270bc42d91590c471378f0d443d03862d70c6069a1b217d07a37a5be0de69bb45f05ae4daa17378fb94627216c63c4900f426d434e85c21acc91f027111da8e8c4b11e918e2188c50a09e31f0f77d3bdfddc70209484a126388084177422469d9ee84af55c4f0f8c38b505a4702ce9474598ba8613dce0d4fa1d791364a262f0dbf7d3c3fdf987243a461c4f31288ee27677a30734e749e6e1f18903a2b78e1570ac41705d4299ea4c382020e89d278889f43af322499a7712e09d74405c3fe09ef80e9220e915282637ecbd631a20870c20e237110a11685d8e947153e8357df9dcc9335bc3dd3b2f50de5eb4e43cf1e62ba0e150cd8bdc3861073274ce8cbd5d024193c689b1aa97fee5eb0086641e264b317df0702f8f1bdedd6525d412357107525d09e6131aaf066eac726596b2759173172e62cb7797c0bdf17021f03bf12ed16d960c9bb39c0cd8e5d72f5a82bb8e3e336e02ef490c41a71070d344044630f59cbb8167121ca891046e3b452c7016e8172f7061871b545aa4310bb83d75deddd71a935220239c3d4f7e7bde631b1dc6385b62ed1c908aac7c58d5ce90c485c0e691a5e0c1cddf06eeb7bc9b94855cf945a3ca5bc1ce0e5cf054c79c7c8d285c4254d588b07120f5eec380bbd2de3b2f510445083a0ee0476cc1af85782148b782d90c609c07671c31890c38b0617c07ad3be2fa105ee5b889bd2e3c2d20b643186ed6fe0b641d323d9c5c3a45ae18c46f471c386de96f805f45b40d5a173775c08dca52a59b0b060e6bc95c1861c7830734b5420d5a82c19e0219f0e911ca0f0b506ef0c703a3be0105918c61a391118273380e8c12700e3ccbdc17dcb7111e0c1cd18f21bb810f535831c443a4f2518e07ac8e4712277890c48e38e583322cb1031e18e6fe37d2dc7118bc37797bcfe0272348e4172231c1ac84d05f36d21246381d10f5acacbde20e58d8c74bc6f003990c793a1bcfe0ba743816c4edbfd2f99b06da6276f1f8a3bb8df16f9783d0606d4289d432c4b8311d30e7ab66
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,107,119,138,164,176,193,195,206,240,348] 0x77770efec3ddf8bbbf8f7771eefe1dffd7bff4f7f65eeef1fdd8bbbf0777f0efee1dfdc3bfbc77762eefd0,snapshot [0,107,119,138,164,193,195,206,348] 0x77770eeec3ddf83bbf8f7771eeec1dffd3bff4f7f75eeef1fdd8bbbf0777f0eeee1dfd83bfbc77762eefc0,snapshot [0,107,119,138,164,193,195,348] 0x77770eeec1ddd83bbb8f7771eeec1dfdd3fff4f7f64eeef1fdd8bbbb077770eeee1dfd83bfbc77762eeec0,snapshot [0,138,164,193,195,348] 0x77770eeec1ddd83bbb077771eeec1ddd83bfb4f7f64eeec1ddd8bbbb877760eeee1dfd83bbb477760eeec0,snapshot [0,164,193,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb4f7f64eeec1dddcbbbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeec1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x4fef02384c9e16dc0db06c13240c0a2d8e2630c41c127189fbd64464d886f91cadf911a035d326513dcf379dc187a217206d8351105a230ebe75058986190b66fe706eeed1187081be1720e271cadf97063801bed5bc0e08c387913c10d3441420225f3c846aa382e043d13863c1e3d213b06661e859e8d5468bc2d913c868b8a1e864b9c4d8f84811199809c7220be157011eb173a2e46fc9e0c1852e42bd60bc713de757febbee351a287a1c2e87d843c18cb6a2f917b97643d1bb97a2f0af78fc482ec8ccc5f257d0ce1b6c34ec4b2196e877c09cc3a292704162066459e18c246024e022ab83dc08b9e18090b6786309180a64bbcde09efb491a20b103066de04c564e670ba9345b5427a12637e1b657a1721e903911a68e3dc1b227e026f1c90271252a9e9192f317ded0b043747131aaefa619fbcdc4f86fd09e4fb277f0c664a84fe09ee9d6cee3566641950b6a09301213ce6c7131728701e067411aa8828339bbf22b213f7adbf171ae24e16f065de3bd78c043607a41720c044dd1b426ede1c20be15523a8ffc04df28d5616e57516f8d5664a7123930b077d3be5e2def36bf70b76fc8dfc40dc2ee2bf0b379fbe2e0cf06d17c894259d2143aa5f23c18e3ce7aa1959f2cb8be4af20e49cb9ebcf48def71066bcdb43892ba840473d39717cb8585b61980c838c8cc339eccd0be5bba44412858f220224e41f619149d792acf965cdda30a98713ed080df6ac9b85ccb164241f60cb497840312d65cb1e177067c902a192721d17859bde21ae272191bb8e16ef7d964745389b769b78c4d17eace5376c7159327bb7c03a81d14cd381147c85241d165cb2623b26b5323497389c7586302474244c85601bba8f2c72ce2e1bf37f9bd77a5be585e6e99b4831437fc75998671399a6f7b759bcddf1129d67c4692f5d25c6ae20e105bdb46fa49c5a42c60e8af335932c5f7c062b4fe884506e1ba4e9b8e56ceb3fa4bd2e04ac7139af20c68f90a423442016907139af6f8145aa1f0e4c8aa4074abe203e0448e3a89af7023759c3fe0df02c65631f399176cc22f338f2ac9a397bcd101418d938c8aa4bf015f18f8123911a4bce2026ed36f1690b188eb3ccd64dbe0e05874c3a471238422556b677a462efa7811be5e0ba2237e3c2a6ed2d218e2386
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x3af17acbc7bcd17c96d4b426021aa882b7cab5759fb2120cb8931bf8d804164dd658c19565c2333768d804148be1b20819e524412197001999c2dddda27c5f257d83fcc74bd66d20c30b7c5a64690e986b932433117eee578173176231b4830dba5afbd75d0ae34dddfef356be7410ce0be86d86123013130e2249c4d4a6510646fe0c39c3378632b0e696d20c0741dd3f0989024410d7277cebfc1e10317adb5264d1c8cceee74391de188d066232b1c8f1006feb7d3c31d8c464230e20d2e05f2a104fa38e7873c0be2fef1c97c2021a6978e3ac4be1b2080869a70c78716e4656de71b60891e1b33b1108d81bcfbf583eef845b61ac3c887a0663bcde02ef1c46222c1011328bc7bf12f5b26c99a2215be9e249d022c64df09993bc3e4fea7da3ac360399326e67038a116479639675f0ea072488245624e7100443c0846c0884f2e5a127b93377a5bf450c1e58443c413c1707b8171bd101178cbd7bede1f8cbc3d0c8450c27ba69f3253aa0cbc98e23011213360fa32b27408b13c1bede13718f12636c0e92bd435cc4e4f016d465e74a1108749e8ac4e7871e44f04af559687a05fa1e8dd2eed37c2e2a0ea0d8097c2244f03125e0cf0ddf6f0e50b65b511088c2baf0d33a80c9e146b3e18f8748b6ab2e4c96ee637906770b8af464fbc3e2f8cbce285b9191bc6872223065898086f836c110ae2886a2bd78f385ce83c26e1cef0f7d3bbb79688b036422164036ac6621e86d5a27db5ab654d6f02d3fa9f64d69d7d17bc1edf4b72d5de2e73820d8091b1f14faa7b8ea822425f3d687608d88e49d286c9c352802384e969e0e1370e4c0437c1b60885155c1e781b6e036436c3a5ef83811bedde6b899c1075f3010df0442f0d6270c7499479618feeed96231f18e87093edbd67a9966c86b1bc45b1235e889f6de6f06162631d110a7d89b69e13b18e08db4dc74da87af888782e0f287c97c9cc440f0c7808dc74fb3d68995bed8eb47251184763a8325f8a4f7f7b69d8d3ec9e13017013881be5e0398086f836c50c08c0ec64cd64d931d1183648de92f9b781eb3cb701787dc2a6328c603d075f3a58d8165a18121a89943d088c63bdceb830c9b4551e58b90dc298d22a8ebe7961499e25eff09141906042fa1eb7a24d80a601e8e007017881bb4
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_5 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,103,115,117,138,164,176,187,193,195,255,348] 0x477770eeec1ddd8bbbba77f73eefcdffdeffff4f7feeeeefdfff8bbbb97f773ffee1ffd87fbbeff762eeed0,snapshot [0,103,138,164,193,195,255,348] 0x477770eeec1ddd8bbbb077771eeec9fdd83ffb4f7feeeeec1fdf8bbbba7f760eeee1ffd83bbb477762eeec0,snapshot [0,164,193,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb4f7f64eeec1dddcbbbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeec1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,119,138,141,145,164,172,195,198,348] 0x177770eeec1dddc3fbb8777faeeef1fdf83ffb37ffe4feefbfddaffff6f77fbfefe7dfd87bfbd777f0eeec0,snapshot [0,119,138,145,164,172,195,198,348] 0x177770eeec1dddc3bbb877778eeed1fdd83ffb377f64feef9fdf87fff677778feee5dfd83bbbd77760eeec0,snapshot [0,138,145,164,172,195,198,348] 0x177770eeec1dddc3bbb077778eeed1ddd83ffb377f64feef9fdd87fffe77768feee5dfd83bbb477760eeec0,snapshot [0,145,164,172,195,198,348] 0x177770eeec1dddc3bbb077768eeed1ddd83bfb377f64feef1fddc3fff477768feec1ddd83bbb477760eeec0,snapshot [0,145,164,195,198,348] 0x77770eeec1dddc3bbb077768eeed1ddd83bfb377f65eeee1ddd83fff077768feec1ddd83bbb477760eeec0,snapshot [0,145,164,195,348] 0x77770eeec1dddc3bbb077760eeec1ddd83bff277f64eeee1ddd83bfb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,78,81,111,145,164,168,193,195,348] 0x77770eeff3dddc3bbb0777e4eeec1fdfb3bfb4f7fe5eefd3fdfebbff277763eefc3ddd87fbb4f77e0eeec0,snapshot [0,78,81,111,164,168,193,195,348] 0x77770eeff3ddd83bbb0777e4eeec1fdfa3bfb4f7f65eefd3fffebbff277761eefc1ddd87fbb4f77e0eeec0,snapshot [0,81,111,164,168,193,195,348] 0x77770eeee3ddd83bbb0777e0eeec1fdf83bfb4f7f65eefd3ddfebbfb277761eefc5ddd87fbb4777e0eeec0,snapshot [0,111,164,168,193,195,348] 0x77770eeec1ddd83bbb077760eeec1fdf83bfb4f7f65eefd3ddfcbbfb277760eefe1ddd87fbb4777e0eeec0,snapshot [0,164,168,193,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb4f7f65eefd1ddfcbbfb07f760eefc1ddd83bbb477760eeec0,snapshot [0,164,193,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb4f7f64feed1dddcbbfb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeec1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xdf49cdc39a5ee0eaefb4be41e64676f4b74dba984811090c4b221a6879cbdca183a50d34e2e9f5915136c72061283170237e51dc38bef48e8a3643094188bfd734ded6f3778fc0039707093eb09e6462c986c86122ff2d491305ae0e6efc83a5c268314c7039a3641b032c593e7411b02cfd62e9cf5ab8d9377e206df8f0a8c4061c6f53c1917888c18c07378581d258bb6a919d0909b16f4b83c8571918760c245fe0f30cacbdc32b0ea6fcb84d0623100e2899bc4c7131dc865e74123d2d7c47e23be1670783cc32b2f74188bfdc40de76fd18ee1870f23d5d0b95da5910d80bfc5fa70737e8bec2f647a23416e4ccc8e5a73d67e1813c1082c87a8b21b0212cbd64987873d5de06c5ae16f06379a3a462787811a0b72e09d76a94a20b62337996308b21b010c87225a3587926139f33824c704e8ec71f8dd926379cf575086fc78311bb24c1c7e8edc08e296f696a486e2fb700384cf5724c12346c05fe2fb6f497315e065ea2a8930ca20f2081899a49845537a846e234866077040dc359b070b18ea98e0ee1263809c574556fd16a4b2a25f0808ee6763119882d130a2d119936d40fbe0e1627e46209ee3c108289304be1051e08a024ec25f0828f042320f588293e573c0f5f01785947fe2411f038ab57e31b18f7cbc04e1541f91c08bc23f07ad8c671f24c26e98c61dc796efc5131c523b988096d486e9b170bb7a5c1e25f08186c836ce041dcdc10dea1b61881729bd26f30db13fa9f6640189097c7822899335eb220be1ab2f7891c1eb042c6070436ce2870128fc1e4392133497ca0746c70d46f8a1f503a36099bc2e8e91c91896a2731c471779caea1a286b03b87174e7f00384dc181b40d907593308f29c7cf0c4db1190dfdbfa36026d9e1849c244b97894b8985e7e33f0e50fa38f2f3882f857c6e5038e446623236f4977e0fe3a21c8091ee842572768eb2645c4862d178d5d5c4cde1ad7de0c32b24c6fcee745c93c3126379e6461cc89483c824e9ad4cc386bc138e91c7c3b87016da36a86aa5e324c19a0c995d84e21261601c50de717206182fa83657483b905e0f06f6b779c0010586fce02db46d56f978a5c2cdf96f593762024e9977c64706542d978c46e36825f0828404b2d57a96e4ef474122b213cc045e3dd2f0237e2602
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,31,138,157,164,173,187,195,198,212,240,244,287,325,348] 0x4f77f1efecdfffc7fbb1f777beeff7dffcfbfb3f7ffdfeed9ddfa7fbf9777eaeffe5dffcbbbb6777e2eeec8,snapshot [0,31,157,164,195,198,240,348] 0x77770efec1dfd83fbb077760eeef3ddd83bfb377f74eeed1ddfc3fbb97776aefec1dddc3bbb477760eeec0,snapshot [0,157,164,195,348] 0x77770eeec1ddd83bbb077760eeee1ddd83bff277f74eeec1ddd83bbb877760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeee1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x3d514ec9aa202263375076cb188fc3361430b18195a344405bf3e1737ec4047aaa4770acf22de73889c3139c77364e88d11a24c6185882f857c3566c70e7809c6343aa16cef43316e9a73841bc31df13ca5e3c64d1c7a86097c2021bff144466b6a45e880897cdf1e1ca7aa1168815cf931c469c2e1069934992234e0ba7c8ee423f3af13344684c9e05923c414df56eb98577e6dd32508818bce20b6e9968d1022022ef98808f61e74f71bf51022025afef1f82731d101082eea9bcb250880aea8e13df9bdad6a0ceb11fa34498dc0be1aeee4c4061c70437a9e8c3822509d153dc1cd2f7178c91ec63def6f81b85c5444c2230c410cc2efa7b9214de8101233934e45817d188098e4be28a05c83802245082860404224e1ff0d441a9c42f38818c409cee0bc7e23bd31c5ca18837e5c52df06f488b64551919c5cb8e73625b923cee7c0b3aa0770e4c9e0105928499a75e3aa27ba8fc7452e288344167822e28caf82fc2b4e20c40338331106ac60e27bdedf1701387ae133c13360bcecbd10508090b84356461ce0e221d1440a1d517a20ddf0f01c8f81cd3b19ce0b8eb5f3c11dcc9925b30e006fcee647239c1c48e11bc743791f162edd7de5f0b98c688239c7153817be5e0f6fd616d09e44a0d8064031c2db1769bb45faa3b1c7dea6cb270237eb74c72e1c888cc4142328f4bc0d67ecc3ddd7099111bda6fd189111036039717eb7a4a0718805d440472e277ccd1986cb11b06f7b854c7718e16d8bb42371012231e64b227046f7911872e7b32d4219960838f989066dc0478306245e531c3976f837a4cbd441707891e8aa1aa9cd96a4b2a2f71d284048aa19b2dab7a4b3f3b9a7b8b8e5e3df932898ea89450c11b911088210570a88e431e18c36f1b50b3f1051c9ce942022fd2c3d5e49f61056f3f7986122ff28b08dc3550ec525e16dc08e0c6fc66705da18c0d9040cc7523591f58c6c5a37f0761c1ab675abd25c8fa46b1d60cc0e9472730917f8442b5219916d03aa713df9709b810c5ade6f0616a45fe467136c7206123a28d904162068de709b85dbf28313cc8e825da3106fc86c8cb1e153138e821cd1b232c4834c9f83117b8b6c1d53a0ef783c81d84676f4b83c84c2ec8ccc65e1e42f70754e6471423507453edbf578d08c4461bc3
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,157,164,173,192,195,232,348] 0x477770eeec9dddc3bbb677760eeee3fdf9bbff277f74feecdddf97bff977761eeec1ddd83bbb677760eeec8,snapshot [0,157,164,173,195,348] 0x477770eeec1ddd83bbb077760eeee1ddf83bff377f74feec9ddf83bbb877760eeec1ddd83bbb477760eeec0,snapshot [0,157,164,195,348] 0x77770eeec1ddd83bbb077760eeee1ddd83bff277f76feec1ddd83bbb877760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeee1ddd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x5a8ad049ba37f5bca344bce1c52633cb44581c230132c98f9c13675ef877ac9f54f717b86643304fa1d28bf5bda84f41899647114d4325c974b2e64b9d2b85d324df10e919fa7833a56e996ee22131d1809c54b082d0098785c75479c180896e8b64555cf8790b0844c12dcc05c408de17da38ac4b909919d611c2edfa6f5b873062393adc96a45fe1d80eb0c0433123d91066487042da11ef775c2edf152b4e261e744c1d2899247d0e4879c3cbbf4aed52b77b44ba27b9364e9472763e70bb855bdee0c7014c246021989d28bf44b759f074d65ca1918a313cf074ad4460c60628206df96f7b85533b98fbd21918745638a170bfcdd46466fc8b41bd626392f9efea2d52693fe3f11dee1aef3385c36444c218866cdda59347e19accb25ca1e577e53381400798b8253b3af3db4f2b49d3c1b709b5c77e11916408d23d631d6ef3831c2be266f5a1bc9e33c1888515463a83620c8ea82c03a296d0ea874ade670b9c549ce0d1a8da3f1be0de73ca5e3c77e464b2c2116df510321d5ee29c4b970c344feb417906fa5e11bb4e02f14dbea2065a0a7bb82e75e5bba7d840dbf3e1e96403581b611bc779c40dda38896406fc5c80d7d76830217d7ad86b0656db80d718eb7bfbbcdeb27813888bd44fbc84442dfd59f8dfcea864d1c78df83926db23e85f463e32f59ff0e7857c055af979cbb6f6d13499551a24b7105881a3f01e7378911516ccb06eba206eab733e09ef7d3ec74a42bb2c1103c07e1ac1850de2060f297146624b70f0081b7e3c17dddcce8b907458ef06d90aecb03c8993488637e26aef0f7c0dd71036fcf7b5c1a425b6acdc4ceb6623c791a2f080db47f1e1508be1ea230bd64b7105a81896fc171034c718f2f296dc3c791788aa99c4241e52f1e4676fc89933601c722a8ee7c3d38897d88f90902da08360f088c18f074cf0647c1228751bbc24319918e387c6201228913859bce4e60e8848a20ddef6ec385c9ee3898c8063c1d323b11a874820d4f5278c631be00e89c9de0d31c18c6f7939c20d44c335a4081dc4f19c4139cb9f3bf1bb48c620ddf0efca6c5bd6e20701f84dc0064e88d18ebc39106882f1269ce65eb1d78264a14e7318d3c09c4105efc63f032310107009429e34e7705c4164a1e020770e2e8d126312638169ce
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x22b0c7086a2fd2dac78486a31cdd2eee37cbbcf8e50c783a65b2de6b768daa5c818a11588a0b48431216cb5c713dd621d4c1234da56ef1f7bdbe2e021891690cfb58c712311d07e470233969061c86622aabf05cc4252d41691bb065a93556a0b489b170f7808f8130e623a0cc48f4f551e89569c4182a7a9f02f2999671238268400db37016f1362e026e4b7c1c521a6928495620b63698916f0b5027012ac4fe399105be0596a23411fb7a095620b5a42e2a6c461c27d9e0b8a5c3de2823609b233698e4331630c7648531b596b362255eeff7c1c48e176f4b83dbe967598089744b75abacfd9d647ce0bf0b86c02024f088846d020ae021dbcec020a1012cfc96e5db6279c98bfc1dc1b00c9d6afbbfe059cf51643681b02720b4670c438314d0ae9c88458e749309c41016fb50721dc0ea0809894f0bdcc9dc897c2d72172324404c53de1a3243ca2024e797fb74bc18de7314c8ec1e52509260e7a20a101706ae7858d2bcbcc9388202627115a95389c220ac3c3845db25d12dce221ab195bd4cdd8f326de075145a9e1de6f0b84048c944f92fae74c8963ba1d58971f18e56fb6696395658ee9782e26545b0eb08f888143ab12e3e31ca3010df04ca2610cf8eb238ac4b52af193873bede1aacb964c31f43791f03a6b31198f02f80fb8e1b038e44a48e73b18e44ebc9f61068da1936b6e5970df1b8026112e88dc8f84cd511f0d785d32450fb6a136a71717d265833e2f6dde2c237adc3e3010df37bc4413a28df1bb4dbcdca7060ebc4c61050da3859c045931c305f25c54fa979c414202e0d6f8b85a8b21b427b9111c2a10592853ea74a1068da37c43600f0178d944c7545922513c088825d178c417c2a250a7f4ee69f51c78dfe0fa9ee4e21e0c417c3de2022fa0faf45427a781388dcb1182124bc65c72c687485f2f5710590e45ee5a1198ee9ec0fc137846f1e3ac75e7aba7bb7bfbb467e9498a3ae2a2f1a9559be91c1059714662b395989d14392b405846fa780fc852e28cc5672b313a2f1a99885e359cf05f777c48df132c0468773105a340c38e2652a9ecc7bc1d252af22b8909f4a3fade1c4c9c45a06f5b827bf4e0d12846d0360def074c3a2c7c0e49c9dbb4b2e6fd06159fbc2618a2cb8e8aceb5a0eeeb78fbda5a0a7d13cdbce
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_6 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,119,138,141,145,164,172,195,198,348] 0x177770eeec1dddc3fbb8777faeeef1fdf83ffb37ffe4feefbfddaffff6f77fbfefe7dfd87bfbd777f0eeec0,snapshot [0,119,138,145,164,172,195,198,348] 0x177770eeec1dddc3bbb877778eeed1fdd83ffb377f64feef9fdf87fff677778feee5dfd83bbbd77760eeec0,snapshot [0,138,145,164,172,195,198,348] 0x177770eeec1dddc3bbb077778eeed1ddd83ffb377f64feef9fdd87fffe77768feee5dfd83bbb477760eeec0,snapshot [0,145,164,172,195,198,348] 0x177770eeec1dddc3bbb077768eeed1ddd83bfb377f64feef1fddc3fff477768feec1ddd83bbb477760eeec0,snapshot [0,145,164,195,198,348] 0x77770eeec1dddc3bbb077768eeed1ddd83bfb377f65eeee1ddd83fff077768feec1ddd83bbb477760eeec0,snapshot [0,145,164,195,348] 0x77770eeec1dddc3bbb077760eeec1ddd83bff277f64eeee1ddd83bfb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,138,141,164,172,175,195,229,233,267,348] 0x17f772feec3fdd87fbb87f777eeed9fffd3ffb3fff64feefbffd8bbbf6fff6aeeee3dfda3bbbc77760eeec4,snapshot [0,138,141,164,172,175,195,233,267,348] 0x17f772eeec1fdd83fbb877776eeedbfffd3ffb37ff64feefbffd8bbbf67ff60eeee3dfda3bbbc77760eeec4,snapshot [0,138,141,164,172,175,195,267,348] 0x17f770eeec1ddd83fbb077772eeef9fff93ffb37ff64feefbffd8bbbf477f60eeee3dfda3bbb477760eeec4,snapshot [0,141,164,175,195,348] 0x77770eeec1ddd83fbb077762eeec1ddd83bfb27ff64feeebffdc3bbb477f60eeec1ddd83bbb477760eeec4,snapshot [0,164,175,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff64eeeebfff83bbb077760eeec1ddd83bbb477760eeec4,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff6ceeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,73,138,145,154,164,176,195,211,348] 0x77770eeed1dddc3bbb1777f8eefc1ddfc3bff27ffefeefe1ddf97bff277772efeebdff83bbb477760eefd2,snapshot [0,138,145,154,164,195,211,348] 0x77770eeed1dddc3bbb177778eefc1ddd83bff27ffedeefe1ddd93bff277762eeeebfff83bbb477760eeec0,snapshot [0,145,164,195,348] 0x77770eeec1dddc3bbb077760eeec1ddd83bff277f64eeee1dddc3bfb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb277f64eeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x10336e03589bb2346ed0bd620b3a0f0177424b4255a7386ae2022341158ebec8863b12e9e1a75f2f5882cea14a52f5882d39c8bee1670af80a6ff1b012e9910b3f3b78884974360382706387bc0bdfc46e85fa745106a17063030ce041c4cebe7507041d81986cb11b60d91b8631818a1bfd65c9bb6532d98e94760e17706b862df56eba7f4ec0cc3658a1d63e219f7a43cc8b72f533ca93bd1c64c91c8a85140cdc78f8ee860fa9ee1d61d80c1a74a9a7cc9779bbdf18c0c503821c93899c11ecc3a227fbd156f43b4790f14b79932431d0df2bbcdbc22af0babf06681219d80e09362e136fcb873c18e03b79d0dea061a6ef0d65ab0583e8db06c8f026f3b1b562fc05b9e080962fbed4408d360fe5a37872c5f74af0e16dabccc122f95b3a16e37a7601010d34c0436c1b23c098dacb1a3f918e642f0e5b3f0e780bbbbb9e0d377bfbcf6443ca46c8f0d6f4384098e3641be3c351a04dd45f08c46c0a1b2741105205c18e13714945c4411b21809e5373a99270f9f0307d832b21117c84f17c8db04429f63a51d166484561b26fd385cb2de1c9d28442760de6f14d46ca061bf08846d8dea3c8f09a198dc271370ba3bd05e58422ab8309cea56c331728f667a28d906c15d217e8b505901ac5843703835c64df0f12380e44c11086b1e885b50ce0be45eef032208db06c86123013c1963c6fd220f098338f0e3898d90442b7a8e4ef8374c2e78f4910565c19cdc9eee4404da59929634b6a2f80cc8dfd428dd5832b75c73277a26ebc68dda4d5b04f0b786bbb930908846c91d69a5f0e774e71345b18098e271337fdcccc411c4de670b8e261c93c8cd8a649c26dd2ef6b826b2e5934710e263d61e94c9117c36c110acb53c29b58e546f4ede1c90e0a6d6e74f667a2f017854b3ea3ca7d8ede7601b41d293ecf0d424b1a58e291c45f0da37bfc17e02f0bb74c36c1880da0c2460299237686d1c2edef70137c4c753af9284e96b8a11b87503a65ee78f32f5f03c136f53708e6e20b10112e8968c887818c709124ab1ab882ce82cb92db0809388b355829d14405bdee09f0acbb4320250bd2039ab2218a36e379bbde3128e458ea4a17c0ef3b80fc2c24787543a63202ed2208943bde2dc86b90c47824e216b83a41d1a4b9158de25b24e226a18da714
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,54,62,116,149,156,164,173,187,195,214,348] 0x477770fefc1ddd83bbf0777f4feff5fdf97fff2f7ff5fefe9dffd7bfb67ffe4eefd5ddd8fbbf477fe0eefc0,snapshot [0,54,149,156,164,187,195,348] 0x77770fefc1ddd83bbf077770feec1fdd87bff2f7fe7fefe1dffc7bfb67f7e0eeec5ddd83bbb4777e0eeec0,snapshot [0,149,164,187,195,348] 0x77770eeec1ddd83bbb077760eeec1fdd87bfb2f7fe5feef1dffc7bbb07f7e0eeec1ddd83bbb477760eeec0,snapshot [0,164,187,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd87bfb2f7fe4eeee1fff83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff64eeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x6462cb964d1ba23d0748bb45b6e137014bf45f2a3b0c9de1c46e0ec482cb691c584f6f7f7e5bce8314d88bf45f66f30c9c6f84678e02c206c09952d022d85ec5fa2fb312e38a9e36f50db03b9bccdf9702379c5bd438880916c701636f06b7ac9ce0e01235690dd45bc6f813dc61c4e2080b7e7c1edfa17310e2f7f2e4178d420360ddc9c4d8e22212208d837e8c8810132c96a248d1b02ce63e3c074faa7ba39476010141f60ca5e3193b12c33870879087042fa176597471f751bcfe16a16c8ac3604dd9d823e373c1016f7d67e5e31016fc7856202df9a2a892048d6f487048c631c98d3c0f79c9ce70437ab799bf284841e116c5c82da18e8c241bf220f0f989f07d1109b54ec0713220ef3b769c40ded3821bd51bd59fb7099b036c58ca73b8815ec30152b56329c0e1622fb7c1c08df16fb78275d86de2d9989687044a19a09da3ac1ee23406d83603093230ede360e1717e9c5c3925843230404b2e5937068bdc5da63696d83aa1d21905748486360101278d39d1c53b7875779dbf2e136fd0c245fe43822537bd09e63aa250bf436c1b231b4b6c3200e90754bddc263af92ac628620380acb964cc6de09f06b7e9c668315d50dd823162f17ac9684ab1a8882d5d43181b608350901af0d61d14641c1ae039d7ce9636c1b21d144621d51993d6cc1307f3bf28db86bc1ae09b18d128da83a2923ce4e63a110cc686401d57adef7b84dc081bf08860fc7837b8ef3292e46b247f05e16dc18a4b923e16c894dd66e98b6c3202ed17c866cb3e597123c3b087019b2220be4f8150c998048cdfa7106fca90a4b41b03231b68b26dfa70bb7a4b2e3a08d81110b0843817e8e3ec9f4382130bf5476dd81cc88ec9e1658922774dc1825a2c185f05e7255882c912750e159cf4b1874518a4778bf44ab59f2cb9bd47451058d918eec8c0d5a6a10907452338c523bc5fa255ef33831c2ee001d4040c4b4255efc4e264761051cf5bf4de644470137b475039e92851103607b8b7e9b68cb550c1c9c96820239eb71c476a193d412e8956f320af4c62378cb123edcd1130e204356f7f80fc05dd87061b845eb1058d5c9684ab3a50d9117831459123385f42f21b21c0474820ddd86fca6c488c1680ed0628364e26701f801bdee1516d45f22f75b31d04e64357
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,97,130,135,138,149,164,175,192,195,232,348] 0x77774eeec1ddfebbbb6777f2eeec9ddd93bff67ffe7fefebdffb7bbf77f7e1eefe5dff8bbbb477760eeec4,snapshot [0,97,130,138,149,164,175,192,195,232,348] 0x77774eeec1ddfebbbb677770eeec9ddd93bff67ffe5fefebdfdbfbbf77f7e1eefe1dff83bbb477760eeec4,snapshot [0,130,138,149,164,175,192,195,232,348] 0x77774eeec1ddde3bbb677770eeec1ddd93bff27ffe5fefebdfdb7bbf57f7e3eefe1dff83bbb477760eeec4,snapshot [0,138,149,164,175,195,232,348] 0x77774eeec1ddde3bbb277770eeec1ddd93bff27ffe5eefebdfd97fbb5777e1eeee1dfd83bbb477760eeec4,snapshot [0,149,164,175,195,232,348] 0x77770eeec1ddde3bbb277760eeec1ddd83bff27ffe5eeeebdfdc7bbb5777e1eeec1ddd83bbb477760eeec4,snapshot [0,149,164,175,195,348] 0x77770eeec1ddd83bbb077760eeed1ddd83bfb27ffe5eeeebdfd87bbb0777e0eeec1ddd83bbb477760eeec4,snapshot [0,164,175,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff64eeeebffd83bbb077760eeec1ddd83bbb477760eeec4,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff6ceeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xdefdcb99614c08e9471779bbb93a5994509246822b26ee39706522b0c145f283722b167cec1bb9389ef7f7c3bda4f50e904429bb3a80d90e97be0df171037dbc072e287a03cc3332f6d774cb23c3794bc79910dcb63b2ddd6bfc3d42fad7d6ae9cc3aa1d2835e2f70cd32d6bb47861bf0db387bc08582a6ec8823641011808bfd1f8dd2eefc68a601831369d9f69a95b39e187222e4de1dd02e5e84c26e131c5dc382a55a86c44237e30942c59fa3dec4b418b87dc08afb13dc4a48344261f3b86bc4863a926138819f5a422f968019f4e232116807453c30db044373a4e9f023873c4862720c86d8360786b12d17c441b9d6f590b6f6623928ea162c88834abd777706967eef377c41e83142e51bd4e261b20d80e2e31038f8db3811c408ee8c78e4dc2c246b1b4b6c1d151d1930c40364222ef493890a51ef2824c383606276f788f48792f1b69ce4dbd6df02c9a3c331c1bf0df0462c9f504f0996ee2342639c4385db966591bb1377065438f0fe6c4da72f1adde14a8716590d81e90b795af978f8cfbb9e1f6f6b7e9c05df092f84045fe1b41de846e611263978d6ca4bedf9f0796aeb3f8e912408fcb0544facd77bef6b794dcf09aa89f2f198449aa5f659512f89abc1edf9dd4d3c77363af1d51919c2e65ab221e3c71158b978c64f8a123f22f513eb77707a27dbf77423d48f0c4d467f44fb6ad3e8b05df0f16f8bfbdf59ecce567e5e3e02f0af890b354e6177e3f060210122f560a85f799080897c3680e0870384dbb959eef7d10333959f977dbfa75e263a798375c26852c1a77bfc0599dac150be32330112f86d0c8c11b8700ebc1c58ef70693cc1ba101709b7beb3d4e61d5379bbf3ded284113e1e02dea3849953172f191585f284f193c7e06d82213aa6f377e6b5759fc77861a36c110a7a892075ee0f28f9388dcb47d1d7b85cdfd5bbef7dbfab17516284384cb0f26522f513e5e31109d50994b0fdf9acd59124c74f033a8bc7c05e1ff0f77e288810127a962eca263a928567e49859711fb11a1b24191c9f79c320393efca92ef5b84f312e0c48702468808e705f624691fa0bbc056f326789205f679c1dbdbfa4e81cabd6446e2442fb3310488490e0d714de2cb795a8f0d785bbcedeb6f7f8303300e907244047386d518706c09f5
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x3c307ac38bbb9e1ef1059b1c393c11d7d9121eb43ab2c56a279659ca914992df959894289f67967bc874863ef3239947963966057a99c4476c1eb23e074a901bde18f91cb79e8f4e16f18f872f0e23f274c3d6605df0f0606f81c57af2d448f8b3966c1d2e3ca2704e038403844fbdd82cc48f87232396f3f831c390e68709e1c9f64e998177c3c408f29158e6e7320f591f03a688142ec7d134cf4427d9d2ce641eb38936a7809c6358cef3c3a21c5386374db569ccdf0f0c5c4c36024687af7a5be2df2ad0441ab398349d0460a60d6e1a7c9f024a10dd166c66c320180ef1f7cbc05df09d7d626b315a0b71c8e41ba0db0c3460a853dde2c4c60a301de5ef87831498a3d31d493033211922a8bec74124c0d837b44c967508d03b8360106f0b93e51d211a0d8041a4c9de69d7cb4646a4dd1d30e70a1b3cb1324488b72790f14b85dc052fd17d91e860d50d9e58c051ee25f3d4cf2dc2a45b22a9e1a1c2b9e1234da630a233b1c58ac6d317911048acf06de66f39b50f444fa9e5b79bc2edf1287c468dd70cfa87140ecfde1c9325c1a4be1be13a1bebc3d8e5273c993c41df970637731d22fd1d3094249839c2710c4045f59727d48fac75631a7d4ea88aa2fb123466cc8c3095cbd380713df970638009ce3100d9041a7414e7efd115474b30e1d81beadd76579d2c9944be11b8df0e6e73245e4810c383641be07043808b6e0c714b82f32426c867cf2b1f125f70bb85a61c106adb962707d6e1c72a37bc41df170c59643202fb12348fcf3824c17e9964c978e4b16891e8824381cdc384c6325086e931a8382fd1720b461c28e4b168e3e498de1eef3831bd6e266f683841c038fb1d516430544412877c062511908c5164dfa6319c7d110498df91848bf4b004cf1d0784c9e338fc188bf43201b06ec37e8738597176a12c4634f1ef58bec48d90b898441a320b97a7a93c636c9b05cbdeb71e1e136f877e51d60d6916c614c8c2468c8385dc007080c7939c74b11808850911e17a2bc3937647217cbc89972cb0106cd81b7884a2318737811c41780eed37c248d31d0df04421ba8e546f5672b194ddad44ec0849234115a0bc30c59732e48831cb7ad32c88642301c8c7c5962f063d4bd2064e1c267f719f873c6edddbc0143877a8e2b12c882456
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_7 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,138,141,164,172,175,195,229,233,267,348] 0x17f772feec3fdd87fbb87f777eeed9fffd3ffb3fff64feefbffd8bbbf6fff6aeeee3dfda3bbbc77760eeec4,snapshot [0,138,141,164,172,175,195,233,267,348] 0x17f772eeec1fdd83fbb877776eeedbfffd3ffb37ff64feefbffd8bbbf67ff60eeee3dfda3bbbc77760eeec4,snapshot [0,138,141,164,172,175,195,267,348] 0x17f770eeec1ddd83fbb077772eeef9fff93ffb37ff64feefbffd8bbbf477f60eeee3dfda3bbb477760eeec4,snapshot [0,141,164,175,195,348] 0x77770eeec1ddd83fbb077762eeec1ddd83bfb27ff64feeebffdc3bbb477f60eeec1ddd83bbb477760eeec4,snapshot [0,164,175,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff64eeeebfff83bbb077760eeec1ddd83bbb477760eeec4,snapshot [0,164,195,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb27ff6ceeee1dfd83bbb077760eeec1ddd83bbb477760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,153,160,164,193,198,231,348] 0x877770feee5ddd83bbba77760eeff5dddb7bfb9f7feefeedddff8ffbf07776aeeed3ddd83bbb077760eeec0,snapshot [0,115,153,160,164,193,348] 0x77770feec5ddd83bbb877760eeeedddda7bfb8f7f6efeedddff8fbbb077760eeed3ddd83bbb077760eeec0,snapshot [0,115,160,164,193,348] 0x77770feec1ddd83bbb877760eeec5ddda7bfb877f6cfeedfdff8bbbb077760eeed1ddd83bbb077760eeec0,snapshot [0,115,164,193,348] 0x77770eeec1ddd83bbb877760eeec5ddda7bfb877f6ceefcddfd8bbbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,193,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f6ceeec9dfd8bbbb0f7760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba77f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,153,155,164,193,348] 0x77770eeec5ddd83bbb077760eeee9ddd83bfb8f7f6eeeee5ddd8bbbb277760eeec1ddd83bbb077760eeec0,snapshot [0,155,164,193,348] 0x77770eeec1ddd83bbb077760eeec9ddd83bfb877f66eeec3ddd8bbbb277760eeec1ddd83bbb077760eeec0,snapshot [0,164,193,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec9ddd8bbbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba77f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x994a7c90fb31b1030cac64fbbf46808dee78a32101423e0d69f4df49d0567aaf5186a7d0656323df6f04d1184db3a80d90e82206e15705f7e3bf3e0cbc14bce39d1c7b71cea074110588199169e32e0a20c6aa3513091d40b823333a0b1d532246b645b1790faaed37f91acdd9736a4c6f2cbd7be1e029cc8b92357df9f0209684a24f00d144043601059d41c1adf95139e0f830f90e02a29d1364ba3091d40bb27411ab880893032f3a097acbce39d1c79e0cea03603a0882ce261a70cd8ccc3d04984f19d06e6c5b28ee1c48e2675f2655297779be1df8f02379fc05e15a780e9434544a8d804048951939d2ce703824f1ad99106351ded0d5d8ecb355b72cf868a895309702f811c31dfc2254c0a1eb1a48d14e7a4a124c32f4e7a35739c6f977e68a744dbd150fa5eb24c082c6661e85a8b2f59b0b19441b79cbce3680f5eee77c420bdf2f0af80a8a744d9c98e24c71579437ae75bf26d38773778da999d88cb7965eb105f0ac6ae8a744dacf93dc76f30931d912a9ee3a547c4e4ccb50ee7020bf49b542e97046d074a4f74c7165a76f3091c9b811be2ddff0c7817bf1e0217143d01e61a18ccd8ea47a631e281f02f2967edcbd3dc4c9a4c1d7d0601af1068a1c3591c75750c810950a5dda710389099e2bb46f93ec9d33aff0f778e4987a29e185faaf53c11d7c49c52951b22fb1271e58e5f1010b6dcb182bc399fa2fdde6ef88c021e8df096d83aa8706319cdd6a26055a80834e6edaa2db08377c2c7563187ace6fbf4e189cf4e7105d2fd12343d67326fcb71d3c271f2fd1e5899247c1982174bedbd683487ad97ab41de6b6ac38a1be64bb16a90b5da7901c3192ec7c6da52168edc520f5a74e37459b6d5d216bb41eb63aaec916489431293253ecb1317c8c1590846b1869bb3753c41e156fcb7784c93af8cc03d64e8df922098c6b79312a8f834e3300f5d8218c7c41e0232f783dbe14fb2d44bfc5fa5a89848e6eb7946a1848e3e9d3df08d837e4cea1c89d7f83cf5e38b8749104c5a4fb08d1be27a8327274f86ab795a88c7c63a1c24f08df038bbbfaed07ac9930c91196f2cec620d0f5dcf98eac5ae0f71059124fb2ff07ad97bc39e022d488f847e0f5b2f56a285dde6eee780a76312911f93ec6051c7ad4619223359c9814b4230b
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,81,111,119,126,155,164,168,193,213,348] 0x277770eeecbddd83bbb8f77f0eeeebfdf87bfb8f7f67eeff3fffabbbb6f77fbeffc5ddd8ffbb8f7760eeec0,snapshot [0,111,155,164,168,193,213,348] 0x77770eeec1ddd83bbb877760eeee9fdf83bfb877f67eefd3ddf8bbfb2f776aeefc5ddd87fbb077760eeec0,snapshot [0,111,155,164,193,213,348] 0x77770eeec1ddd83bbb877760eeee9ddf83bfb877f66feed3ddf8bbbb2f776aeeec5ddd87bbb077760eeec0,snapshot [0,155,164,193,348] 0x77770eeec1ddd83bbb077760eeec9ddda3bfb877f66eeec3ddf8bbbb277760eeec1ddd83bbb077760eeec0,snapshot [0,164,193,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f64eeec9ddd8bbbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba77f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x2e28cad9888ce36b86b8ddc4444dd6e777c349a42f91126529ba3b98819e91b95df6ef5b80074123f0748656daa0d5c25839a4811b20d8040c49cded6f84e5cb2e593327c3a5be9500a820e825bd1959d043a8a084fa23406c0c696f40751411c1edf4ef3b7e88857a40cad73f3614fb1e9043e6271012bb45f4469e046fa53a0e361d609acea9bf8633129093133b24e08d0c2662b5cf989cb8a4422dea0d42ecf0665896e77d2f487ba9d78468613e0d715d3ae6273099714c4e61330127d96ce5b9de19e18ebcb9f2dcf0d7827be9de770026c2f1e2520cac64fc17dddf0b539062b17bb1787222341be9dcc40cf53253c8999624a71050755b8ec5e0e90c513c29a98533d4c8d41ade0d6ef37b5c54e1ab211e66b263973c1d67c3681b02dd8c2420a799f0637bdc395b388c8b5cc9b4f90828c5674123917683a448d59132037bdc534411d043a5c17e0f28053e7083835cc783a4cb14fc887c38a9f2309887c3a41c9103189c6c821f0e28c7f80fbe2ddda75cee64c21becc6cb543641033daa6c2627309efa772dc2d634929ebb507e45e226039a72e1031d7d97a3180e6a6e8e5dbd2e166fcb83c732240a261118b724f09e588b044c309ef0eead73aded706290509e7b51cbb809bc7e1f275f7acf533b1989ce6e202309871435a1d13a0b2f7810c8038a1bc4bb462710532f78084a759f28723969aa8df189c415c18dfc6f9509e1ae70b88dccaa602e18bca5e3cb3f0ee0761e8831e389b22b7c506bde7c23e6e6b2d32aa33471f89923492cc6f8c9d7869954b72b678def00385ac79119385dc1bc51de3984c4145fe4e998ae11eb577870b6c3c087d466ad9d6bf3620f01ccae9438f315ef8667731f4d4acb4e64b0522aacf4c56391dd29270b9831018617d8967c044fb28409021dc19b124383dba799dcc7c939bf498da1f53e462bde1f17f78e8bc24817f96549f23afa73c96636024e2cb50e3498a3d4d84e6532925992406c02fde1ef1037c520759aa7c89669cfe020cd9130af519b226167bba56fcacff7d2b052614c6e6cab3f706f0d78afc0b5afad5e4503917c6233dbfa1d210117e896c65111b9d788dc33610170793e8b3525f26d560a5a1193f0b78a6b3f4fa16e4656b2d582be3072232bdd2ef1d4209f459ff09b8afc13
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,80,138,149,164,175,187,192,193,206,213,221,348] 0x477770eeec5ddf93bff4ff7efeefe3fdfdfbffcf7fe7feffbddfbfbbf0fffe1fefc7dfd83bbb177764eeec4,snapshot [0,138,149,164,175,192,193,213,348] 0x77770eeec1ddd93bbb477769eeee1dfd9bbfbcf7fe6feffbddfbfbbb0f7761eefc5dfd83bbb077760eeec4,snapshot [0,138,164,175,192,193,213,348] 0x77770eeec1ddd93bbb477769eeee1ddd9bbfbcf7f66feefbfdfbbbbb0f7761eefc5dfd83bbb077760eeec4,snapshot [0,138,164,175,192,193,348] 0x77770eeec1ddd83bbb477761eeec1dddbbbfbcf7f64feefbddf9bbbb077761eefc1dfd83bbb077760eeec4,snapshot [0,164,193,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f6ceeec9ddd8bbbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba77f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x7a2087d6a7c35df6f0b4948498451a25d4104c211027b9152dcb2e3a75f8723330f431d4ebe74b2612c883b88aa246a82043fbf2e0c27d515262724687713aeb532e3b1685bfbc3660a2a9b97bcbde770e4dfa23045493093ae48de206fb435a1acb979c5c6661e8def6f356a421f25f2324c4eb53199f0b6ba431f313887d12e88523eb1d4e08f5810f93803a8b132e3875035ec5a0c46f0f752736110087d8ea8bcdf06f353ae61210fa2acc4e8a95a9ac6e69e85d585c19f826a082651934461bc3e1fef1f7d3c002d111a4c4e48d0ee074e8f474b3a0ef814029f3a549bf4e471bb84827113504d90ee0e0843e71730922a43101bf2fd07723f9c39e166ed0db21dc0ea1d0512f1bb5046eef79ca011b20d8091a9f3e200cc60fc1d30e9215ce2847c8e5b30d60cb2ede1ef694029d78491160c245fa10f86188ec8977ad92da64aa08e16f0983a89c41b227d5179be0de717e843ea08500ef4b7d3bf41b23cce13cb5330917f843f72f2fd236167cb761da6f786c9c2a7a31d2ce6e4b62538d81e9072e315989ce64c84901c726379bcde0c709a3ca1d33139d2d67c4c2253f0688e41d34f0929f80846323b07348fc1eb59591d83d631c0e9874863073224687af7bdbcb6e38734c56c89595efcb83ca014f9ad4d6573653880d90c564a718f971c3d69d750f9e0894e75f435129d0bdc00e165ce83d7bc7e05f0f96a6b2b7a792f8c4f1cb2ff17e9e069f64e79cb8c4f1cbe13129e3cacb262d2c896a48824381769e42b525953c38e96c80a54989c8b64fb460f0b3855bd6e0f176894fc1a41e119c62845b7a23c377c5bcbdfc6f9780edea30e22628eca013971262c115f864e12f84046027c63dd5e66f6646a074465ea01e32709b8a24a464522f03a28982526ee37c4de8455324c96c4a4de7228d12ec8950098ad9641af1016fa56ce7a40db06bcb5cb051ce989cb93c077a9bd22122b051728669b52202dfa96e77da754231a652e7acb2dd2f1449484982318760db547c8e3189cdfa5b90ec17149da2ee11a1bf466ce1be1ed2a77c2f3470da33f7d3b7f78f11c8b54a01a54d1f386ac696274728db483423911a463c1d54fe97686285932e49d048c7be00e951f49b61d859728077a462710317277bdba95971c50b92b1e64fb1a77b45c9
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x259f0ff7e2349460867dc3e77666c32f494e5efdf2efe1c3e3607b50d149381eb198874d3c24a763e6f6b7eaa014f9d2943a27132520cc43d01e7dfc52d26c4b673c13224f044cdde970fdc3f1c559fcd8637c23263e1d506c049c4e78bf48f8b17df070f591331c4379dc8ec64cdde94dcde251d28e2cd9786bc57df897be39647c0f5879840c49c44c31f37eaa014f9c20c3a674b3a0929c4044a4dfc705f855bcb4eb929c9855df8df432e11eb57645123d3ae8a944bb18c9674977872cf55eadf9dd4efc5e1c4da90d27f63e29f67b371213afbe559ff15ce4e4a4247a75ce964b63a58d807466394fea7d9111c0463bc7963971da266a7d9110360de970ab7e2a082ed8e9096c1d410fac5cece9fdde71d9c4ca7273821d7de688854ebb1d499b1f16eb1dccea063911888c1457c3d905c7c561e2243c170e7809bf1e0f70fcbdf73c2520d34bc647d44ba214e4e4a4247a75c2fa5db4ef92d869a2207ad978f85bbce59fac5ce4e4a41a6923d3afbcfde6880869a9bc252123c3a81d350427d21a6f34504136c3b034d10112d93cdc53e1fefd0c0474a451929069a48fde7a78043e8a91a6a28cc9a8ab8f8b2c26e7c53e1a8d3785bc00de3bc38c724b65b2acfd62e89fdf8f04c6c0202259929ce8220265ea20a94a2430e88e08e8234d1cc88ec46e3821016fd540274118e0c5069a5e7e1f6f893afc0b8e2a11074773a2f3a8053afbd22521944a0c9117c0acad6375d8847d7e1bac8aade1979c40423130e482e3e2dd63b99d4211f0837c0c23e106c9d11a43309e1c35e2bf123859c0b4f322a9e1e5c7101704f7e3c1e2ed0748bcfbda500a75cbce4692f1874c404b2e4d40c8cb8f21351588c8ee6f3425b0d83891bc3e05efc538836046812d945635125b0753899c083b3a1d4c245e72f192d86c1c48de71808bf45e72f192d86c1c40dfa705f7d2c9c3aa1d2843e6681d43d1048823f4852339ecc9d06592804a05c40e2a3224c4e3310f428078c9c2664522a565a1e89a912343a547a1126f39e1bbed500bd98448f0ddf4a28d12ef211c1089043e7544e81c9c3d0c8045b28044589d0b0423398cc5c8de770223dc1af4f023877dbc263231234a2a26127badb9eb4f444fb70d779bc3f4fb22ac666c9d313932843e4be46499189b6f5a
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_8 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,153,160,164,193,198,231,348] 0x877770feee5ddd83bbba77760eeff5dddb7bfb9f7feefeedddff8ffbf07776aeeed3ddd83bbb077760eeec0,snapshot [0,115,153,160,164,193,348] 0x77770feec5ddd83bbb877760eeeedddda7bfb8f7f6efeedddff8fbbb077760eeed3ddd83bbb077760eeec0,snapshot [0,115,160,164,193,348] 0x77770feec1ddd83bbb877760eeec5ddda7bfb877f6cfeedfdff8bbbb077760eeed1ddd83bbb077760eeec0,snapshot [0,115,164,193,348] 0x77770eeec1ddd83bbb877760eeec5ddda7bfb877f6ceefcddfd8bbbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,193,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfb877f6ceeec9dfd8bbbb0f7760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba77f64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,39,97,103,138,141,145,164,175,191,198,230,348] 0xf7770eeec1ddfe3fbb2777e8feed9ffdd3ffbf7ffe6fefdbfddbbfffcfff7cfefc5dffb3bbf477f60eefcc,snapshot [0,141,145,164,191,198,348] 0x77770eeec1dddc3fbb0777e8eeed1ddd83bfbb7ff64feed3fdde3ffb477768fefc1ddd83bbb077760eeec0,snapshot [0,164,191,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff64eeec3dfda3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfbafff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,42,81,100,111,126,138,155,157,164,187,192,198,213,225,348] 0x27f775eefc1ddf97bbff7f771eeff3ddfc7ffbaf7f77feed3fff97fbfff77ebeffc5dffd7ffb8ff7f2eefec,snapshot [0,111,155,157,164,187,198,348] 0x77770eeec1ddd83bbb07f760eeed1fdf87bfba77f77eeed3fff87fbb177768eeec1ddf87bbb07f770eeec0,snapshot [0,111,157,164,187,198,348] 0x77770eeec1ddd83bbb07f760eeed1ddf87bfba77f75eeecbfff87fbb177768eeec1ddf87bbb07f770eeec0,snapshot [0,111,164,187,198,348] 0x77770eeec1ddd83bbb07f760eeed1ddf87bfba77f74eeee3fff83fbb077768eeec1ddd87bbb07f770eeec0,snapshot [0,164,187,198,348] 0x77770eeec1ddd83bbb077760eeed1ddd87bfba77f74eeec3ddf83fbb07f768eeec1ddd83bbb077760eeec0,snapshot [0,164,187,348] 0x77770eeec1ddd83bbb077760eeec1ddd87bffa77f64eeec1ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x234b1e18964443a29ce0949c39df9efd4948dea708322665831c4e22738e70c76304ef7b858a0883327809aa5ee28713b54369ea4551293809c2bb9d70f89488aa26aa82386aa1b26a8808b5c4a4dfc3e0537a4a1247dcc50bc74a0ea9d146648400d797b8bb5be0e004711bb51f110126f4949be2e246fa778e8ef13f09d070422410113559109ee4f01d7470462030e12416f09bc27da3eb809c3e59aa7a9154202dfaa7120ce6da30ab168404b35dd351f4eba202df6f0aceba1c045512437bc7490ee12056a0336248477840430d57ab221e52b35b98984497c5ee794b2898ea202df6ef837e632759fd7883a2f294de080b7bec884fa379c404c88794c7207441a70ce2711ba6b52e28ef588aa38210147114209f4de39870404c88794f0ff7f0f6b66c1d78ea84d564427b93c11f878f0dec404b2a3af1d5097cc75248080b82fc3165ab2237e6cbd438481e3da3361992d00e264564ef9c4778ec668e36f8919a32b12c994446e796e28c71b7acf084e26fcb8ed5f759ec20d97a62530aa33c7a473625f080967a2372f1f017863c57dd370af89173a3b922a93dc75ebaa8f1d712a45e15b8ccebaf470e6d1f966a8bd8fc391566acb20e89d149205c1e02ef2f87321439b217c37ec6d7199d7784c749a52a3e99b03823af1d293dc9e065c8e0967ea06101178d3e907f833bc09b6232bde1ef1c3a51ed59aa27def2202defc6ed6a49c4deb70ad4203b01d11d50c38202def6fe167eb17185ac14b82b35248080a40e5ee2ed0cc863a3010e0477866dbd227f9c20b7b608deb32898eac763bb1c445faa108e26f1f80830b582970566a490e006fcf87bbf1e0f704dbda73a6e7d1e9ea6c9b198b6a0bde745393bc386622f62d06f58948498195a2f53ccf026d8979cbc6f6b8e2acfd3fa360259ad7ce247459098651e07bd64fecd84ea87125aff12167fc18e059d048fc5ef25988089663606d41d153ecc8aa4bbd5c356f034e26f5b831c0bde7efc50fa47e3a097bcbcfbe539d36c77b5c395930c50b40f5b1b21808bfd338103275d62e1e863aef3896dc1a0f38791e1d3388df28acbde4b6e131d60e92f030e8919ce264a419887a0930f203a28808c045fa596a73c414b3f5087098966b353af0e0846e2022f7f0798ea38a1188e084045ef
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,42,88,99,111,135,138,145,164,175,187,192,206,213,232,348] 0x7777deeed1fddf7bbf4ff76beffc3fdf9fbffef7ff5fefdbfdfb7bff7f77e5eefd7dff97bbb27ff6affec6,snapshot [0,42,88,111,135,138,164,187,192,206,213,348] 0x77771eeec1fdd97bbf47f763effc1fdf87bffa77f75feec3fff97bff2f77e1eefd5dff97bbb27f762ffec0,snapshot [0,42,88,111,138,164,187,192,206,213,348] 0x77771eeec1fdd97bbf47f761effc1fdf87bffa77f75feec3fdf9fbff2f77e1eefd5dff97bbb07f762ffec0,snapshot [0,42,111,138,164,187,192,206,213,348] 0x77770eeec1fdd97bbf47f761eefc1fdf87bffa77f65feec3fdf93bbf2f77e1effd5dfd97bbb07f762feec0,snapshot [0,42,138,164,187,192,206,213,348] 0x77770eeec1ddd97bbf477761eefc1fdd87bffa77f65feec3ddf93bbf2ff7e1eefc5dfd93bbb077762eeec0,snapshot [0,164,187,192,206,213,348] 0x77770eeec1ddd83bbb477761eeec1fdd87bffa77f64feec3ddfd3bbf0f77e1eeec5ddd83bbb077760eeec0,snapshot [0,164,187,192,206,348] 0x77770eeec1ddd83bbb477761eeec1fdda7bffa77f64feec3ddf93bbf0777e1eeec1ddd83bbb077760eeec0,snapshot [0,164,187,192,348] 0x77770eeec1ddd83bbb477760eeec1ddd87fffa77f64eeec1ddf93bbb077761eeec1ddd83bbb077760eeec0,snapshot [0,164,187,348] 0x77770eeec1ddd83bbb077760eeec1ddd87bffb77f64eeec1ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x675a7d53dd1f110170af7d3bdfdd80c506185a21dc22d940388edd46f1d8ccc4f23da7b93e69d044c11f88f6c4f2d528077b51fc0e9873463ce36500efc90943182d728077d3bc722dc7f1b50cc3393efe0404c9b4f726f5c6dbcedca6f8b85a76f1bb98454214be587b24c9b531d5162840bb67587b58724382f2178b4c7545875d5082798ebbc54de3ef7d4209f40e0a1c48e5bf343a9d9d379be9e16b3404045db18f875167e5ee199277cede1d1c4e1c9f7b573c790bc588c64570e4efcf7bf33998ea7d378e76f10127813887583ae9241388df1790bc2d38875d5086f1f7be48d101313d421bf3deb71237e3c26e0c12f869a1bf38bcc5d4309ee4549ce83b81bf199a68837e9c4df4c23e1065c7e1cc20cb668a9df9a7cd3ae7172e3cc5d4309ee3aa171ce6c1e8198bcd0b8edf54f06fa7872c752522ca96908aadfa6fcf79cc663939290931bf8442c199178b2244c5ce8c38b4850c27b8e5c4a1790dd01f02c75e006fc8c384a444c080b7c472724092938089f34ebada83ca38a5043841bf97330d193ed95c8bbaef07a04c2f163aeb77a3bdc2d12188fcc704d93120e2b87ea0863a9291bbcf2163a9241154c770f39c9f8595d2b979d9d8ebc1adde71338a4b785a827a8c384a42ec87996548aa2cf86fd0ea3437c0efc98ebc004f707a1155c18e1f31d4948b790dd115866c1e8393c7b51771c6790a8403ce75d7ac893b86bbd64e27063891bce5910cc8e4f1ed45dc7187442453bd093b891c35deb12937f1bdf7949234c38c762e487a03cc3332f6c2c60d2cb58e21ce09022022520edc5a6b058fc47109215d1180ac14ebcb79e1fefcb801c3d3008d145eeaf598bb2d54309ee63b1290e93c2be02a28c6ee4a40f4180780fbe12e287706568a33a4bd994028bd45527a9960df5646370c8e488ce20f0b8eba6203cc22ec404a1be1f6f7d3dc4a124c079d388f5e38411f16013283a2929115461c1c151fcbb41cd18f0c6295a8ab4550ed11f471242e87943b9bcbde770b1bd0c4de176fd3769c392d70735388711252079f7f02020e9874464031e5a0ace6bb02ea39c11a4404754ddfef877ac4a4786212c4d69ea4f18760e8a336782a738db48bb451971533c4d51958737752dd645e0bb9e788a3df0ef816829ce7a3ef5b801352
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,156,164,176,187,206,213,232,240,244,278,348] 0xf7771effd1fdfd3fbf5f7ffdeefc1fff87bffff7f65fefc1ddf97fbf1f77e9effd5ddd83bfb077760eeed0,snapshot [0,156,164,176,187,206,213,240,348] 0x77771effc1ddf83bbf4f7775eefd1fdd87bffff7f65fefc1ddf97bbf0f77e8efec5ddd83bbb077760eeed0,snapshot [0,156,164,187,213,240,348] 0x77771effc1ddf83bbb4f7770eeec1ddd87bffb77f75fefc1ddf87bbb0f7768efec5ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x1d819a21241ab2d00bd87b4633129140c5ec684e45482f8c9c4010ecd89bd4791e0d70211a04b6259a25c44063a44b88818e3c2e6fab1d53ae9c40d72c9a6c4e2663aefc498574338a1d28e8adea2ed2cb964d078431177c38a9d72e487988f875866c09a8a0030c7896fcf78fbe0deb2db9bd506265eb18dbd48aa45e18eae666f1638a78785dbe2de747e23bc1c52efa75eeaa62038096da0c5bc75972c99b6275839d3c493ae5c11a29c077e2c9e3768d14619328de1ef7eba21890c432316f2b414ebefcf7acf053aa2db96cc63a1bf4d34e26c9e63ac6fcf2a4d54671ef7891c3e83131d4e8ac8c4fb70bb79dbf2e16887780032051597e964cf3378942d89dc45b22c28ad410785b97be05e68cb0e247130bfd09a8352824ec044c515cc937a4e10def6f8b79c61210f3c489b81e71189804e9837e11022ed153c2c5ab871491a22011b88c8ebbbf158016314561e050df0e5e0a77210147786fdc2d5b72d98c747541bb8bba12473d799bc1d9fbc05500a75d6005cc247c27a0c4dda4fa8880e9875d24c079f7acc8c26e22edc26a194fb1d804413340db07a14327673e71d74ce9c488fc477b85bbccde728acf527958eb1d243c05c13aea3d879c45b0db4778440875df4f14cecfc763939731e0ec8cdf9efc785cceb45521ba0f106c3a506da124c4f59322d9118c8c10122d8e95bcedd84d79f23c048fc4778441c3e0f288099189f55971d28440b66dfc70691768a963b2cb4c1260183ea28c405bf54e8419439a6011016fe1b867603a607a0662dcf44b9c10b8a3f00f2a75c3d0b79992117d0e09d04f711598f1be2df4ef7cf06a184ebb3f78828a3a3b4248becc78e32701787f34f44287703c875824c2d486607386d41c9c6642460f3ef798968701d227116a3bf4de7427a12446322a275c3ca75d2fb079f7f1bbc39c1c7c6861e5990efb5e2cb511a2879d388b79df0ef3b7adbdf39c6fce13ca082f70754b6d0924386fa6e7888c50c072464e31f2f1c7684041c90e16f7f7789f34e84700d081bf78b2c005f4f0b0b18b998a641f5840bda3801942218bab761bbcde727437e65a017b1c9f7f0a0123d8be85e4c9b3b39a114029021774ca295a19b0ca0bb935416a0cdefd4dbdbcedda08d09d0cfda4132c53ea5c9b9e47f23e2cfd
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x2e3978e1069d038a0d346381d28335ceb78ea011010c503a61d11011d2c69a202e163768704cd82f3f0137bcf160df31b4e8234dde7efe37c44a725218706c09f33a5a75c6c021d4550760c39c1ede73898ee666450422d941021d500ade1402360e246f8119c4b625b8d8165c74139e8d8043bbce5a417b93d5c1ee263e04638a0825b70bb858db45972c9940221d1b071037e85b60eaaca9644dbc18a6fcb7bcb6a19b2261403bd239e9cb9654b2219811b83849d044c2230956b6a10f0cdb808a0143812277f1bd25958c748dc21e235a74137a4b738f979c913ba6595ef1f7b5c055972260db44b758da215896b2b2f1c20e0bfbf3df29140e4f08382fee993a09bd4181c448d431445b226096e88c2d7327d146c844daa38c404b2be1731d98cc9b51122caf809bc75009c103a67114de36f0631bcfdfc4768c1245b0e88734630a01df96f8a38c8bb438122690ab1b649b22a8f44ba6e3a28d10b49841ac7021269ee3b0271190076010f3d4c48a870b040917759c1edef28211c64dc45551d98f1c08deff0fd8a685d4429e0c440760244ee98c124ab5b1cc94ec1bcd84f282269ca1450341b469a20225b93a070534e455132787c8856d5f01f8a2b1be16ef3b831be9849c21e0c2a064f52d6e62e30b17ebe05bdbc0b644421db9e895ded33ac9744b744da2554a823b2598decea05f210f2c89657c1a71036a3830cb5462b2237d24b46f69c5c404dcf2f3a7e46647731bd880998837b4869d76451c31675970780bbdf5a9acadbda7176e7b18ce081d44daa1bc6465c75159c106f61d810f4d3c3803050df6f9779fbe9e05efd785cf2963ca1f4e74cbd4410d81f02c79df492acb681c039391fa92e88223f0be05ec3271b06f58ea04b3dfc371c9564b63a870b90e04ab6d4979c40c364ded1d05b8e9e34e712ac40d5dd6d4a3350fa75d39d170493887011988c5e67c3530927e539f0696de220f7c5bf839397c8956b2d59eefa45ee2326e3a20c957be5e05f061bda73a6e7cd866529f21036f7d19a360119322961e31d2f388c8612202237117e0d636010107605f27731c78d803b109178932c1637c35dd0ef1f79ea06119a78d636202defefa77ebc2bdf8f05ccf663728998e93dc7914e208086c0e086f50ec0759c2cb0457e0cd8257
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_9 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,39,97,103,138,141,145,164,175,191,198,230,348] 0xf7770eeec1ddfe3fbb2777e8feed9ffdd3ffbf7ffe6fefdbfddbbfffcfff7cfefc5dffb3bbf477f60eefcc,snapshot [0,141,145,164,191,198,348] 0x77770eeec1dddc3fbb0777e8eeed1ddd83bfbb7ff64feed3fdde3ffb477768fefc1ddd83bbb077760eeec0,snapshot [0,164,191,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff64eeec3dfda3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfbafff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,97,153,156,160,176,193,206,213,214,240,348] 0x1777f9fefc5dddabbbf5f7ff4eefe5ddd97bbfdfff67ffec9ffdd3fbf877ffdffed5ddd83bbb677760effd2,snapshot [0,84,153,160,176,214,348] 0x177760feec5ddd83bbb177770eefc1ddd83fbb97f764ffec1fddd3fbf077f71ffed1ddd83bbb477760eefd0,snapshot [0,84,153,176,214,348] 0x177760eeec5ddd83bbb177770eeec1ddd83bbb877764fffc1fddd3fbb077f71ffed1ddd83bbb477760eeed0,snapshot [0,153,176,214,348] 0x77760eeec5ddd83bbb077770eeec1ddd83bbb877764efec1dddc3fbb077f71fffd1ddd83bbb077760eeed0,snapshot [0,176,214,348] 0x77760eeec1ddd83bbb077770eeec1ddd83bbb877764efec3dddc3bbb077f60efed1ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec1ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,164,173,175,191,348] 0x477770eeec1ddd83bbb077760eeec1ddd83bfbb7ff65eefebdfda3bbb077760eeec1ddd83bbb077760eeec4,snapshot [0,164,173,191,348] 0x477770eeec1ddd83bbb077760eeec1ddd83bfba7ff6deefebdfda3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,191,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfba7ff66eeee3dfda3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfbafff64eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xe287090bbbcd19987ad6a6b2bdf6a7cd3a175623e582a13c1e565907af78e48d6e98914e185c919987a03cab5358da2ed1528b61c126d4b7a3018e9068d939bb9e172d8f873bcbdf6ef3b831c074e717688f8b2b4f56f0ce9674125392910e05fa39927b8e6485f6450e85633bcbe1c92603d089b44aad4d65689525d6f0c358c5a2fb0cc0a144fb8df325d8f8b6350fbd1290a4fb58c9c7e8edbdfe18ef696ec21e46c32277bc72323e12e9464f44df16f2f7cbc183a09293857bf863b2254e92c8923e0e094027856e387ad657c3ee03b36197a4a7252326d6a4b2a6fd326c43dbda85b4278661c1a7a2072443c47e786ef883d61e84e81c4c98c37e19921c044021e44aad4d6568a711a08916c623b11bf0c46021d467eb1d96c7c391104248f06332e136f2f7dbc182390c7472b1ed8e336c5182cd865e929c949c2be027014ec06022ff087843a5ee0f327d142023b50408d1c26df56f40e08ee224350422a54029f32db1d74f04f88e26417ce22cbd2526fe21061d33d522a7831c5fe1e979d97a4a425d0dec449c3ee0f41946567118489d81beadd730af098ec0202264b7d4c2bc2a4f197e83cc4ba3b98874e71c2e10332f494e4a4e02373e3da7824f9273c94847c437a8237c4b5339c0793816f0f4de8cac3cb091de1f01f85ab515a0a2ec9849f52e096f63f84b7328a15c3cbba95a9ac6d6109df0f2929096fbc3252081b85675d3ac3d6043c9f54548cc512edd30f2ad6d4309f5250a7a89842371c122ef857bdf7a33c0194cc7919887916a7c2ee16f01d15432710e930840cc752526fcd3aef3811b8c255e28703898cc98cc9c44e406af7ac4980f29d8066232f17b1680e4fbe2252171cb3e1c26eb9d821221c2e169ce37cbbf8e1886b43587132e287949485db1010709632738df2a75d6724a75008d9043a382119a8053e64ba1011290466382dfc1dcf83cdaa0d5929c6c021d3b9bd1b87c9ce1b01dcde8cc9be134758e3e4a710e8d80ee7c2e66c129c949c046de27cc63c31842e16837ac73d39c325cbfc3b02fd22638001e54609c4445823123e3224662f33e1aa8050ea5e7198b202e75c3edf111d83a29cf500a7cf7e5c18ddcf1077eadea6e11ce0e969ea25b9ce0bb44c9e161d40c3871f44c2804e71bd265ea2090de1d3
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,164,175,179,198,213,348] 0x77770eeec1ddd83bbb077768eeed1dff8bbfbefff64eefc3ffda3fbb0f7768eeec5ddd83bbb077760eeec4,snapshot [0,164,179,198,213,348] 0x77770eeec1ddd83bbb077760eeed1ddf8bbfbefff6ceefc1ffd83fbb0f7768eeec5ddd83bbb077760eeec0,snapshot [0,164,179,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bffefff64eeec1fdd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfbafffe4eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe038dbebcaaf539928ad9177314419288ea04723990c34b92605451a2149301e7199b2988e4cbd4ebef94ebfc05e03d2628f46010f3879491a4a2ddcb2009e04982408d14c025d925231dc8e41eb39c1816e74a0139d11c96801d2500a3077969d70f5f0177ca74538b920593a883a5551f53cc33682f471090258e4deb194e8a88339d6fcb7791ed4f91845c6675d2ed27e53e4dc7e1aa7103b02314669e08e93c05de5efc78085c119587983b8a010e89ce8e71be14429260e71be55af93348dc3200ee273ce9273adf8a74110a70c0e6a28e3db1c62522710e75bf4197c1988e4a0138887477cbbc73c12d7d38874939d6fc77c5bf558b8c753e646b4eba21638e4ab7adb1b5e1cb17847c1ad6ae7502358760e824ab59a98459441d8e02f01387fbbfdf89cb89487505041825eb6b056e392ae632b05308b85dc1aa2b308bdd5714e105829bb8b471c778d31b78a1c3ee31f0137e3bdfdf4f0af83dc0b441928840c8830f58d25bf29d059c9cf4e71bf3e02226e6529d039937e5b8f75623506d835cb31471a804e709d06592d4ce71bf85a0ef3539e73739c21d48fc86f0e907348fcf1223e17e996473818f91f384dbdadd2eee780e6051b20d816a64810f5a1bc6928c126142d56fae0f1030879182cd4e1aefcd3e69d74f1929c40434923d91d8384712de7bd11e1bc0739c6fe38625ed39c17689424a2101280466c5b6250923c3a41d12ed1ce37cbc043b012889489d75a0a20f85a73225a128840dc001a8b2bd6cca064e71df8ec060d709b7d5e668a93a82d456827603069808902b2e10eefc96ccdd758c9d8070423745da7b90f35d34f9a3053ae738dfc6f955d64500ec0750b3eb0b8358b6d39c2374f70c783a858f182a12d6c63050ea163f7e6b19e1fef2f79bc1ee18b75f873c5f39b929d3e673d240a75db8e4813a807603a4b1b39e9ce15e21d2389129043aa01df1701378eb1b0ea8e084685b639e9ce37f073710ea8213f2b1bde72d4e14b069598ad053a032318f9ce09305f679c36bc612c5e4ebeeff79bc31df9f0b780fbed6460cccbce36439d2820e824b425127a86c89f34e8278c43a6201c138989b221d25270bb79c7503a5bcf16a29ea1b22820e82b515b1a8216a61eb1b017e8bec9ea264bdac91bc2ee0f6fd379bc2c
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,164,175,192,211,213,221,271,348] 0x777f1eeed1ddd83bfb4f776ceefffddf97bffefffe6eeecbddfb3bbb2f7f61eeecddddabbbb077768eeec4,snapshot [0,118,164,175,192,211,221,348] 0x77771eeec1ddd83bfb4f7764eeffdddda7bffefffe6eeecbddf93bbb277f61eeec1dddabbbb077760eeec4,snapshot [0,118,164,175,192,211,348] 0x77770eeec1ddd83bbb477760eeff5dfd87bfbefffe6eeecbddf93bbb277761eeec1dddabbbb077760eeec4,snapshot [0,164,175,192,211,348] 0x77770eeec1ddd83bbb477760eeec5ddd83bfbefffe6eeec3ddd93bbb677761eeec1ddd83bbb077760eeec4,snapshot [0,164,175,192,348] 0x77770eeec1ddd83bbb477760eeec1ddd8bbfbefffe4eeec3ddd93bbb077761eeec1ddd83bbb077760eeec4,snapshot [0,164,348] 0x77770eeec1ddd83bbb077760eeec1ddd83bfbafffeceeec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x511f0b786bbcee1588393883364e41d30e704988e30c35eb6df56ebb2298f0760596980561032b710228d915bf5500a7419145b418a0734392601dfc370f883be2ba998e87049d7306a2ed147bbf252228d12ef0e30a88c5eb61e737eac6f87aa0145d9834ee64c245df0d53af07f7841835bae8c945e917cee69ea4550c05636732e1722af8a68bb261375d63677ee1aef3b7bfc00451a25c949c050e907464545da8f491a48c61d2df12c2110276039e929c3125902c606b4358b3ee006f694032040d70e3d182773261129d97ac9d645f07b87c9d70e8a784ec073d2538744b6ccbd4410c838305da7868c703a3be2e0f6fe37ca36be0d701d6ecb6e7999334c568d8e1728053e773a240f0f91368852fd12dc3ce1e439eacb964c1d36336f593a1be2dfab73db6273a44defc543089b471b1989927543a56fe06df08f4429c9cc03bdf90ba7cc9565fa4ebad9c96e4ab7901d293c3c082fd70137e2f203aa1d2b7f062b8e597b46621e80d6079780a7543a5275f87fc3110f375cc024b43b7a20cbb61c2644b2023a49ee23e1e0f86a62b44b8cc43d01e750c9e0ce4fbe90f2c701e1c9d7dfa70ff80a36f6d89cea16e1e72ed92e93edbf86f6ac5c3849d06759ce37e68951a187943c8a0123f1ce16a2b3922232c88fc1ebe02ef95964a015a0a7406861e84fb6fe1e525012e287a0686331de718aca3233342fd825682b31e2bef8b80fc2de132c1493873d1a29804bb306679997f89385fa719a7e4e4e75d376184965ab056d4b1e4e74b352e0ac17787c2adf96fc539e7452da0df038a4cd24e2c1510634530097253c2732500a741106605df2a25c384727197a742e78b3e3b02cb964ccb1500ac7b84dc2d0e91bb45bedc36d78cbf7adbc74429c3065fbcedfaa8c8b1a1ad0d6163099a796841b19b862b6e59f09684b23d2266a47237eb76def184964cf33789220c36c2f864e113379dc2e64dad7d67e8833b7f09b7e3be28332350e7a7279b12dd967c61222c0744e26dda2fd2c99e66f123271368c12760787136b7e3bcee173d1c956dd73bf1dbf84dbe9e158844e7049825bbccce109d72526f3b85c73a44d93348fc4c92e487a03cc3332f69cb8c565c12648cc43cc4980f23200948331195ef8b7ea4c95009ce2970b39598a740c57be5
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x46808443644b6259f09b7f08b2259b6d06881f95a237e88ce9e139570138548884409ca94329e11a237e839a1f81a22787809bbae0c20c8b543105791cdcbce5df1a21caa6c43731b7bccde2588e31c375379c344e05f07b7c1bac4e00af03b01666f34278be509246812d89661d54e99c5dbbc86e9932cb2ba8b8c1794c83899bf4df970015d81d50d3b79a13c5f284922511a1c0f1a13779ba886ee0f4181164894259b799b68c8f10897f8be4b8c3a5efcb79dbf418e06fc8d2b2b58da76cbdc332198318ce5486639b9c0379fbd6de5f07b7f08b244a12cde1a74938b87603a8c8f45591305e4215108ef3cbe4de6dfa58208cf32058d91310b8dde19d6f4b83dc04ddc2bc0674332579369864084817322208b61a7de66e5b7e53204ed8cc06401d52c62c015e047e0d587dc8ce45b0d6a0d83ee33a0ea9c537e5bbadc07060bb448e0fc9cdde0e7492c411f03a4f0d0e16f7963474939b88777e5c05391a0d83ee4670e687148b673a2c6074b799be10d606ac8cfbcddf01ce48b01f70e106b48a1bba2c60bc9b544580e10be035bb940d597f85981f70e11c6d0e02f817b6ea4b1c57a172171c6741f9626ee3a95ab0037fef39e62f05418110cdfeb000fd07e7833bac10cb79935109e849234096c4903141d9e69d324e0f318c42a75d5b2a83044109e84922511a0f053928ce8c504810fbef7b83dc0fb9a0c7e38a1fa0fc3c17759bb8de96ef37e3c2ee0417bc6d235967e99349944c9500932787ca3e5ada75d6a6f535c59de84e826b39c1328993c5b50a2818e5c4430e9bccd4469d750e118c3a64410e086e85cc26a39c6f6897dc52e1747c497c73824c70137e6b8b511ad4f86aa08264ad6d6a7bce3138dad0b837c25f370d1928bb451b26cc1a5d964dbc189d11cadf6f0b784cc8450e228d18276038a11f86871cadfacc6d439c2d799f0d539e85c1be12fa14cc84451a304ec11f1e1321105f45ae7add2b77bc72e7998c50bf4612ae9417a14d06c4250c337bdc00df492f8c1af337896efd4029f330692f8e7a73864d92fb13064a3233d113ec9e16452c6f7bfc35df16fe19141e745ea2acec0df56eb9328e0860d300a72213d0923a617b93888c945ef07b7d3c2c45593a0995c2d7069c8d4466125042c6cec0e0d6fcd7ed410b1b
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_10 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,97,153,156,160,176,193,206,213,214,240,348] 0x1777f9fefc5dddabbbf5f7ff4eefe5ddd97bbfdfff67ffec9ffdd3fbf877ffdffed5ddd83bbb677760effd2,snapshot [0,84,153,160,176,214,348] 0x177760feec5ddd83bbb177770eefc1ddd83fbb97f764ffec1fddd3fbf077f71ffed1ddd83bbb477760eefd0,snapshot [0,84,153,176,214,348] 0x177760eeec5ddd83bbb177770eeec1ddd83bbb877764fffc1fddd3fbb077f71ffed1ddd83bbb477760eeed0,snapshot [0,153,176,214,348] 0x77760eeec5ddd83bbb077770eeec1ddd83bbb877764efec1dddc3fbb077f71fffd1ddd83bbb077760eeed0,snapshot [0,176,214,348] 0x77760eeec1ddd83bbb077770eeec1ddd83bbb877764efec3dddc3bbb077f60efed1ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec1ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,154,176,195,202,240,248,274,286,348] 0x477765feed1fdd83bfb5ff76cfefddffdd7fbf4ff764ffef9ddda3fbb577760ffec7fdd93bbb477765eeed0,snapshot [0,154,176,195,202,240,348] 0x77764eeed1ddd83bfb07776deefc5dfdd7fbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,195,202,348] 0x77760eeed1ddd83bbb07776ceffc5dddd7fbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,195,348] 0x77760eeed1ddd83bbb077768eefc5dddd7fff077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf877764efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,77,118,122,141,156,176,179,198,210,214,251,348] 0x4f7764eefc5ddd9bfff0777f2fffe5ddf9bffbe7ff66fffcfffdf7bfb877feceffd5ddfbbbbf077f64eeed0,snapshot [0,77,118,122,141,156,176,179,214,251,348] 0x477764eefc5ddd9bfbb077772fffe5ddf8fbfbc77766fffcfffdf7bfb877fe4efed5ddfbbbbb077f64eeed0,snapshot [0,118,122,156,176,214,348] 0x77760eefc5ddd83bbb077770fefe5ddd83bbbc777e4ffecbfddf7bfb877f64efed5dddbbbbb077764eeed0,snapshot [0,118,156,176,214,348] 0x77760eefc1ddd83bbb077770eefe1ddd83bbbc77764ffecbfddf7bbf877f64efed5ddd9bbbb077764eeed0,snapshot [0,156,176,214,348] 0x77760eefc1ddd83bbb077770eeec1ddd83bbb877764ffec3dddd3bbb477f64efed5ddd83bbb077760eeed0,snapshot [0,176,214,348] 0x77760eeec1ddd83bbb077770eeec1ddd83bbb877764ffed3dddc3bbb077f60efed1ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec1ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x2fd70a94101e550417c8e4bbe942ef02f7a48751a187943c86288e42c888b687542eb23cb181ab17d0bd9c4cb8c4ed8bbb7702d00c4861d5e4b8c8316eb380bbe5def16303562fa17b17b83a82f22338c8c8b61a7591276c5ddbdeddc2c896345ee4c8213031107f833b6990965fa1776f6863a1a30dd1cdc3b81d4425c1ff7e4c8c853136499adde0dd12db858f4b7a9891843a219e1f5d02e5e6d90cfa6c56a21d4e0217ea14d09ae0f702f769bed380068cb0044c17b0bc888219b634c715b4cc4d177068d3629950d19610330c4dde96e3b7688482f741883cbbde5791b603125f20f2a821e62f05de96eb379e58c17d0bd835a1ab5781c943ca5f24d8b69896c1fa0c397d8e7272599e0bb93b7beddb86ed0e46af24ed8794bdc1e50ec17cb7a5bacdf9ef3b7e933c431212a0f05b42c84180432b726f54c82ba8b2c7ad97ba641c2c2da42d84230902f70c7aba9bb450293345dc9db99e4c80e4a9e14d4e2316c989619d4cd16c89e1df938238a0b1a2fb0be8bdc33a848709b799b802d00c28e465ee18691ac8a085e2c80bc85f575621c9bc435e1ad2c86e9b7983ac1d21769ba8b64500d7510645da593074abe89e163a930b858717a3ea0cb7bfbf2e1f2d30bdc832de76ed37c09d72fb2ba931e1a33808bd91ec3b0dcb276d6341ad0d38be0e21c26e111204660b1a17b26c4bec5eede70ce85f01a34c92bc0b18458392c17835a1e5ddd6f3d3b7bda2fd17d93e69d73809610b18b542ed07bce721ad17c1c94bb41c55aa263ce645da2da9c00bb45d923eeee779fbf3e116f81b4c84822da76cc505a217c0bca3ac7012c606b434fb966f56f30dfe1c22358b3059058838a51d42e62c837115e85e41a785b07813b6320dd36f377745842db2d51402af05c66ed18ea4c2424116ee829f31ef577991fbba5047063859bf2dde7000b685a018507503a45ee39b9c44675bd62c80bc83aa85c4226e505f41ab0d7a110b201acdd36f3068433a4ed8c7506484a0d926a5111bf22e63799b68f310dfa1b836431043170795d483c37f3751b810905c61980c707ab2650770be43ac3c1ae73891c04e156f3b7e8b4422d8e4ac10a054edccf2640dc25b22d111104d110a92cd91472a1070ccb83dc0422d97b83aa21125b26315d4daadfa714191e9cf
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,138,154,176,192,195,206,212,244,278,348] 0x177760eefd1ddf87fbf47777deffd7fdfc7bff4f7f6ffffe1ddd87bbf1777f1effe3dfd83bbb477760eeed0,snapshot [0,138,154,176,195,206,212,278,348] 0x177760eeed1ddd87bbf47777dfefc7ddfc3bbf4f7f6defee1ddd87bbf0777f1efee3dfd83bbb477760eeed0,snapshot [0,138,154,176,195,206,212,348] 0x77760eeed1ddd87bff47777deefc7ddfc3bbf4f7f6defee1ddd83bbf0777f1efee3dfd83bbb477760eeed0,snapshot [0,138,154,176,195,212,348] 0x77760eeed1ddd87bbb477779eefc7dddc3fbf477f6cefee1ddd83bbf077771efee3dfd83bbb477760eeed0,snapshot [0,154,176,195,212,348] 0x77760eeed1ddd83bbb477769eefc3dddc3bbf477f64efee1dddc3bbb077761efec3ddd83bbb477760eeed0,snapshot [0,154,176,195,348] 0x77760eeed1ddd83bbb077768eefc1dddd3bbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf877764efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x4683e507dc29112928b2e63c48e2671b9c8c3b626ab1d8974ccc0fd31b6bc3c2b84828b09bbc19119526097477072370e78a5c268eb27888ac9db220a3711a03a4a3ec1e26e90603caa7893b6e462768eb2e785d41d807eb899c26a5511407a43b022087e5372b2e57e11077b5be0aef4dd0f2a9e24edf0138911d6220a37117c247e322788cc04dd220a3711a1c52e1f6f8b859c1bdf923d8e7036f1ac8ce997a34425392856ee7713ae8704e48f335039cf4ba81f91a22bc90c45902e607cc674f1f18c0c28e93bba7838d64e7a738b9e0da43e7c0524c36d1b5471fdefad446b2b1b38b87cf79dbe01a28d0c5c86e20d193fd214b005041d30e7a5d4df9701383035919908396c8cbd25392877f0af22c822210c45cc0f98ce965672438fbd2cece1f36f4377941248f2ff2bc8e487172f947e03dea0924497c8bddbf3e114d39ba846b64f9227775c489a6239099aa012fb2390c704cd7a58c418e27247998dcd3c35d4ddd7113845c2adf00d1116489447213347583925aa28306e61f96fd379a3e048f32707e0bb11dd7a587e7817c50e222822be85d44edf0f99626286da6f3385445b0e2a740994a010fc9751e967244c78734383bda5a62d10ba81f985b2804ba848fe026ee89b239250407e0ba9bcee0c6fc91648948ee876063c882596322042a48f1999d40e9688219018246662c8a56bc08b09bd639ba0c0bbe48f198c77539dbd2e116ef16c95e84f098a0be4dfa10af013854b443951cdd6a423b3950cc214623731787960fe3105792204995be9def701140a9db58d0c2a100882628286862073764e3c0891e72a6259225b547376d56f3779e1e62650c40b925ee39b9cab7e7bacdf02814e6e72a4edeee191831c233b1c68f04421828700664882247b698b68afcdeb1ca8b001a34383699094463378b2c06641e50e0263f7c1bacde7eee98f0463247870037eb2b58da2049947131884cf03ca5b4de5ef7b7ebc1edfc703db68daa0d58be85f084841e1155e1046720e916372c310dd611108821c50e8ac9b7695d40d3874564dbb86f32c18640848233874772c2f80d58af15e0310def11043ca725798a8077a5c1edc91c7dba87677a58c8ce6e1dc0ea2174e7248e23b13a096c23411fbd2d4101d843aa174e7272525b27991f4725
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,16,92,154,156,176,195,206,230,232,268,348] 0x77760fefd5dddf3bbb27777efefc9ddfdbbbf7f7765fffe9fdd97bbf3ff7f1effd7ddd83fbf577760eefd0,snapshot [0,154,176,195,206,230,348] 0x77760eeed5ddda3bbb077768eefc1ddfd3bbf1f7765efff1ddd93bbf0f77f0efec7ddd83bbb477760eeed0,snapshot [0,154,176,195,230,348] 0x77760eeed5ddda3bbb077768eefc1dddd3fbf177764effe1ddd93bbf0f7760efec7ddd83bbb477760eeed0,snapshot [0,154,176,195,348] 0x77760eeed1ddd83bbb077768eefc5dddd3bbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf877764efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x2da41e20c0b8c4f19d044e826d51607eb7c29cd704286c72265e1160ec11a07bd0ea1cdd4581fadf0dcc693af5a3430f289ba22ce31f19b845c4cdfa3821bd475f5aa27353c674b1e909d04da8945aa07e4e3f5e21902d53801be1e201a189308b238fa2503f31bd13ea2ac91c34366287ea699062520a78d458a1b2818f6848e6681e971338b7c05dfa0e44d0c5e71a88c813c62475aa07555d5bcc5c67003845bbc26e88b1eb4f6e3129374459c6ea4298243aa1c138bbc85e2dbf146822c9432660123379b855c04e131d7d65cb640fcad51bcc888422067c6301bf4dc86fc883bda5a26f8917c1f93d4a868442dea1ee37086d934c16631d4618b2ee11700389906263aa2238a9be0e1f23406411ee4f1cd826a45ae0eaa34111109e8315761b548d045e9e1ae701e4e1aa817801bd6de641893b666c30923438087702f697669023457909ce0e3f20f23719b1193320625ef389421fadf6a868464dfd59f9ea5ed7bf1e28a81d49a3dc39c11a60c4cc55972341110de698d0754ee045463cac003f41f96441dc0ede6125c5235238acc583420d384d35adfc6f396dc6125b312d06ae2471c870987482470eaa76d39a503e1f33a59af37499e28149aa3903097060ee035559aa734720b651ab891f8808ce276cd83891c26e2ff0037d2b6e5b3184947c2521c8cdd13c49db8e38c31bccb2edf070f97141dc3a09c7d9624987bf8ec11a1c263b8231514e4c659f978c930cb15970e903b0de65a087803b88400ec2c00a73be9c48312f79dbf432118496cc78650d5205efdc00e09ad98c8461226d8eb0721c261191e90f0c37f63a926387dc19e28cd80720b6683131d5111c54e02aba9bf4906631a22094348526488c98eac635752815bf48884681982ea661229e19a3891bf47114291105c64df8b918c2423271107e83f3c1850d98489aa4c93c19df871e37f11912d072a8bd11bad9566af6b6ebefb7862e463b8184b899c353300910f484b43b8391b873c5f3c318489691db2f58d5d6beb3f50d1824c24357deff0acc2477066ba915e91c07e20cce1eb2a5583c5260c2437f1223dad8ea9e2e1f7067801c525b32340c24de950d1dc09dc4d526312385f49db2ea07e591030adfc70c56cc8ce9ba6f7b854b76723091c75864a2768e41c8c1fa
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x5bb2db8c8425611ba88c9c8b9c66c2cf9eb23514f108a19824cade7719b8a1c48e11132471d5d438fac037793605b72d9a6355d4502a78b8ccb546d5061711c74b264b821bd4b6e1c75d053c423b3c493916dce4617708c13c41f911dacbb8ddc50e116f317184ed26a9dbcf22f93e029371bf48666f35823882b6e5b30e387586683301e189b9c40e023cb5c8cf7d9af123d110b6659f71510644453cab211e4adb4247a221688b8cdef70a8f7e23347f13b4ebe38a4444241698b8c26a8e385f438aafa57520f0b4c3b808b09b638a26ab82387a75f8310755b690781c5708b7984ba4f18c724075d45a671038c838e1c557d2ba8a1938f88c51285cc33028647b4e467b37143759c40e0219184677313cb1e45986caf3ccb274f406466fe2340b5c1d20e0b7a313549d45f71989d02520fd08cc459c48e1109489d0233e3197303f2894e2a480cba81f945f1e6638af356fe13751e989046828b89ba60d78b08c44587263895276397c35e336fd148225212c13a046222c1da895c4a44e8119b360c8c3ca39b90d539c71f13a28b2e623d2e37710385b21529809d04daa2c1e91e5ae63c35e246f5b89871f3028e283f28b25aa0e2b800ce966ba6c565a3573a61824c0b89e0fd623297906239c1c7c6401d52f69c438006eb33008fd718c4ade770b5c8c3dc14893909b69021e50f71c8dc525c60e2891c3430fd07e5c10c8f24287e83f3c18e2670678beb541c522c99d2cbd66bf0f49aab8c7131d7de9623b1c55748c8c2d21e524089d0233e39712384531a63c868c5a41890c33899e6bbdac483c10ee01e44fef010e3ec631e908b09308b244a2d50cc038e459701374c1d4330278ebb106264fa223774b5425a1d7ce967370ee0754e20503190091d6a838a6251c41e971e5e246f87844b8ce007017779c263b812d06d874170437ab12c47d5750b483f0b549ba41e1718f2558f2935ed68dc46811047901dc1d80cce6c0f21e2451f544e3ca1ccb35c7ac1af0fc212a635be98301ea547573146e22c87b9374dde7133844cd713a0f287ad3741b62d5388084c2358db035eb2e2e422220c1c547070db193ab2e46822506208445973c946d8f9145f6f3b7c48bd3141751110e46792acbb855c044f1276d6985d883c3274ebe1f9de657516009cd
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_11 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,154,176,195,202,240,248,274,286,348] 0x477765feed1fdd83bfb5ff76cfefddffdd7fbf4ff764ffef9ddda3fbb577760ffec7fdd93bbb477765eeed0,snapshot [0,154,176,195,202,240,348] 0x77764eeed1ddd83bfb07776deefc5dfdd7fbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,195,202,348] 0x77760eeed1ddd83bbb07776ceffc5dddd7fbf077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,195,348] 0x77760eeed1ddd83bbb077768eefc5dddd7fff077764efee1ddd83bbb077760efec3ddd83bbb477760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf877764efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,154,156,176,194,202,213,230,240,348] 0x77765eefd5ddda7bfbcf777deeed1dffd7fbfbfffecffec9ddd93bbf4f776aefec7ddd83bbb177760eeed0,snapshot [0,154,156,176,202,213,240,348] 0x77765eefd1ddd83bfb4f777deeec5dfdc7fbf9f7fe4ffec9ddd93bbb077768efec7ddd83bbb077760eeed0,snapshot [0,154,156,176,213,240,348] 0x77765eefd1ddd83bbb4f777ceeec1dddc7fff977f64ffec9ddd93bbb077768efec7ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,111,154,155,157,176,183,192,206,240,244,278,290,309,348] 0x777f6effd3ffd97fbfdf7fe9eeff7fdddfbffcf77e7fffd3dfde7bff5777e1efec3ddfc3bbfef7771feef2,snapshot [0,154,176,183,206,240,244,290,348] 0x77764eefd3dfd83fbf0f7769eeff7fddd7bbf8f7767fffc9dfd83bff0777e0efec3dddc3bbb077760eeed0,snapshot [0,154,176,183,206,240,244,348] 0x77764eefd3dfdc3fbf077769eefc7fddd7bbf8f7767fffc1ddd83bff0777e0efec3ddd83bbb077760eeed0,snapshot [0,154,176,183,206,244,348] 0x77760eefd3ddd83fbb077768effc7fddd7bbf8f7764fffc1ddd83bbf0777e0efec3ddd83bbb077760eeed0,snapshot [0,154,176,183,206,348] 0x77760eeed1ddd83bbb077768fefc7dddd3bbf8f7764effc1ddd83bbb0777e0efec3ddd83bbb077760eeed0,snapshot [0,154,176,183,348] 0x77760eeed1ddd83bbb077768eeec5dddd3fbf877764efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf877f64efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x524a7cdc1c72444a07e77e7c7a6f328512044e8118c27912973c3230f284664b4903f19a406f44118b1e0ba8758845a86d4284e8e18ef8a4068943ac2e2c42a7be1ee8a019861d21ccb3f5129c543a4b3f4f5e9e344a6fcf827c35e02f123899c265aa0af8e2030c98d274165d37464e92d042a21f5adad4c68bc0bb9f708b772343199bc846d947d83c4181c10dd6798879117b5d8798878117bc00e116ef26e8cb10fc37ab134b2ee282cba6e8219e200db0433c04e09a7893b6f5b5ada75d3fa8833afabb0b1045b4332d30bb0840169275f779bb4e2008556a84694feb27591675f0fcf0653e47703af87e442bbb93a5ad6d1c68c53178dcee7c39167b0918a04770e1cf0ae1623d61e9716d93b603328ae8cc5e8bd0fca33d40e7701caf016e7dc5bddcf089e4a5ae0eabc353c61fa0fcc180382717234976263471fdde278f80bc132688f48c502150ee07544fa22c7b313478268d04593d64b6c6601230857855c044e69750b98e0842537a9e421c1dfa36a90944690fd07e20f1bcc830335cc505b638f9c055d531a4201c7c3f41f838fa101b842d238feee2bd02cc38fef5b80bbdadde16c83aa1d239d41891a08947ac998048c215e157013751c267b50a2c7bc21d1ee3799b68b2e276b2bd9ce3ac10a93b44ae670707716f873bba2c80be85ec1a7787ef391a089484f42488d6f0f98d21786d8b2e5aa1721bd4dd623e91ad0bcb2e0ea91f48d69ba0e916a90bdbc7df0f08b79885e23596d83abbb443837a843ab2e2d907543a6dc210a9ceb7bdc262c80be85ec1a7787ef3a0c5bf4e333cb4b5c1d566bb2744604b7e0bc1e16c8b545960724b5c320e22485db6848f43817638a88cf4fb2cb90e0215e0270a9bccc6646822c9bcd08083009293a071f1d2091b79dbb8e156238c5041841937a91b84d111071006d8b533b808a193ab54123ae311e6512380b1e54a87a93cacd6a3e2a1b58d96988871ede28a373771c4ce1123707ac2473179dc1719c26e006f5b7ebc3ee07b39c3f2a1a13ea3d87b48f41eb0f491edc485aa2d994188f6e2a18e844237e1be39193c64d95972390cc02475aa3840cd8b663ccadda6b50a658222f91c8f7d12b8b4830cc7558222fa6e8b3ee37719b898b4c2ec2cf9689c541c323d89b988c1ed0968f0c4cd
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,126,154,176,192,210,278,348] 0x477760eeed1ddd83bbb477778feec5dddc3fffa77f66fffc1ddd87bbb177765efec3ddd93bbb477760eeed0,snapshot [0,126,154,176,192,278,348] 0x77760eeed1ddd83bbb477778eeec5dddc7fff877f66effc1ddd87bbb177765efec3ddd93bbb077760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc3bbf977f64efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe152db96cca2b31d1e14cc824a1d40e91e665b46fe2ddb898de61862ddb8905cc2c6069db543a84383841b54b8ce15577996372fdd32dda634dfa5c61cf78edbbca3a8bd8392dfa0fc6f83845bde4fe89187b49021c828ad410e2e1c70f6851ec6d515a820ecea1911627f517adaa2ea072437e310242f1066315d43b7936890bbf4905c7c46d624326d70b380ef3c18c3d99456a08e1cf14a13c1f8336482c7a4908515f1206863313aea2f44662314811919c5dc2266b8e4071c24398d1731192318515a8206863313ae88cc4628bd32313a3845c485a888ecc8d1d28e29d8090ac620fc70666a51d22ea08ef80875de2671e873223b11b922613c77011987e77be9cf39c1c916a8b4c500f001698a010fcef8b7e7c26e0c5cbd6dc8f45b318e844037e1be36d14564c91c72cb96c8b546fd0b20ba931c59f28ad40274b4f1efe38894ad3a81d2e64ca32515acfb8a8dfa58028ad4025d410cf0111041e43a81d2d456b661c7137379dc2a47b137214c9e326508c4ee28be1c342016c8b54e1571416dcb3e47b137071d33c44a2dd8c84f81276c2d9bf55e82e60c420f09db2da6fe37c5c4498d0c411105d85a2323c6205cce022bf2634b5484f21a8f0a386deb391b809bbc790933470d0906da6f338a15de0fd4c69c20dfc4680e196edc4cdef137379dc228e2a89c476de85b1ad6cc5fc417b5ae31699c48aea0e3871423fb9e1dc0c664db4677123798a2b50433049c83ca3dfd2b4c8ce468480e29698b8c7232408ee02fa5a641e20c0a2c0f022acee04e838fad52bd0e105aa0dcc71424772307603a4ce957c24089d05b24fb07566c1bdf272240b8bfc48e0011f4b182d22db1c7ce0238a5aa7143779c641c57013844c7625ba7cc9b49fd116278c42a1f9459134786a7713b3923991e23b517289d6830604f19c7c7222334fe923919e64d4fe93a0f7c785e32f0fc4589d731788ed7169fd5b1a7ccc6639911dc80cf2278578186b034e3b5a40c7f38cdc3fe09f0d5ed61d410a92384771d24fef0c78c878511893689a373c290c28e90478557808543a426c45f07e5164f45647869d71448e2428a2f769bf4e3370fde1a2156f422f83f28b23c2f0b7883c07905a4099d28bd27408dd1281f8704375a16c3990fc4748c8dc18e1a9d7613c7bd
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,138,154,156,160,173,176,210,348] 0x477760fefd1ddd83fbb077778feec1dddc3bffb77fedffeebfdd9bbbf1777f4efed7dfd83bbb077760eeed0,snapshot [0,138,154,156,160,176,210,348] 0x77760fefd1ddd83fbb077778feec1dddc3bffb77f6fffeebfdd93bbf177774efed7dfd83bbb077760eeed0,snapshot [0,138,154,156,176,210,348] 0x77760eefd1ddd83fbb077778feec1dddc3bffb77f6dfffebddd93bbf077774efed7dfd83bbb077760eeed0,snapshot [0,154,156,176,210,348] 0x77760eefd1ddd83bbb077778feec1dddc3bbfb77f64ffecbdddd3bbb077764efec7ddd83bbb077760eeed0,snapshot [0,154,176,348] 0x77760eeed1ddd83bbb077768eeec1dddc7bbf977f64efec1ddd83bbb077760efec3ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xe02efe139a31caea382171874be03acb94029db10cf0116cc1ad0d3ccf264020e502a76f844b2e83c6ea37c44a73c49d0449c4c9108b27519c62b1b78dac4235f41862cbb82fc4025bd7d06188ce5973821bd439d1c89214432b54e202e31e7045f4204c80433c2cde7704c72a39110ca2ed3aeb8c46770ad4105c818541e20c04d911808fd6ccb2e3b827e44227891233919e9772f5b32cf96f29db3b8091a6b5c4859770fb827bbc5c63ce08be8409902cb96cdc2ce1170006d63697c006c8c5678226312e86dea321c7289de6866412546fd3fbbcf315f0c7816a2b4190c60620a2b18532313c25eb783f1053c7bd298d37eb778b8c5a609951a874b44471518da24a1d11e0965ca056fd1dbc71c2464f10770ede4ff2769372678782444319b87dc48de7701385621126a88c1ed6cd76553914efc7863198e8848624559316c8e0219939d6f585f1499e2423f89da4cd46a1e18432a42e3271419aecaa0e696d8630de6deb711385a8c9851c22d6cc1d47a2086547ca1b2c6978c9aaf343b8289cf06de627423878c9c3de3337f51c2dcb2f1bcc43a8f448e2cc68db02fa23186c888a4ca83436d1485bbcde66f1f8a37360ee2cfc5c68e1835ef2f787c058e908649aa37726e0e54432b3f519178ccc065112308dc72a9f642ec1ff8a2a325d5dcc780fc317b59894462377b9e2cb8723753b98a78c4321d42f1be016ddc5be16f1216cc4dc59f2818bc6e1f58ba814ede9fd10c98a0f22f5a28989f44e8a2733457d2e9dc64e20146463e1dcb9c36d23a4219e16701ebd830a0fc22f66a531a3c88866e783a41237098edfc04defae2448c4dc3c322238a9c3de2ff04dbf4310186116cb985c8de72221bf5bbc64f4d81e68b53e20a76cb985c81884c6b7869e32e40c3061477e17c06b6635bbc7c0bdace7437b64412dee743180e0bccde25c0726a87e13904e41bdf08b7ca31818807e1bcc76f98d4d83891c0b314144e0f0c8b39d0dec9c84d52f387e96b6b533b818dc6461fa0ec07e13f3c0b645b1d8e7423f11ba8ae0f01f82471e6119dc3ee03f04f86232b0ec21a93b64d56da6fe21201f84442e33857bcce0befc7854cd547a0f68e993525aa18e844037e30917306201f89a94c69c8c4ca12708cc4625d43341335bf4b00dde7011456a08
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x1074cf26409dbb9d1e19436f216f32cbb751c13e1f70883b0db43a497bdbdadcf84936d03b9bd63a48959436cfb66bd2389c8b172f1949c49c65e1ee423f79fc5fdf4f04de1ae267bfcc95efb5d20ee0ec05161b252146f5088f0de02ef8b7ac21143aa1bcb8e48e647f06780f3605161e46406646c4e42485cc5a22bd3820cbc6461da2904c4e21146a1e45c8c24e10771038ddbd6ded70991a04b6259890c7142113092d9870c23b597239070cb6edeb084471438611df0678447711bf1848ebe62b313a338422a2b50470989955f666c2db86aa77011bd7da6c06463b808dc41d5f666c719b84dc22e240874422c9d10e884595e39510fa81d97ac756479dc091c6273a58d477c5c19ddcc2498ea9db10f8875e4ab2ee111d61608b2e792bc688fa34d5822cb96985c88f8a7f53c337445ef0b379dbe1df4bccd64c30c2e416d20c1bdf63a869c346b2e4edefcc34e18883131290bcc75792acbb7787140d38874eb0b2edf04cf26409db199877035e84498d311de0d47d83c41806d82d0166078133cc632e092143c021d98d1c047605a264f1d603c1bcce116fd3779374dd436e05982f816806bb72cc6318657d16a931adda6f837adc13e1f130842221d7130da441c24e50d99187608dc83f8c7c3c133c2f18bd9e1f062597225cbc61e09ba52666785e347b71063caa0539d07737a5bd63b8189c71420e2f7f09b8cdc22c4f2128e0230c17d418213c8dce1631d46142fa0d786b53b61be0d38bb9608714ddc322c4230604eda6c77681af8306ea13a0a1a790b360c2421f10e8ccc41c89766c286940ac8f3b81238c4e35110718cc68648e1a6abd46665e34ed8ccf80e633e02f04f85bc2283c17fcc4e20ee136ee77c5c39e003798ee0b2e6da1cf4e3ea321220ddc4328979ba8838ee1485a3b1d30b183ee1ed24089d04cd1218e9048c5880d18be8886b00aea2e307b82199a670b37689e367d9dc03c088564fef338903431a687e998a4d5661ae30433c50108b888cd07701d22e306461e00ee1dc16dc4d5a52936548a3d61231dc387d352e20719382e58c1f70f692044e81218e9048c219108f01385bbce98d1c5cbde9db4e6a8203f431018e1d8068a34d5c657d1e88f0d704278c6309cd2f18bea38a219107135476c6683321dc382fc2c
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_12 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,154,156,176,194,202,213,230,240,348] 0x77765eefd5ddda7bfbcf777deeed1dffd7fbfbfffecffec9ddd93bbf4f776aefec7ddd83bbb177760eeed0,snapshot [0,154,156,176,202,213,240,348] 0x77765eefd1ddd83bfb4f777deeec5dfdc7fbf9f7fe4ffec9ddd93bbb077768efec7ddd83bbb077760eeed0,snapshot [0,154,156,176,213,240,348] 0x77765eefd1ddd83bbb4f777ceeec1dddc7fff977f64ffec9ddd93bbb077768efec7ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb077764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,176,348] 0x77760eeec1ddd83bbb177760feec1dddc3bbb477764ffec5ddd87fbb077760efec1ddd83bbb477760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,118,135,136,138,149,153,172,176,194,230,348] 0x177763eeecddddb3bbbc77774eefe1ddfd3fbf8f7f66ffffddffa7fffaf7777efed5dfddbbbf577764eeed0,snapshot [0,136,138,153,172,176,194,348] 0x177760eeec5ddd83bbb877774eeec1dddd3fbb0f7f64ffffdddda7ffb87777fefec5dfd83bbb177760eeed0,snapshot [0,136,153,172,176,194,348] 0x177760eeec5ddd83bbb877770eeec1dddd3bbb0f7f64ffff5dddc7ffb877773efec5ddd83bbb177760eeed0,snapshot [0,153,172,176,194,348] 0x177760eeec5ddd83bbb877760eeec1dddd3bbb0f7f64ffff5ddd97fbb077772efec1ddd83bbb177760eeed0,snapshot [0,172,176,194,348] 0x177760eeec1ddd83bbb877760eeec1dddd3bbb077f64fffe7ddd83bbb077762efec1ddd83bbb177760eeed0,snapshot [0,176,194,348] 0x77760eeec1ddd83bbb877760eeec1dddd3bbb077765effe5ddd83bbb077762efec1ddd83bbb177760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb477764efec5ddd83bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x38b92396ccb26dddc1f965c1d2ddd6f89e52c9d50cc25a95a485259b70193bc226da370311dc523951c977adbe08ef1c9490246918f218b7e85a21ed0e086fc33058057a0675bbcdf8f010de2da63a6220d3b63324e6d21c665bcb25392856cc9db3a5f03d1288889a92bc8e5448f43516d8664dc20f3a2095d4b446f52d909421af4edf1537bcdd64191d7d698cbd44112877b474b1b58da58eac633928cc91044a11b5a9518cc86a3951768665bf1e021d2f81fc1e2508795128882de916d0b1030a6d32bf3770b2c5a62c98e4a318787abc1b4dbb418f0c72634b4c5a23c34e2631018f31243644430c60b51e1af1edcb6f393b6b1e42d9bc50ccf46242ef83809bacdf157e2bd04630d38be05ec72565937a8ebe5b20e9b69b7b474b6f51c7eba947790046ff7a5c317130e086fc9db6479ce0b685aa1c511f86605b415e160071473838fef6b84c38a1bf6f4b809c50dfa6fe0e362ee19f275d1044a7250b6d193a71f24c1cf53ae9d03a611f60c4c8b2e62c4ce2686a237079562659faed6f95601bbcde70cfa3962ee4381d30930c8b1120dace3ec791b5ad0779dbdf64ef0b77c1c1838b91f1916c79798a1110e05da4f08dbce2e72a392ef5b74e33adf88cfb77034499e2d0596448f0f2b7a86651dddf2929d1288883929285b4cb2ce078cc8b5c1c95752cb37bc8825048cc87042244f1928491e72a19937096a8b44def6fc7759c1edfc22a86750782e44182388463500a2f1bacb645932c7b8442f80d79643774b2c99c2804630c8c380ef5aba931a5a62d91178832de66ed37c15dc5753144bb4b644eba7406751c42c62c998c69d74ddc776386b645aa318c57c6ec62d23704d41e71145cf567cb26e07a75d37659f1641630db0c4cde7713085441b0d69c9772dbda5931c94675bf16d36ef38015f8af4424491c9d745b1c7d13071b0d58cc19644d55049dcdbd43300f20760e3f1bfde93c84e701e438fef6b862e26dfc1c7d0c4b0050828264002202f7b24c47e37e2f59d9d93adcf1c10c80bde8d0dfc70b7863c04e284181b4c9d745b22620f106059721b870c24347a47104505ff19808b19649bbe13712193ac8b13508a23891bf597704db4dbbce1170037e9bf5e0d211035edb45971e44f0421d31d189c41cb765b71908bde359
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,80,111,115,130,134,141,175,176,198,212,229,244,274,286,348] 0x9f7771effe1dddc3fbb577fe7eefddffdcfffbc7ff67effefffde3bff877f79fffe5ddfc3fbf1f7f70fefd6,snapshot [0,130,134,176,198,229,244,274,348] 0x77771eefc1dddc3fbb177f64eefc1ffdc7ffb47f764efecfddde3bff077779fffd5ddfc3bbb0f7f70feed0,snapshot [0,134,176,229,348] 0x77761eeec1ddd83fbb177760feec1dddc3bbb477764efecdddd83bbb077760ffec1ddd83bbb0f7760eeed0,snapshot [0,134,176,348] 0x77760eeec1ddd83bbb177760eeec3dddc3bbb477764efecdddd83bbb077760ffec1ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb477764efec5ddd87bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xf33c8598275d1c132bd8c61ef4381723881ba883021bd8a160aa5c51f2bb4f46792eee16a48aa24687e83eef03a5c3315156c8f17d12346d21f73a0ad6c6d21f31074dd0620670e0df011eb7c05df12174886c470f28d116a5bbc5bd1d61e8ef053e78e09e4286e250f1037db3749903dc540b0bc6e137a8e969e27b8bd6f8a07230d71260b721ae0fb883b7e2cbd631c1d1654882e07e25a3962bc0e287005981e6244b6e1655bacdf07148c04f5b65eb23e426b5259532f512834244112845ec2ee38fa7d0bd6c47909bdf7775bf4998484deb70924382dcb831bda455124091a1f77adadea427bf8df170989384900fd07dec10caf0f9f0119b67677bf27419170cf6578d1213cdb47a39d60bd65e350828f84b23593aef0ff7dbbf4dfaf08b899c3ddef278c8c61c04e02bf03649b9231a78d3a04560e06f6b7685d81a207e43ee1af2c8218a0f05c88305ce145671b0f5b7a96c88bc5961c943ce45f0dd2c9960c31845e20cb7ad5d498d2d31178832de66ed0b202fa6f50e09659c4c0d7964165cb2c5b2708b7c0b2638d97686741ef5aa2bc82ea173164318cdd8c5a4fe88a0442b262ed703d37641b19d1c9772c6ec2280b2035c1e5392a76c675bce0f79c94bb433adf8f1316a85da19d6fb5b4dbbce00275c35a74b255927116c898659127091ab6e1c31cc965cf5a50807ea0f106059721b965c33047a0d563cac9d64589ac4511c48dff04f7acda6dde70037d3c22dfa21c06303102e49284930f312ed22210e074c3141cf51642281109d3193a791e16f12094e1ba4d4a110e5473de0c36a835e2ee392f07b7adbe519f07cebf15e88f28e0844822064eb22def273d240acb86fdc136d31d9c8d238a39c1c7f84d1bf42528077969d764eb6a85f486258028414122247b8982787f1f80f00d1444234d39e8df8e543571a6f07b7d22213929bb039232039c0d377cbc31e0df1437e85d424091a46388622ea0e39bf88f664eb1b46aa23347b295379664a5b73304f0472a5b31750c75c6ee241dbc442c7922297513c547de1f6f38674f311c72cb8bb573c38b9be5b80dacde722218966f9b9e2bc8b6c4302152720e541ba0d96f4989646eddd70790e01ba0d91238e5472563c27983a45ae18c3c9593a72638bad9835dbcb6336f3b7dac66
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,175,176,179,198,348] 0x77760eeec1ddd83bbb177760eeec3dffc7ffb47ff67effeddfd83bbb077768ffec1ddd83bbb077760eeed4,snapshot [0,134,176,179,198,348] 0x77760eeec1ddd83bbb177760eeec3ddfc7ffb47f76feffeddfd83bbb077768ffec1ddd83bbb077760eeed0,snapshot [0,134,176,348] 0x77760eeec1ddd83bbb177760eeec3dddc3bbb4777e4efecdddd83bbb077760ffec1ddd83bbb077760eeed0,snapshot [0,176,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb477764efec5ddd87bbb077760efec1ddd83bbb077760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xe03bc84b904ab1b786bd8ea1f7df48d143ca9cf43112049da30c17b06b98a01e4ddd2dc940fbda6330d0c3641af503ef39c64a0511271483e7c040f331894129f23ac1d2513046e264a7c88f634439c476c891bce8e947146201af431132777fbcde03972061846b8eda7cd3ae344df4efd4c04e325b52ca9e061be0d921b9e8a4b645f11a468bc2ddfc6f893981f3250adc93be724ded323cf3823b6eb3d6d446f036511c98e2e3440f5879c9301ad0f7b1d4ece3440f7f03f7d3be0de7f09abd9338308b8c917834445b21889561ef2ec173068a1e439eb25c5e45b44312e30cc1bcedfa0c31608344df032c8e7a73833819907acb8c1a26ef388073d1eb086571866444418049485b41e50ee37c48d47192ce60cc2f26da38893789b56478bcb79c4ba25218246865b4df171ab7f1c2a1a207de3ca76724c079c91edd42d02720e70758631929c6fa37b116703ce49be9df287cf808e0e5aa27358ea4b3250a2c91291de4440798464231276a3f87683a85bb1c9091fc31df49286388dae5792dd9111bf1e151c8d3c2a0538987a08d285c18816d10b8469ddc6f8b7f1c22e0599c0cd08b61a2275c3de8625821720ce066417916d37e88b61862c137c0b6442f20c98c68bc17c22db799c0071119313c64901a270896081f724842410ddbe23b998a1718b64508278c8aa908290c2d598ac622688e8896c98f99e707b82ea2f1c81980a430a9662b23f84dc2c7c43df471c38a5c62d9042220e1228dcc42a8abe07ad4442220e1b9efc5712e17121a841763c19662b23d2108d025b18090d448f3305772679c1ee0bf0b0c124a40f4123c43a9e3662ad110b821944a2222e624ba1072c886a3c1750a707b799c54e329d2c43260299e2cb197a8b244a4c81635c2adde4d838449e39b0180b83331a6279cf44325feded71137f022c0f212d91105fe84f1c7c3ca9e6595123d0e0caf1f80fb87142f2b9dad48748f463260e8b13c38ae280f4b881c65dfa70783d6af01882c6965471f5801c5c3d6b9c116129d8b43901c306ac5ec8b2e07c70f7f1bba0f332bd4203865a90e90c9822863187bd656b9c11607bf837c524591e546d81c51a687bc94ec63250f12195eb2a38f87bf831be9deb3c945f44810f9a76cb69bf8df17011c645b40d78bd8f0a1eb
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x6f122a88d21fa0fccc68b41bf82fb1809e0e1d2392123868833e0f7bc1438b0b939eb2bc68833e5761c4038a5da19d318d3b70b6e0c2cf965cdc30af937593ac8bdeb6f6b8009db20da170b909bb0fcef88b209b146e22f9e35bcedf9920491c1f92f76fc784472523d17643de6092e287983ca345df0f0b63a46150f0624de0648fdfa97b8bf45d90f7923cbdc6fe2d0624b7ac34419f18243ca33a39be2598ea9fd30487808fb5de2ed57716dc9bbdeb70603dfc0019d6fc78445fadfc286516434419d17d8bddc2641917b50c430c2e416d0dd81af6458bc83de1ac0d7a18b827bcc0d706b537672330107e43dfbe02da06bc5edbf82ea0c610649b10fc87bc3d04ba0cd9290c05bf8df06ed37c5bcf6e20ed140ecc11a20ce96a47827a3932468833a58022ab7e8b2a2fb22c8458aea8f28d10675c22e2917b915448d1b61d2c3f41f91a28d0de166020f7bc9491cf1678592053c49db835218b79648edf06fc7808c4f18f234096c4b36ea88b0e96a1011d88cd4124bae16706cc05bf8df16eb0e9b35245521b8bece0e4f1b7990dc9a842437513c69c06d62bcb799bcee110ce91464190ee08c53c63823a5ccf1eb6b5259517db7f135259517d8689be02f706305a8c496ea22a90c45d87c92de8c0474145f12cd40c9e325392920ca2e70e02827837c19e116f803f21f798d0b91ba8dc04376fd16cc4b625988460d4b3e4f107cde43c0f301312c63c31caef0b513cc749de73c85e2dc1ee026f89b89bede261285eb0c509ba4c8140a498107294d192a584f113298a1c5044112253c7be05a92ca8b5430c790bc598c61f3247b16a69d1c17ac314536bc0fdd3277cb90afc4193c598a0c47ddd6f6915449024687dd0c44816258beb79c1f3e026f88c042f899821c2c14c625b92d496268823922ca991ef5b10712d9bacdc27ad883896d75310a88b381fc04e02f14915449024687df7c5c2641e2c005f45cc1883c5888618c17216a85f55e847d0b490c589a58042f38a1bccaf42c00b99bba4376f590f23274cf1c7c91b0921a16ef091e1f31a26f8384520f4e022a90dcb524f1aca8c05c003b59d715f830c50392889381fa0f987ace8245f0f2a7c988f06064bb1f379bbf4246a814ebea074fca2d9155bce57e06bc3efbe045512343efbe2
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_13 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,176,348] 0x77760eeec1ddd83bbb177760feec1dddc3bbb477764ffec5ddd87fbb077760efec1ddd83bbb477760eeed0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077774efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,149,168,183,194,202,348] 0x77760eeec1ddd87bbbc777e1eefe1dff87bbf07f775effd7dddc7ffb0f7763eefc1ddd8bbbb577760eeec0,snapshot [0,149,168,183,194,202,348] 0x77760eeec1ddd83bbb8777e0eefc1dff87bbf07f775efec7ddd87ffb4f7763eefc1ddd83bbb177760eeec0,snapshot [0,149,168,183,202,348] 0x77760eeec1ddd83bbb0777e0eefc1dff83bbf47f775efec7ddd87ffb0f7761eefc1ddd83bbb077760eeec0,snapshot [0,168,183,202,348] 0x77760eeec1ddd83bbb077760eefc1dfd83bbf077775efec3fdd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bff077775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,149,156,172,173,183,192,202,230,244,259,348] 0x77ff64effc3dddbfbbf5777f5efedbdffdffbbeff7f4fffc7dfd93bff9f7f71eeec5ddd83fbb0f7770eeec0,snapshot [0,134,156,172,173,183,192,202,230,348] 0x577764eefc1dddbbbbb577775ffed9dfd9ffbb6ff7f4ffec7dfd93bfb1f7761eeec5ddd83bbb077760eeec0,snapshot [0,134,172,173,183,202,230,348] 0x577764eeec1dddbbbbb577760eeed9dfd97fbb6ff7f4ffed3ddd93bfb1f7761eeec1ddd83bbb077760eeec0,snapshot [0,134,172,183,348] 0x177760eeec1ddd83bbb177760eeed1ddd87ffb477774efec3ddd83bbb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,183,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb477774efec1ddd87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x3ae32be3de65138b8c6385dc4c5c819b0760668909b8d9c45c48dfa41c0c48b484685d543ca3a81d14710ea8a583ae1d8f7cbc18deb131c96adda6de1750e8ab760f99d29610b400f99d24e947490f5b2013ccb483a487ad9009e644421a9e425aedf16fcb891be5dd842790d48883a5123f7f1bcc4f307343e6c9b45d2220c848ba3b8a2090e1c1e247ef823bc1ba11407bdbd0dd45a422f8c84a193b8a7f48a022823f11ed4323731146fa4ea9c3e3bb1d50750a19dfc70637adc0bb9a9dd8ee075c118a2203de609268a9456ece46e1e86e9164daa6ef2de1690727247a3437f05d00f7dd5616ca0c0f798243801bf2ea6fd783dc48e17332191237b11a08c4ece8824de08a0eecb8111423ad6a6228799a7d38a3c48e1eefb5174b903122d20e4e7977c9b2bd6813209ba27893e879771b388864631d240b6a195e8fe5a00eb383dbd2e243c8113660930a8dfc6f6e201220e88f2bc3d6406fd4450e046fd2925efc1e5a5511ef1343a21d86f6b7cab2b3ae37eb7d2c801d6079c3ca60144ab2bde41608df4ef4b8629f41bd88a37dbc18e1f22e9f23c39e0bc2f20e8b785a41930744e321b99dacec64afe286fe11a109e4442814760727517dcc4e947243381d178a048fe0f0ed87686ff3ae87cd681374257f1ab7c534e444220891f1d20f407cce4edda6de6f896ec3ce3b5c79495fbf4ddd7123859c22444220891e71f18c1893130314c4c41f0477bcee262de063071fe28272098c7494cb9d705ed1ce46811af121bbadfa5780e3e9bb6ef6f596903923b59e159369cf5a93841bf91db0f2ada8eb84db5a9520861631d3b591f88f63f03c6b88940fbce657f08a1242e69a62daa0e1330e1770f94109cf4dd3841bf9bf29a616887683b08384cc37b5c1899c0e41bf8cc147037a16d43a212291ed6a4f8151f91a4c489d7234dcf89b6215e176ee7889bf2e1f46fc946dc0264cce2638a012e82371f0247b2393701b508dc2e86fa787c64c3126f3b8a5c00e136f7b809c0f39192343f49e32fb21b98963449b017d8e0283638f8c40590cb29ad6eeb84531a4f19d04bec85cde66fe0bdc8aa24841820bc86e3a088659b0a06e11273894e4a4e0c87e43efbe018f0c71e4ab2e792ef3b80831016d8b8c3f21bf0fba1b9381c1bdf11dace9ae00
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,130,149,172,173,183,206,244,348] 0x57f770efec3ddd83fbb07f760effc3fdfc3bbbe7f774fffc5dfdc7bff1ffff0ffec3ddf83fbb477760feec0,snapshot [0,84,130,149,172,183,206,244,348] 0x17f770efec3ddd83fbb07f760effc3fdfc3bbbc7f776fffc5dfdc7bff0ffff0ffec3ddf83fbb477760feec0,snapshot [0,84,130,172,183,206,244,348] 0x177770efec3ddd83fbb077760effc3fddc3bbb47f774fffc5ffdc7bbf077ff0efec3ddf83fbb477760feec0,snapshot [0,84,130,172,183,206,348] 0x177770eeec1ddd83fbb077760fffc3dddc3bbb477774fffc5dfdc7bbb077fe0efec3ddf83fbb477760eeec0,snapshot [0,172,183,206,348] 0x177760eeec1ddd83bbb077760efec3ddd83bbb477774effc5dddc7fbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,183,348] 0x177760eeec1ddd83bbb077760eeec1ddd83fbb477774efec1ddd87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x119d76993bbcce02efb7898dc4ded2c183821bf442281c946491de61c7cb6cf470e09688e035f04392d41690b8a1e51dc0e022474f90857889c00de66f5963049186e2c1a0c41d5ddd32259005d06d40e29e6238f1a29d613906ff17b117f7d2cd7251d274e3e9c8e0bf1437e8c512ed8bc85d49c85a46f324171f12630e294114bd7b5bcd238a5cc3821dc14470dcded70e61890b879e3cc4c48cc82723cf2902f342390705e62cc8de79dc3888db438fa2c94022f218606bc8d62f6dde0773800e46e282c611a08b2e1770177a4b5031242e21b8b18190219abe15e0503a73ce4e48f7ac928f82688472322c8ba91cb1902c611a1bf45a40994732770231b3f43b8215e0070164168d0e26714386af0e118a8051105d083247156a09f2239700387ce105a47088ee0de644a70b86410b83c2a8051105d0c481c7eeac469df88c80e0271f66bc7177b5bf410a87613908400e11bfc5ed5f47230c83801c505a82d20e744db17908553e477010a87543a7be95043c6a67509e42f1893845c00de66fb77e5c263010df10fa4631da095940f4ab99141c096a8ba2ff3ccd17421e2edb22099acc5b9c128d6f4b31520a2e899b1de2e807bd662441dfa70fb80adbc99243711743a2e0bf06f7c5c2e1b427cc99a4c745d0e096f0a6547018f84622243128dec468a01306a7cc9127822639894c2a2349b14ce387bc1be17131cf0463e11270e7888a451d62831c8cdbc657a381690b404f136f11047272ea2d2168132083e47120e04b5e286fe37eadda0f78e891c07953b91d70449c18e1f47b537674922b07bd1047272ea52a891e8820f9ef31690b403ae276ce48b2a257ccf37f10bc8405d3a904a014f991ac6302f6257efe3120b90dfa220891fc48df070b195e4b5838391973863886e12d5bb4cafe240e08eb84ed5191ea94207762579dc4720b51504a823891c3d31f38c941075c508714b858a0725a8d249da8e06ed0e0b8a8a1011213b5c8dc4491512bcc98a0845d28063a41e65b52c89bbcb4822b2208e4e5d45b507ade961ba7b8a2eb7e5755de62c6110448fdf0712383688224799326788ba59512d495e62f4f3277dbf6c774edefc9e6ab9c18a2ca93ccb8a3ccf15380bc50dfc70bb86bc1e6ed36f0e8ae0e1f81daccc83a81d127d0ee4228
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,116,122,145,172,179,183,192,195,210,229,230,348] 0x177760eeec1dddf7bbf57f765fefd9ffffbfbf4ff77effffdfddb7bbbcfff6deeed1ddfb7bbb577764eeecc,snapshot [0,116,145,172,179,183,230,348] 0x177760eeec1dddf3bbb077764eeed1dfdb3fbb5ff77eefec1ddd97bbb4fff60eeec1ddd97bbb077760eeec4,snapshot [0,116,172,179,183,230,348] 0x177760eeec1dddb3bbb077764eeed1ddd93fbb4ff77eefec1dfd97bbb0f7760eeec1ddd97bbb077760eeec4,snapshot [0,172,183,230,348] 0x177760eeec1dddb3bbb077760eeec1ddd93fbb477774efec1ddd97bbb1f7760eeec1ddd83bbb077760eeec0,snapshot [0,172,183,348] 0x177760eeec1ddd83bbb077760eeec5ddd93fbb477774efec1ddd87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x24888c04505f619d5ce1377be2e173ccec162562281104bec22110f1d53863c18df492d541276b3a6b801bc474d1122788bf474d2f70ce94122283a68cfa6acc9dded708b898b7a1d62c20bec21e1b438389b45f20f28ce8e4a7170f7ef88e72b7d2799eb14ca491de798353be73a78917cb7dbc22e172cb8e029c818eacd6e7c9e2792b88165c86a38b9c2193eb26517ac637d3c2e98f0baa3e31cadeb6fd46d0b0523d2831c8c9e2e0f6fcb82fbcce1f17e895e2191b42824e74b405b31c98c98b3edf017cb8451c5257870063c9bd7062788bdc3278653c977c0884aed17b98969e2de67078ed674d7003788ea849126308556dca490f589b0923c3e2fd0da1690a054f117049125c60f5a79a14dbe0e0f62790705fa64ec1fb7d30bc5bc41a076066ce244dc94cb1bf19d33078d5c2244828146661e018f36c26e8c53242cc804667581b41318464758865707b7c04919901d24de231e0e997b8e4d3201d82d0046f3723ac3de58caf58a559319412368e2038a898c3b03aa3194ec7c2aded6f84c2a2321790da1e42db0248bc2e44dbe9ddd1d34ec636810ccc81680e365bc6f83844b6659f0f486eef758532789120f0b393176960c7582e392bdf2648f78b0dcf80bbda8656eeb83cf0b6e7c329e6aa092f7705d65c1f34f1276f87cdc4df6f1321941e747d36c16a4b2a2f72814b5c3d20f9b77a0d48900f98749bbcdd44314ce18da49123e6fe2195bbadf11c95bd0b7a5b50f2876c2439b1714b7a436858d17ba134dde8354cf387dbe2448218863c3300e9c79639732071a07cc3de1d22f73751ef29a224897683a49a224891f37adbf8df06ee96348902f76fcd1046703344dc9bbc5f26ea0ce8c4a767392a2f8e4a27f0c80f38794e20e241ce5b8e611251a830ba01efde7ef88e7227d29c949ce4a3ce1e52c98be48bedfc37a1bccc8c6389ce77e8c4b43107cce748829926fb77a5c22e1770b1c005f22f72c69164dd419d21c9634de6de96fd0bec74d39c9928674b521bf88c38a4e006e217d9bd01ef4593750675c22e05ef59c0076b8e907ae38a49158f078112a4c619f6fcd40e9f20cdc1899d64c65b90cf84664c63aea29cb824c67856ee77e7be0e029d346fa22c8310cf9108a074f92c6c380f0b19f6eedb9f47585c41f37e6884
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x1141d8dc40dda79486d9ec4cc47ab963035acc4dddf09abd83ac7b6b701ec4dfcdf052849d0cc45b2269c9e049039907509e11bd3069c9f881be92c606b4e94e206ed7130bbecaa658d765bf9be0e1fef8b79dc1a83620e15e1060af24312170b8c5a641f0b19064393b6f1b50b545a9a240450772e0d4312170b8cdfa6230f3223367488c61710704572e337c1bbc5971631b78b0485c225b898e2026e2cbabe06209ad0f296c90622db2cb964ca0611412bdc404dcde74d5a675c26e246f337e4b643102d518ac8481c90e28c7062062b22420e0b8ce206fd0c2a37f268a3723cade27949d9cb4c9bb19d11a59655f0af037026349bb46e3698cc1ba8df00e48486da646e6f3b835c2cba9124096a33a98f22a112c4af1bf93451b91e56e236c385837f1141e54c1aa3a1143ca77eb06546e13449ba8dc27df0e63cab044394ce96dd31ee16acb0ba174e98f47978cdc1ae266f5b7dbc22e0028c8ed674d6581ce4bec36810cc1914569f36581ca913675d240a8077dbc1ee1752f51047823a49ce9402219df9131c96a37c1b4087d402b3e3211dd84622283a6adb967c76732108c4451c1edf942d89284d13b3dd549290b63ae93c046864e90242da3bab6358df0ff7d3c4883231c5e0fbf3e173e47873c226d807a03dec8c3a69ce7837c1745722a1b781f31b417e9680a0937f97cb84476b3a6b801bc4cb93a28f2a6acb2e83242e048e66031252adc188946de7122188b8a1d619a0cc8b0664f7113768e4610f8928cc8b2e85c71a85ec8b25970da1c8dc50df90cea3887392fb17c9128c8c638ac9a0f88b244408778a1c41df936c0ba8739786b1c77c4b790dfb30e0e07457063768c7062447a22fb8a1bd6199bd5d96ab080d697d843c368dfa702f85c89637c9c443ca5f223f0770674caa441b73cec6a07ded17e91064e03ac1e0844833ee0f51f4e4c245240b78b778c9dded6f899ae7633aa1d6112a76344a21c4ec68b2deb1d537e636886e189042bc44661ad421b87082db2cb964dc48e151ce868a74a5a808546d1c395930c9c3c01dcdfc3880c48e46503a78b83dbf237f1be467cb2e37f6fca1b862499e0da0b8e2303b1ccf16a0b183aa3880922615517ad416805f20ec3188923bd6dfc70ad3c5c00e114ce8c48e46700278b83c763
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_14 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,149,168,183,194,202,348] 0x77760eeec1ddd87bbbc777e1eefe1dff87bbf07f775effd7dddc7ffb0f7763eefc1ddd8bbbb577760eeec0,snapshot [0,149,168,183,194,202,348] 0x77760eeec1ddd83bbb8777e0eefc1dff87bbf07f775efec7ddd87ffb4f7763eefc1ddd83bbb177760eeec0,snapshot [0,149,168,183,202,348] 0x77760eeec1ddd83bbb0777e0eefc1dff83bbf47f775efec7ddd87ffb0f7761eefc1ddd83bbb077760eeec0,snapshot [0,168,183,202,348] 0x77760eeec1ddd83bbb077760eefc1dfd83bbf077775efec3fdd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bff077775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,59,157,168,183,194,225,306,348] 0x77768eeec9ddf83fbb8f77e4eeec9ddf83fffaf77f5efec3dffa3bbb47f766eefc1ddd93bbb177760eefc0,snapshot [0,168,183,194,225,348] 0x77760eeec1ddd83fbb8f7760eeec1ddf83fff277775efee3dffa3bbb07f762eefc1ddd83bbb177760eeec0,snapshot [0,168,183,194,348] 0x77760eeec1ddd83bbb877760eeec1fdf83fff277775efec3dfda3bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83fff477775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,54,119,155,168,179,183,202,244,348] 0x77760fefe3ddd87fbb077762eefc1fffcbfbf4ff77defff7fdda7bbf07f760fefc1ddd8bbbb0777e0eeec0,snapshot [0,168,183,202,348] 0x77760eeec1ddd83bbb077760eefc1dfd83bbf077775efec7fdd87bbb877760eefc1ddd83bbb077760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bff077775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xf7b789b8874d64007bce949db4d892d515089624886e96989e1437326d91284858d17b867486e23d92443dec8043326c779dbe2e1f70983de4a3248b7f46e67724480a2c50624e123a1c9e42f164e613ec51625212393748d01c00dd1ef8a07c487ac6e9eeaa5da0f7eef3857c053b91824ec6dfd1b9c2d46fe5c60e08ce8e6e37d1b9f10784c9d3304f0ff7e7c2c6d870b965cb263b9220c6863330f4079a1707723aa11c8bda1e5df99724b8a1e60f2efd4b6448d2349c206385da1a49288465c07df02d056724940f5924783264d11a0df4ec6b41df9ef9446623238b8ce83ce1eb858b3594347722510d25c663913cab2c8eba758a474279bd29d0e1cefd77e9be118507bc5f41af0d68ce84502f20d61640b181ef42227350645b40d66e537750614f198249227235790ce86601ae4e751dd8f21ae3806f689229e14e018bc67475edf9efd77511c943707bc6744ef1eb1e90ebcf0512eb3550bce1046e1cc83de85e134f120bb44ffb9ef1996c9be03990704b0831e18c176b7f084a18f278c631be02ed3cd44ca25d1645219f29755b99ef5b7e9bb4df4f06b79e8ae6d42d516989e33b8091d15c890121891c450772e0d2e337e90c485c419039a9b9248b1dd6a88964424190da62d417b16310e4f0537586b8b824912351c0072a4851979707787ba8e0d6258c4131a84f418965cb54de92c11390710420322515cda85aa2d33769c504ed92d51509f645ea131e66491baaf017834b2e5931251c404dcde727843aa4a33b8074d912c80511a784cd090a47f13c0b6c1d345e917f79d33a7909e938c8491e0d5d544d6a074e46f489d03ca11bae3147f755e02f098c409db25aacb964cc804544d5a674b2e59338809b9bcee0d713267438698f18837adbccdf93789b8874a306924096a8a844b21ba6789db6ef1c5d45f06a4481d7895e1d20e69cdf775be0e164d585f15e20d7963035ace91b9bd666e5bb0dd321983841c02d1874c63dbcd9ab4ce963dbcc4dd9bb03581cd8f7ad91b60b1ede3eeeb84dc2e2f90c3038331e64ec2798f306259732c8bb4e203a51d159644810e9ac7937747d7101d28e8a1d365912056629d04dd88c77c1c074e6b27439af2058f26ec3a686e23507344b24ed12bacb93762ee2d770bb7c1be9df1427a0c4336
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,168,183,194,206,232,348] 0x477760eeec1dddc3bbbc77761fefe3ddde3bff07f77deffd7ddd97fbb1777e2eefc1ddd8bbbb577760eeed0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83fff077775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x6f122a9130de245e12aced7362471932496f36299c2805178b4c79490bd9aa8f49a919a04d2840e2470b379dc2b50470c61bc3a4500a2f3833c1adf0273ce6e7175042804ddc4417a59ce50fadb05bd2d4b83649024707bd40264d662efb4e6437d1c8874d3627394dda23167a1ef7872c4c3de444e16ef396f4b5279a2822931c52c4c8ce8ebe9cd504706b7c3be925597d86749f60f79ce4e4b0cc4181d7c8ceb64ddd22308fd08b7ada6c4ebe467de76fb56f48666d851e936275f4466f3f7c45766d2424136288cdef326c3ca1e85041237797c072ed91d88b6de86ef176c8fa5c698e16bb7c49a718c26b4bb430d13288d09e01d20e6eeeb890a0144641886645ee377168d636b1343306acde233a2fb323c9405f619d11d88ce6d81791ce5e701d46ef3753799be26298624aec18621e90c6e710c08486f7b80bbbb63b9ce5bacb7a5a91881698a3f43906ad3a6f38994a730899093b9c6f7b859bf3de741fd41088cde5efd785d0c485c278cea132898d2d503a232025a2e30641c2be1737526c5c5099c48aa13c47d8311dccebe620de6282119c4db9932cb0c41c521c8870463cb4c4f0b75b85c7733afdcf8c40f59b9f12d0ee08ce4f0873494074b8f8085785dc48e18dd56be95e45c62d321890b89943c966344d110af0b9f03c50dde12dc42a47218f5793889c40e1f6fcb84caf21c90cc091c47c0f787a16ca39531ca7d892033a3aa128865eb3d39b98277d28ae3af4d8567bc26df02cf4bb2601e0befcce729d03aa1215988b41991b6989285c92e28cc43cc4fb393b698b925c5197cd2d672b314f51d50bdaf348fc215d1e6b19ded70c779a1e57acad50ebc5c92e28cbf7c1bf323906404d477219807483a2cb279a123596449c1a287a2e7ca542c81ba8f52c97627c6fee7ca546591ea789147edfa9dc91d638f11408ca37e49ce0bef6868a9c81193ca5e3c5da59326ed63d0702d10ba9377bd6df051f8ea86012510d1787fbe1ba7090ce0308b3101ea5c3707f1c91d50e644f031047787ac590391f13237f1de7b6f1238a648e23e21b940a9e123b6fce6347234f091d891dbe04e991d891c732e05bc2535a1ef2d721883a21d32ed3cd0b6859022c2cf8b204458ef06b0ee48bd0d387bf87fbccded6f877d3c1a3929824944763
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,31,137,157,168,183,194,195,240,348] 0xf7f60eefc3dfd87bbf877768eeeebddf83fff2777f5effc7dff93ffbe77f63eefd9dddc3bbb577760eeec0,snapshot [0,137,168,183,194,348] 0x77760eeec1ddd83bbf877768eeec3ddd83fff877775effc3dfd83bbb477762eefd1ddd83bbb177760eeec0,snapshot [0,168,183,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83fff077775efec3dfda3bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83fff477775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x246a338b5cb266ed0c606fc7735936fd37e5738378cce164dbe0794bc7943437e7a041a468a1e725112350fa3450c08c150e2c4c42d86b05f3bbf858b69ce246ec23d26ef797c05df932d446463a45e26a0e2e47e0f448a8462745a3f1d78e8ab545a641f386a5b638416b94346013afef337e5c07de7c1a4ee44b41a298060c858c22c11549ab06965912883d030a0d611560f90705932954c4075fde66fcb80ab2e50c9c308b10706f5370937bbcc38dc8085f306285b476c8f5bde6d39e6073b33b8e40e4517a772781a1c85eef3caed176d33c590378b29a6764d5627ac9b7c044542993c3827bcce1aade66524b7e0beeef7ebbdae0db6a16a8b4c83e289ce948b626e13cc744620122a76dbd4dc2aed079d4321eb38b8ce8358f292513ca4b08c9d3c6a89f80fbede0c713198818719b1c5c9201eb3cab8809b8e203a53d89636b1365357683ce71b0f5b8816cc9db4fb6fcb827c35e246f31c403921c8091447eaf84551631b561e80f3bca49dc6153aa1b89155beddd84c80e2e1e71792c137c1c4c5b32371b4dc40aef0bc84d68407107123859bcedf0b7a8c415da83170b26789a90f79282e711bf8ef7061c401ac425274c6fca054266ec066088c58f16a93a7bf2e221d1516c37e464988047fc2e9b141e1402392255937535b1cb9ba3de5bd4e2ee2637a8c41c3ea3f12803de7733a5b840674f12b976fb598a8dc26e9dcce65374e02f14e64c88ce226f58ea81ef24891d91b89d06ed06e89401af248cdcc9e62373991c8f80bbcc6de212b889be53b98df91311bf59721285f02ee2d326ed64d75531016d9bd4f35790a76e13d09243916dabb439271721c9c2046917d477b87dbd6e0c6e5b85dbf40db07bd0e446b0f7917d0bc58cddd1c94bb4b2e593576863047d25007bcec685e4f0a74de425ae18c11f56c81af2d50c610bdbc7df6ef7abe037e31d1dc45f487222dac105cc590af86ee90702d06d327ab751c52500a7406185a63761b890705763cccc737689bb2c806be6c51f88ef38b87508dc64618e8ebc2210f79c95e14b6ee29710372dc1bdeb37a998a4483b19c8d6588322780e49699bb447b13716cc3ce1793c85080b04c470e9072588e121f14b14091c2c00f4876c840e246ed3859bcedf06fa7835477255ad321bc33a
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x3928cc43ca39d99097156624a01988798b5c1c10df18e864e710239088497432790b6ef37dac9e0df070b7e7ba9e0dc8063e83310f209766425c52502cc53d50c49a6a7403cc4a0198ac6cb663235170df944e73627db11c4fa7b766b70b13a109e7c971237beb2e784311d3d49e3de1efb7752a521101e58e4ea273af6fcf775bf5e1cbcd18a039943a9280928b635ad92dcc5edfd50321778b61e6e02b2c072a1c285bbcd37e65c92e28cbce8b7334f54dd139c8752f6bcd20c6f038f82c64e181e419892803ca4943860794e8bbf32f68794e4bc05defef6b79a86f2501251e0a9d723e2174e4b72f0dd2739659334661c278440e26dfa6f7b80ab2e50ca15c440c9e392bd1835cb2c5821c5034e4a2dfa2c6539d34d907a75f753bdedf9c808e4b1ce9a6ac67787be5e1891a48a874b317acf89224810f5ac137bce3370f9d749a223250d1204e96741250701d89c6330e69724e8272379aacf90e437e1102cb3775bf5df9a8056587252e487ac9025c91a187908e46203a81d2e3e02203b198ccb924a0e09efc95e25bd7199ce89285bd0e696d511847259637a8c40b2e1106ef37e7bf5e1f275ce965da248ac10b681d15971724e825da0e8acb10e5bdadfaefcc8e41e564bacf965dbd279a3820c40dea3a591c83ca1e446a18837a47734ed88d08d21e5990325d8f872718a1c10b684720f2f0c4b9247d19787991a82f60e68bb864fbed27db30cf6ef12384079b79bbe0a3d128193ef20df2f0b237e8dc6421714941c13def6fe26e8b2c6f537096c8a273a2b831bb4dc23a092451a837e99e70bb799c545b3090e640e205cc21016083a4289b355081c48df00ce83ca63a12188ec9a28dcdeb70b379dc19a528c80e8b5dc6f56f3167c9db2c60ec0b11bde719b87cebaf0759f21c8b6858c18532c53b7bb8def6fcde0e4672c61dc4ebbbd6aee2c10ddcf5b439223091a3300f39c943d7bdab97a17963dbf259f276c9a2785deb6f3241e4444392cbb7c05b42c606bd658b044edeee37bdc07500a2611184810e907353b6f3438bbccf8904727848b40b444d1597276f779bf2517888072a2f725b9dc8b1a345169cca472bc2b719b73deb6b1b5aa21c96581e739287adbd4dd64eda7877a5bf2de6701e41707c22c41c37e7bdae1f275d13088c
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_15 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,59,157,168,183,194,225,306,348] 0x77768eeec9ddf83fbb8f77e4eeec9ddf83fffaf77f5efec3dffa3bbb47f766eefc1ddd93bbb177760eefc0,snapshot [0,168,183,194,225,348] 0x77760eeec1ddd83fbb8f7760eeec1ddf83fff277775efee3dffa3bbb07f762eefc1ddd83bbb177760eeec0,snapshot [0,168,183,194,348] 0x77760eeec1ddd83bbb877760eeec1fdf83fff277775efec3dfda3bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83fff477775efec3ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,138,172,191,195,348] 0x177760eeec1ddd83bbb177771feec1ddd87fbb27ff74efeebffd93fbb077761eeee3ffd83bbb477760eeec0,snapshot [0,138,172,191,195,348] 0x177760eeec1ddd83bbb077770feec1ddd87fbb27ff74efecbfdd87bbb077760eeee1dfd83bbb477760eeec0,snapshot [0,138,172,191,348] 0x177760eeec1ddd83bbb077760feec1ddd87fbb877f74efecbddd83bbb077760eeec1dfd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb077f74efec3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,78,116,122,153,160,183,192,194,348] 0x77760feec5ddd93bbbd77764feed9ddda3fbf277775ffefddfffbbfb877f73eefd9ddda7bfb1f7760eeec8,snapshot [0,78,122,153,160,183,192,194,348] 0x77760feec5ddd93bbbc77760feec9ddda3fbf277775ffef1dfffbbfb977f73eefd1ddda3bfb1f7760eeec8,snapshot [0,122,160,183,194,348] 0x77760feec1ddd83bbb877760feec1ddd83fbf177775ffed1dfff3bfb077f62eefd1ddda3bfb177760eeec0,snapshot [0,160,183,194,348] 0x77760feec1ddd83bbb877760eeec1ddd83fbb077775ffec1ddda3bff077f62eeed1ddd83bbb177760eeec0,snapshot [0,160,183,348] 0x77760feec1ddd83bbb077760eeec1ddd83fbb477775ffec1ddda3bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xde6123d0e1c1859aa6f13c248f0ec22090e1be95b32d31608b26247a2510e1be04c686d96085b46de1c9de681e8baab2c83fce0cddc1d156ccb2e6388e9164dc2edf06f8a0c49bd38fb799b68b2e5931724b8b1de4ef87943565c58ef52acc989f41bf07fb833bbabaa87f9719bf2def6fd37a4c4857926398a048f0f2a2511109db4cf11c835f066ddfc7e23bdc18df88cca12ccb27846f493781fe624388091e1e5ded22510bc6180ec123f7e474a3a297243ca1e42f687a0b92dda65927d1c18ddab9993cd65dc44e18efd77c47122392bc8664f088dfb769c4072523f2cf965d0693c6a20d1a24728ef6fd4732db14ed87fb833bdee226fc782eb6659757b137b07043943787041fe4f521c13c71c04202c1b7b4f012429d783fdc19dda2bc8b6c870de670793803820e6a2510e0f08247ef7b7c11de2391d2d40ce2630c0df844348783118e94124ba8e5a350c75062468714b8621fee162cb94a81e46498890c3038259c895d10663e8ef28253d45daa3f0798b55bdabaaf0c6377c2c0ff70793d509259707fb844c9346813453e837e0ff70677e8f0921e90c490a9cd6ed46ed5e29e36da1862c146421c308a167ca14e116f303fdbe5de1f06b7f11cb0d692703de74d45536f16cc60239286e8ea84ab24e12d51508961eb0be20d8f713341610b21be084d41a9eb67545bd43020bcf71e1f224043c3490f587a0e644af25112077da1991859c5c8f673910f12bf7ebbbae1670b8bf45011228c8c6624db99a330ebbc8d445e36a07607272e817216448aaaf6294c76885e7106f6b798b76e261808e948ba1da2d90bfd47b3cb9e35eb707c2da36a0631bb44461c5d3c221f3a526c48ac44110f6fd1174e20662ade848a4afe166f3b7c5c2edef2351658b661be5790b408ba44b12d785dbf21b218e8442dc750d220cc1a60518e12143d08832511d04c7423223f07a0e46cd6e039d437e5c05a4c32210a67112e487a03cc343199f04d682b397851c9cc744ba8529d060d2df959897259108a70f407986664fb1290eecea81e439b322114e1e5dfa6fce0d25ed3a813ec3b072723506bc6389bddf0226d1069b14f5429780f498598efb779a7100f31d78e6d1f89b4cd3463030a0e487958f87b732713ef7c11f88ef5ced64c75e39b71038a69d7
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,60,92,134,136,141,155,160,175,183,187,193,194,236,348] 0x777f4fefc5dfde3fff977774efefdfddfbfbf9f77f7ffef1ffdebfff777f6eefffdddd83bff977770eeec6,snapshot [0,92,136,141,155,160,175,183,187,193,194,348] 0x77760feec1ddd83fbf877774eeeedfddebfbb9f77f7ffef1ffdaffff377f6aefeddddd83bbf977770eeec6,snapshot [0,92,141,155,160,175,183,187,193,194,348] 0x77760feec1ddd83fbf877760eeee9fddebfbb9f77f7ffef1ffdbbfff377f6aefed1ddd83bbf977770eeec6,snapshot [0,92,155,160,175,183,187,194,348] 0x77760feec1ddd83fbf877760eeee1dddebfbb8f77f7ffef1fffabbff377f62eeed1ddd83bbf177770eeec6,snapshot [0,160,183,348] 0x77760feec1ddd83bbb077760eeec1ddd83fbb477775ffec1ddda3bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x30c26e77bdbe04f1890c8ec9e13b1a7337b5be525007fa13c7724fa1d78656e1b50310c10ba4762e0ef2cb92f4642ea0e4b6a1c50e011d8b6bbcb4f1a7d86fc618b052d046eea14119f08b799be5e02b1186401fe0e2b6f2bb507e46a32cb845bcc4edd77a13cc841918c7d6cd7361868c2c3801be3b187f86eeb390ff70d5e01bbfe0f22208be32318f8715e8cb2ede7f19b7c1bed27231b58c8a064f507fb7d2732391a7303fc1e04d4a15cc301d423e11dae703146ed36f1e6a31818a0df86861fe99e6eeb7e9bde4ed91f83d01fe78f3c218c8745393b769b787040ea88903c8c930ff427a6494b81848890bda3330f22ce5662a098df8790f2a47e3210ed2bbc72a0ff2c98641c52e18eee89b82377bcbd2e0e0b8c1bf07fb7e5bf44d8a1288e43304d1079592e8832c00fc04c35f8627a917899bda4ef8f590e03300ff6fa6bb5484b9c3de5eb1c228fc477a16d09e7bca852bb5be5de6706160c5b22db0c71e6ac8ce03dcec92247678006e8b6dbeddcb16105dc48f5b32799918476de721c9e161b622636a90e05b6de616b86fc74b30c1edc3fd0621c13d3c760870e150e49e2448f3d49e583fd498a3d13721b9c48702711383048f0f3220d0fa5dbdf887f8941c07a3d18446ee19b38406f8ebc232e0cbc863e9c3525007fb827c2c18c36d1e43c22def6f8379a1ba2e307f838ac8c62b123c8ec4673951d15c18dda380073438af0123e1372188b4c5a227d03fc75ec4e335b86a48923e70b2e79bcedf06ee93e847cdfa1c443a64762ed07478895da4380cc8bb485d247176c91e31f5b321c11289f45b31640dd5c2adefefb77b5bcc99e116ce6c727438323d8c48944da91a5c41c2a0df1d2a64c2434de705f799497247916c647be05a9a7d0c304720ff176f7e91f88ef3ca60cc7734fa176c6461fee0ca6f03748573a507f88fa1e53938c50c849f40ff0cc43cbbf4de5c7d13ec763317ad049401fedf2ef7ac1230b633123e92f4796ed06d964c5c12ed471836c332378965c6021fe2449150665bb4de76f1d0e05c50f307943fcb31df6923dc1874544a6fc77705c10f00798bb449130c07f91a0c930f36f79413bf44e712803fdbe5de7efd59646183a50794e8af2066232c83cae0c0ff6fcb82e48f44a2209b788833a29c9c3c11de
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,149,156,173,175,183,192,198,244,348] 0x47f760eefc3dddc3bbb477770efec1dffefbbbef77f5fffcdddda3bbf0f7779eeec5ddd83fbb077760eeec4,snapshot [0,149,156,173,175,183,192,244,348] 0x47f760eefc3ddd83bbb477770eeec1ddfcfbbf6f77f5fffcdddda3bbf0f7761eeec5ddd83fbb077760eeec4,snapshot [0,149,156,173,175,183,192,348] 0x477760eefc1ddd83bbb477770feec1ddfcfbbb6f77f5fffcdddda3bbb0f7761eeec5ddd83bbb077760eeec4,snapshot [0,156,173,175,183,192,348] 0x477760eefc1ddd83bbb477770eeec1dddcfbbb6f77f5fffcdfdda3bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,175,183,192,348] 0x77760eefc1ddd83bbb477770eeec1ddd87bbb4f77f7fffc9ddda3bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,183,348] 0x77760eefc1ddd83bbb077770eeec1ddd87bbb07777dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,183,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077775fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xe0f71337db72f1239dc8bf48a84484248bdd0c4277acad8961e5deb26c46301bf0cdb6c18adbe223b21c8f323b0baaac23799c26aed169a198b8c1d14248e3f5d24e7131e125bda8382c026483b4c486ec389934e992424b891bde22a8be8dfe9ce5846f4b85dc051918dce0c45da6e207349030921b9932540fbdadef1cc8c5e9d063c11118cdbd63b59d70f0a2f82f912343b01d583e131c96a5fa8495cf0ee44552262c1898fc1eded4d39e1bbe27869c517189d063c319b7acc4f503931e12448ddef70bb7e6358e03efd26a4de21be2db967c8ae45413b499a8d45bb0df039a3185bd168a124dbc83838816c8b2299117fb799c2e627a128b5cc8043832a8e8ab643aa133498fc2245d12bc3fca3218541f91a8b761be38c845076b0ff131d6ca2314de123d0e07453bb19096edbd63aa338f817c22e226f79eae75e25d12bc9b68d45bb17f8bf507e3a296d09b64ba46a07f9bc4b763012c10e4a1e823e37693be8360d69d789f623f64e1374f1a590304ade8f6e392e1fef583fc8d13129ce4e4a21ee02a0f16082f6aef6f3f85dbe2e161d503fc5fe10f88798cc48558236f0bf55da4353881bb49e30ff485cec675483e281d5e43a2e0bd7b2bb9bd684b41fb889bdee1512d43fd0b144d91f93d5c0544d88a06f6754e05b2c992e4b50ff38c8eb874d5a99dcb85dc056400cac3c8ded44a9d53817c315959d8e0f907059317c9b79bb44f1a7003fd3525aa1d50e4fc0b0d7aba83b0dfa191b6d0ea81fede66fa7845c3e1ae5829bb474a5c6131c96a8ba30c22a112c61811408916a8e323b5d2ac6e69ea25aad6ceb84ba0ff705f89889625a87fb799c18e1f13803aa1e024887f937a5eeb9e1cdce641e60f02739ef2b2b58dbc58b821e00f370d5121bf5907ef363a4e34a52c329121be2e029d34e544af0ff11b88d67322371bc5c00de23b5f04c380a143129dae41fbcde02a24172066c8351cdde4a8824eda350e64700b9e0ddc99320f799ef37831bcc6e26f0cbdc4af0ff36c03809e34cb9daccc064c1d2189438045486532c2957c4ce02a1cabb4db0991276f799bd6df68c9c9c037d1bbb36cee47631bb9d7140f0913e50dddeccf452e08dcdefaa06df04c8787bc3f25787fb7bdc2ce0f2cb46565c96de07553b61c20e026e59189f6
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xb9d26a838a45b6de17503de7601a6a2e9bb45b917eabd469b33c45f57a033ef0a31d7063889bf89ba193140a1efde66fa5b565b9198acc563307d22b0bf45f276078f1e0ce08a1878f3c216f3c2d17beeef7c276022b1d8033e5d44d36f345fa2f9424978c6d04566eb96e4b6b1c00d9314135a991de6ee9f7d28ba1be17508823a430170f86d05e31c79374ec1c228e286713cccc8625a2e88a1c1e50c13183361992190a906d067fe17384dbae61526370b7859bb9dfaef7b837be2e0bf01239499e9039d8c9b8b6e1d818eb86ab5425ac3120f82314e792d59262613af08c63cbc1a4f52dd96dc63a25af0d78885dc0fd87e46ac3466ef074590173c39c91d9e42b722fb6f3d12087211d8ec1e96a3fbaaac237988d11328965718f21def12dc95675d1bb8890c0476b1bb97d8bdcdc4e261d356a48aa45e6f796d45fa638a242124c884390798e20db062b2dc8becc4b0dfb1596f5be239ceed384c9df44612416543a2627adc891aa09e286f78f1a1b627ba2311743b4baaac23799c2ee09c85ccd83b631c1dc898ec9b5959288e465c93ae8ed8cc03b01d1723387dc13e1331e18cc890af1128a0c88f4baa99384686461db22a112c3b6e1f7131897c1b50828256b6b5364d928b862b2b31b98bce9a7395086fa78443587949ca8380b4811928413e8cae30a12dc6306146ef22310ae2340c08670db671f22621c836cf2150828259261b622621c9e42c93268f0d6eabc31ded70b9413c48255ac2116d3381c90e299bea09e2441f37c175565aa261118e1b65aa7a9420c881bf70d5bbc31865af0bb7c1c4c30a5d55610c4f45b22313e88bc0e4a798e54c6d2ed0c714029d7858c2944ae1760e06fa5413c1bde79931bbcb78deb6f83859c135bc2d211a0614504dd54458228649ac21eae72a595a741ec4c9329c88d1c1d1bc794b12d4209f4e0d928b7611de277b86cfa2a10504f04f899c18504f123845c1a30a0d637e41fb11908b0c2a76b464b23d8c48c91bf88cced69ea662a7a88f61dc2391c5de42a149ab31e18cca1c50393266ac39026ac2e1b89c4ce09f0d663dc7a1d60e89b60a072c621c998bc2ede792bc9407721c10890c0475c3a68ddc6e62243011dac98e2334f522a9b8909247a37118ccc4b79037118f0444dc16f586ee373
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_16 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,138,172,191,195,348] 0x177760eeec1ddd83bbb177771feec1ddd87fbb27ff74efeebffd93fbb077761eeee3ffd83bbb477760eeec0,snapshot [0,138,172,191,195,348] 0x177760eeec1ddd83bbb077770feec1ddd87fbb27ff74efecbfdd87bbb077760eeee1dfd83bbb477760eeec0,snapshot [0,138,172,191,348] 0x177760eeec1ddd83bbb077760feec1ddd87fbb877f74efecbddd83bbb077760eeec1dfd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb077f74efec3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,20,24,78,81,100,126,155,168,172,191,192,217,348] 0x177761fffd5fddc7fbb47f7f0fefd3dddf7bbb277f76efef3ffddfbbfd77767fffd1fddf3bfb1ff764fffc2,snapshot [0,126,155,168,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec3ddfd7bbb277f76efef3ffdc3bbbc77763eefd1dddb3bbb077760eeec0,snapshot [0,126,155,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec3ddd97bbb277f76ffed3ffdc3bbbc77763eeed1dddb3bbb077760eeec0,snapshot [0,126,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec1ddd97bbb277f74efedbffdc3bbb077761eeed1dddb3bbb077760eeec0,snapshot [0,172,191,192,348] 0x177760eeec1ddd83bbb477760eeec1ddd97bbb277f74efed3dddc3bfb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb177f74efed3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,138,172,191,192,202,236,348] 0x177760eeec1ddd83bbb477764ffed5fddf7fbba7ff74ffecbddd8bbbb477761eefc1dfd83bbb177760eeec0,snapshot [0,138,172,191,192,348] 0x177760eeec1ddd83bbb477764feec5dddd7ffba77f74efecbddd83bbb077761eefc1dfd83bbb077760eeec0,snapshot [0,138,172,191,348] 0x177760eeec1ddd83bbb077760feec1ddd87fbb977f74efecbddd83bbb077760eeec1dfd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb077f74efec3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x1c322589b27602f398344622284571366eabc44e18990b890e13393c1f58f0a184faa2ef7be8babaa990b873c2245d22b91c62343ca9d814029bb6ed31c44682203b01d743e7bccde738421883a483e2c98b64ddae286fe3835c2e6f122b9151c5265307a13a17338fc47793eb7331e38ea143e4f326aa380e4a1eb1a48965136b4124a6fa4f2c4d51123274744a58e18f1a9b78b2e64ef08b7cb4827aca304e4a1f3e1cb228448220e2037898e21e84efac98e74f0d392ac9b7d222010f31c43e67833b00eb04dacb150ff1053eab53595979f873c22110087ae71bdfe173cccc0a48123f51f444021e0f987adb7934e10f0e937e9bce4e808a043c24ab9f19907503a439d178d43022010f3d604507833b00eb38441c541a1111b79c1ee244d845886f14d693cee68a1f6d471537eaf0742526d43e6dbc59588a0cc83a81d23c2843c9d0595f1237adbe9def70fb830e006f122b91506255bcace51c68ae453b7e43d68ae44df0f7872f593928da0ec1c314f70da1376725df4f0b8e7234518587a2e669ee4f0287d17c7600f7acb8616849dfa6f94e547251a18cc492848e59c8d2468a87d8ddabc0df26ea0c085f77782f7af0d7453ea4dd5bcee677ea9f43b02c9967dbcbdf098143d63491a2dd56e67c39dddf0690fa609b9f5ce99014bd454225a3e28f683e4c821b88be3860be4692b2d304ac2068a34de16bc848828728f8c72b7ebc50e0d2cb4c1234d2f188dc6d046822b2cf8bc6760dddc79639773a3cca199121bdfdfab74c6d019a3ca931b85bc2c247371d66232f3860c145fa1d25a04dd37d248542fa0d4bce4720e90bdc5fb2261c142e0c491cb2192c3cde3c2c9ba32121265e74f7278b80f73a59706d8dd8432583c72f797c50dd0ef8518a2342f3a2a297bbb9e02efc965a1ef300ac4d352605df2925069a3451a1a7b898c2244dd98243de491302a29ce4cb39e16ef97816f6c453a1f53527120f587a08d09e217cefcb80eb395bc9d343d0af58328ccf772b2e0ce26a20fa85b4f736a4b6a4c61122825bf3ba5df2efa780bbcf3008d14686a0c3b0472db87c41302acc5632875e168d2514e85f33007ac5fa2f75989817817be5453a17c5ee2fd598bc08eb847e45d26d463e5e719991f83d70c43b8273512a660df970fb773c05
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,126,137,154,156,160,172,173,191,248,263,348] 0x577f61fefd3ddd83bff077778eeee5dfda7bffd7ff7cefeebfffdfbbbef7765feeffdddb3bbb477760eeed0,snapshot [0,99,126,137,156,160,172,173,191,248,263,348] 0x577f61fefc3ddd83bff077770eeee5dfda7bffc7ff7cefeeffffd7bbbcf7765feefdddda3bbb477760eeed0,snapshot [0,126,137,156,172,173,191,248,263,348] 0x577f61eefc3ddd83bff077770eeee5ddd87bfb87ff7ceffebfffc7bbbcf7765eeefdddda3bbb077760eeed0,snapshot [0,126,137,156,172,173,191,348] 0x577760eefc1ddd83bbf077771eeec1ddd87bbb077f7cefeebfffc3bbb4f7761eeeddddda3bbb077760eeec0,snapshot [0,126,156,172,191,348] 0x177760eefc1ddd83bbb077770eeec1ddd87bbb077f74efec3fffe3bbb077761eeed5ddda3bbb077760eeec0,snapshot [0,156,172,191,348] 0x177760eefc1ddd83bbb077770eeec1ddd87bbb077f74efec3dddc3bfb077760eeec5ddd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb077f74efed3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xdf927137f05e744df06de975e31103c1513689517d0be03574854e221c976448138b9b98b4471fded6ed3857c3ee280d1537a8854519d6143021e719ad4d1764c2595b1e4eb89c838f9c05e6275d5792ba93ddbbfde1a723857bdfa5ea7d53dc5db23908d03824c64e4476cf0673d4689319e3c9bbe18eefd4301c10d1867e8ec783901178f8803ac33013a0f062592f1a86387bbde4e4179f857c1bdfaa6e90f24723929ce0302310240ac14e545fe8ef6efcc0247e2222370c8c897649a2ee1449ba31f2c60e4a48158291f8e55754dfc3db38a5c2db9d0df86d1c48e0ca25c96c72a582a721176601e116fcf7c2dc043cac01b683010b0057d06931c500b751e0bbb039eac6c69a49425b70653884b639e97e8e54725df9a73438a30d4eb9ca8e4a9c4e0f6fa77adbf4502b7889844b61b426f4f22782500a74165cb2631d1e08758668def6fe11a04b6253b6f11c0b2e3ac18e86fcded6e79d6194c47231213554309f56e986e8e18c79233923a3db361ddd8d156f264d1223299917bede15ef7f87c4c24ed87a167cb2e2348df868a1e899e6f793a0b6e31d2868c488dc32ea914441c50baadcccf2a4ed3340964748265e0cf0fb79dc39e00706ae5c60d1d41365e6ac8a3c2a2ed152a083aeb80112d1f13ac5d5548ab788f8ef7f87c72a1a2b73cc48896dfc70b53dcf0b0dd1c44b9234319886f8b8e72523f1ce83a4885df90d177c2b1924087486465e7595ac6d662af30df274039a19f4efa1c4e4c8ae4542d208e4b31e1f701f78fc0bdf6f0e538864c3120e89690b1899032298f0664e206f789494be270136448a2281252868e4aa0c8530ed115c9f32da074c8f9bf8a5c52a78a1c3947d1890724a01e222e431213245a42258e9af7d242c803834f79dfc714145e24a332378a64933c44b6fcb881c6667533617143a45c50ea3888a2f8523c05bc5c50a5f37b690478583e387dbda75830a8dee11f06b8ee88a2bc2b3126a88a0468e203c8f0f5ed5bb9de3ade5eb2e0d114706713b88b7b57104c6e3a350d1365636b0b45d22bb797c31e03b194e1848e2429c953a05b524887bd39a5b54390d377f1bcf0cc26ec8ac5d00f7cdd37bdbe9e2472377cbc1e45d225aeaa75d500b6f0922224dfc706870463e31d23d07504da454b918c84785
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,54,80,103,111,116,130,141,154,156,172,191,198,348] 0x177770effd1ddfc3fbb8777f8efef1dddc7ffb177ff4fffebfdddfbffe77f6cfffe7dffd7bfb377ff0eeff0,snapshot [0,54,80,116,130,141,154,156,172,191,198,348] 0x177770effd1dddc3fbb0777f8efed1dddc7ffb177f74effebddddfbffe7ff6cfffc7dffd7bbb3777e0eeed0,snapshot [0,130,141,154,156,172,191,198,348] 0x177760eefd1ddd83fbb0777f8efec1dddc7bbb077f74efecbdddd7bfff77f6cfffc7dffc3bbb077760eeec0,snapshot [0,141,154,156,172,191,198,348] 0x177760eefd1ddd83fbb0777f8efec1ddd87bbb077f74efecbdddd7fff677768eefc7ddd83bbb077760eeec0,snapshot [0,141,156,172,191,198,348] 0x177760eefc1ddd83fbb0777f0efec1ddd87bbb077f74efecfdddc7bfb077768eefc5ddd83bbb077760eeec0,snapshot [0,156,172,191,198,348] 0x177760eefc1ddd83bbb077770efec1ddd87bbb077f74efecbddfc7bfb077768eeec5ddd83bbb077760eeec0,snapshot [0,156,172,191,348] 0x177760eefc1ddd83bbb077770eeec1ddd87bbf077f74efec3dddc3bfb077760eeec5ddd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb077f74efed3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x38fef1cb542f2de60bc88f8da70cc1c337c246b378eee960dbb42429c05e16832386066e37e199de1ef685e42ee2428754922b503ac43708d61d544821cb7bfbedde72d016308fa504272133c46b22f9c403461ad4cf6f1f8007381c90d44494a08e0c4d587a4a013c8ad40c495e4798f103771bd2df96f9512c6ea0baade51f49f44f3264d3765da39c1804bda9f42ecf0653769932d98760c1247adf49ca8e4a9e64dda24038a31c0ec37893bfbd26d51c7e388738500a75dc005da7810c34e70b064d6a69932673823736c15dd05fddcef6b7745dadd84711106481500a75dbc45dae003789b889db448168c8f4890233966c61243d44b6eeb79bbac2f72c613be8ae17d38037a5bcedf6efccc986241d12e609da4db4700ea14024d57195781730b783321e08992a017191dac451c22e3c7149b543185a470bb88907c4811364748a08500cc8139ec897a3bcf2670b728622dc93f29cfe16716f83732048409187490c4dfc199388046e235a73cb361bf0dd5778af443163be2426406ff22f916f77fbdf4f326ed896b2b0df963a69c455595373c8f659f625914060bbcb99043115f0af00cdad4b831bbade6bc85e2c46e235a76c3741e50e4e2413cc9bc59106bc39245fe006f7dbea75c306867c3ca305e169ce2640de8240a6ec7056085d843737f1890a3aeee78301e52cd9ce13b69cde1ebccc70ca0539c18053e7ba8de6efcd76066cc483d1de636082d36f33930c8963bdcfa37ccea7099814c023450f32cd56a51cb50d281644e7a43bb138384dbe5e0cad004a479947d33a8692dfc47d33a90ea86f522ef3f80e3435c523e99d43491a2ef863dc1e537886c835eb2adf9f0b78594753ac1c00cd81e42da06bebd0318188312c88989342207343462f67a3e243872b985c87067775be0e0d1d24cd886238096986311be5952c688b69954c713a09b29f958d6f2f79cc46240866c34647b0e6a654b68b0057c3c360f91c5168068d3f2351e166fe37973746fe2ec2bd1ba8625911189dbe08df6eeb7dbbc7e266f7b83c75d798a1d53904941a187903cc5c50f2efcce3e1ab64d9c7c34f5e2a40a2eb86af4b8f74786e745e7123a26ce7448138bb6c4eb085b58c178d137c1bded2bd4b4471f240ef7f768a013aeb1986201ab2fb068c96c368
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x17b06b4b190642d031e4bda9d7798a6ec5dc98f4e40ceb8a1bb48f0a67a0c8f31dd811f8bfc6010f29d73799c314eb8df11209c83ae07150948382c83cc637a33a11608dc5e531c11ba128675bb4e28706b7ebc00df98bd893086617b12608abbde8323c1ce7a72e4f707bd3881af22c36a9bcc71f0e2abc93ae1ef70217f9655bf8dd86f78930b0f38828416541efdf2f0177d3bd6e0c424a0c4cc14680e19e2cf0b8df088564c22cb99a34384cdb49900da117507c1c513a03cc8d0e136f383b05f238fad9b8a1485a3b1d318c88830f31c40be45da4682c98e7b5de8e2a7e43b05f2de72710bfc37c1b406c88e41e54f3330dc1c37e39ef06ae66e040f31ce07503a4468709b7bc8d01b41cf77e7c2d51628613e863a1bf0da11a04b6e0cc279b52b31197b6d2eab485913327e8ec74c25b0c7ce743683b831e53e49d0e0d4898bbe1c54e80da382747f44b976c8fcf29593275cbb45f218c28153ae3688f2a4089d038a51f9dadb8677eaed976f832cea914417dc65c3d1b4176c6a238a1105d553afc1ab9bef4b7bd1c759326ed34c368ded0e404866242ed2c98e727251c8090cc48b262ed17cb7dbc22de6930864e1e60f208c90fab0f4e4391a91d47f43e8da09ba38f119178c98c6012f1efd78c7be123d706f801c66dc711e872aded2779e14ee06461c88d1466689611db73ceb01e60f02da8bdc1d87a30e0960c47aded6fb780fc57454c76846eb067081d74e3e3201a2924512023b585efb77f07855a8bd1a3ba71058313bcf305b65836f6b7c28bbe1f6f7c9281e00f31d350e25e711913816f247a1a2979ce203015830745377bda3956fd77c3c1b4f70d0c3c01e65831c993e89e63951c95e0a23f0cd1d24e4c1d223d6fc868bbe170007603a43232f3acad636e002ed0760e4c717471932498cf3447af066bbcdfc1e717b8b6d5de864f0fb7beaf32e38c8e3b419bdefac1b7b5c0b448075114eb6379a22a0bdd5d221c876132c9f950422b9402f914574809e53c22de92804bb4f34794f06909647a0cdd2d115cb06ded6f2f7dbc394e21c94bdcde26e248008c6f052ed1c954024633a49769e42cea786bc08bbe9df4ddef6b7dbc1a2f716d8ece9df9a74c9385ca1f11db7b4e931bf2db07543a432044211a88aa3d245426448d6daa
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_17 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,20,24,78,81,100,126,155,168,172,191,192,217,348] 0x177761fffd5fddc7fbb47f7f0fefd3dddf7bbb277f76efef3ffddfbbfd77767fffd1fddf3bfb1ff764fffc2,snapshot [0,126,155,168,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec3ddfd7bbb277f76efef3ffdc3bbbc77763eefd1dddb3bbb077760eeec0,snapshot [0,126,155,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec3ddd97bbb277f76ffed3ffdc3bbbc77763eeed1dddb3bbb077760eeec0,snapshot [0,126,172,191,192,348] 0x177760eeec1ddd83bbb477770eeec1ddd97bbb277f74efedbffdc3bbb077761eeed1dddb3bbb077760eeec0,snapshot [0,172,191,192,348] 0x177760eeec1ddd83bbb477760eeec1ddd97bbb277f74efed3dddc3bfb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb177f74efed3dddc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,31,59,117,126,145,155,168,172,179,192,217,269,348] 0x57776aeeed3ddde3bbb4f7ff8eeedbdfdb7bbf6fff7eefee3fdfdbbbfcfff67effd9fddd3bbb67f762eeeca,snapshot [0,126,155,172,179,192,348] 0x177760eeec1ddd83bbb477770eeed3ddd93bbb6fff76efec1ffdc3bbb477763eeed1fdd93bbb077760eeec0,snapshot [0,126,155,172,192,348] 0x177760eeec1ddd83bbb477770eeec3ddd93bbb6ffff6efec1fddc3bbb477763eeed1ddd93bbb077760eeec0,snapshot [0,126,155,172,348] 0x177760eeec1ddd83bbb077770eeec1ddd83bbb7fff74efec1fddc3bbb077762eeed1ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,79,111,122,134,136,168,172,175,191,198,206,229,230,250,348] 0x977777eeee1fddf7bffff7771ffee9ffdefbfbb7ff74efff7dfdcbfbb4f7ffbeffe3dfde3fffcf7f74feec4,snapshot [0,111,134,168,172,175,191,206,229,250,348] 0x977773eeee1fddc7bfb9f7771ffee1ffdcfbfb97ff74efef3dfdd3fbb4f7ff1effc3dddc3ffb0f7f60feec4,snapshot [0,111,134,168,172,191,206,229,250,348] 0x977771eeee1fddc7bfb9f7771ffee1ffdcfbfb97ff7cefef3dfdc3fbb0f7ff1effc3dddc3ffb0f7f60feec0,snapshot [0,111,134,168,172,191,206,229,348] 0x977761eeec1fddc7bfb9f7775ffee1ffdc7bfb97ff74efef3dfdc3fbb0f7ff1effc3dddc3ffb0f7f60feec0,snapshot [0,111,134,168,172,191,206,348] 0x177760eeec1fdd83bfb977761ffee3ffdc7bfb17ff74efef3dfdc3fbb0777f1effc3dddc3ffb077f60feec0,snapshot [0,111,134,168,172,191,348] 0x177760eeec1ddd83bbb977761eeee1fddc7ffb177f74efef3dfdc3bbb077771effc3ddd83ffb077f60eeec0,snapshot [0,111,168,172,191,348] 0x177760eeec1ddd83bbb877760eeee1fddc7bbb177f74efed3dfdc7bbb077760eefc1ddd83ffb077f60eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb177f74ffed3dfdc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x500c72c9859ec59cf0b48c7be0122189379dc07e2917b44c21e7afa1e0b837c3de136f798ebc0041c871463ada9a3fb1d516489439e929d97a4a1df4c2da13cf024dd9b54ce5324a5f51f20bf08362d11ade0b1be6fab75ce70c8c2f3c6f9c27bbf7a226d5e1a1f3e02d2fa9044dc1142e056f28c13d49854c1adf54fa3769411bf2e1adcf84509f40f9f0178a272519943703e6e13e18f1226489c86fa8d24c0add739c472dc27bbf1d81c6c4491cb7a787cf80bc39de3a1c383c48f123079d32aaea18c3768e4e5d46f32710e7af0183e079b79dbe0625c27a0c506418a3769b785cc439066c365bde6d47098e4eb0618c07cd9188900f36f390e472e0f9ef4b7c0c6638a1c7ce4e32018c3c05b79070579079c8b02bc0b506d9b509ba6ed1c9f7e5bce6d516a95e5bcc0f99cb8e3e9ba0f9ef3b7a5b9de0f21c37be8a80f5964112c74d2f73789b88cb539298043ce1e58ef0881eb2b6679c06ac3b09e031c0e2910647e2c606b4358da6dd86f2f84dbed19b0cca13d0924e206b53ae5b262686e8e4bbcedda117c7503a4afa06b5b4c85ede3f07b7c10b684f2d98e4a1e76ed088565c725df9ef6b8348f60e89721b78b666fab75d39e38a190272384dbf21189e151ec4dc26c8e08c7c63a84f4248bfc2216ed36f14a485e62d1c9d0fa1eb0dd41f835fbbf42f6f308be46b6ed36f0e4e71222606e9bdb325df01e70b542591d1576945bbcc8ed06b46309a76ed5768761c39aed09943d61e759588918b5c3dde6c1751de25d44dad050bc224afa0e920f8dda4518e885a01af42f6f33863bc7e0f70fa13d0923c1b200bda59b598b7f18b47b73ccb30d4a266423df0fb8be3a81d25cf89922452e811c96d4dfce2a709b7bdc004e411f8c0a4911a4bc8165689ba603c3380a74d39cc3707447833028eb16a5bde0f5a75d6a4738248a7216a489610f384ce7a3b039cc7978442fa62f1d74e92b2b437c72f80fc1a3951238e7bc1bddfefd539049119f1ce03d7c0b0f3a75c6f872e86227213757361a4ac163e28904391244620f311be22e88b6605dfc6f7960a343de96eff7e446719f2c14c025c963c916c3ca5c56f3efd4930f3122c3c1e3b67254e8116038af35df96f94e7a7388322bf2bc81884dd1dc376875cba08bb8b20f05e0d41a4c0a848
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,4,20,60,79,92,111,118,136,149,155,168,172,191,194,198,230,348] 0x177771efee7dddf3bfbf77774feff9fddd7ffbb7ff76efef7dffcfffbbf7f7fefff5ffdabfff77ff74fffcc,snapshot [0,4,111,136,149,155,168,172,191,194,198,348] 0x177760eeec5ddd83bbb977770eeee1fddc7bfb97ff76efed7dffc7ffbff7f7aeffe5fdd83ffb177f70eefc4,snapshot [0,4,111,136,168,172,191,194,198,348] 0x177760eeec1ddd83bbb977770eeee1fddc7bfb177f74efedfdffc7ffb0f777aeffe5ddd83ffb177f70eefc4,snapshot [0,111,136,168,172,191,194,348] 0x177760eeec1ddd83bbb877770eeee1fddc7bbf177f74efed7dffc7ffb0f7772eefe5ddd83ffb177f60eeec0,snapshot [0,111,168,172,191,194,348] 0x177760eeec1ddd83bbb877760eeee1fddc7bbb177f74efed7dffd7ffb0f7762eefc1ddd83ffb177f60eeec0,snapshot [0,172,191,348] 0x177760eeec1ddd83bbb077760eeec1ddd87bbb177f74ffed3dfdc3bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x37e8e0835c4417846f38e4bbf36d3707b7c0b1e2612804bb4f1ede5d1f45d47252e28ce83cfbd60f28c2b12cda6392879f7b4a0119b2cb963d06226132f77cadc442616d95d51cb8df36a0ba09a930088b04424c64faa7bae722320d7b91848cb79e15f0177a44e811888b167d0626276ee1146f3163b39186d09f54f74c810e4896287140a4011bfc4b26f46d10dc470706b891c2b58f1dc4486e46281276cee24dc31f71324011bf1b432c160a9bae246fcf85a1e04f722ec98460178426e90fa85f5828d1785a5d99b0cca53e4c9e2778e55bf8f3865ef09b7ebbdf6f69c4939a73a6ed073593c9ba42f3cd1e3cc7917b867f87bbf358f08dc466f1e65ac71b7968a30ec42489850b82e821c86395e42e86f4abc8da864f6ed383dbdfdf6e25a12506226132f77cbbf259a879d4185b40d78bd8b901af42f6ea0c9a2330f3bcd1e3c770901476f769c2d6d417214024d90d76f82404f3478f476f7da3991233e4141931c72370d49c0601195879e8f8a1a50616d035e2f62e406bd0bdba89a79365f10e46dda70b787acbd59a8d146868a33ac13657146642e470f83c9c050f3ac15374b352ec972035c1a762610c03343010d1eed0c021e5de6efcd0bc5c8240999263989672370d514685e2de9680b901ae6e01365402da81809dade68f1e6d42ca8b72e46e1ee25b768da82e42c68e928a3df0217b773bede2b8da0b6830a2c80c3035c85e2e413083d685e0d7ef3375085e1730b48b448382c715d85a9bce63c868e38871018c57790bcda8dc9625b769c1a3300e9046eb523b59993888de8632220c98438f123091140eb523b5eee5910df56eb9308c1a38f11621786021eb2c61720618cbd0f3c31376862426170c780a3430f2217968285e0f23cd10ba5b53b81daf7ca9cf42f0795e68cbd3b5ef37863c2de03a2ec9c02441c7b2f515237d11947777bfc512614d8539e85e4dd1d706921eb0f38c3035c1a32e4217b7dbbcde16b2f43ce5c81d21dacc484c21164d8539e85e4dd418c8c647b9931e0b79662479a079d41085e3b5f10379bc2de1ff0650bc2f617311a573078265793091c03a28490fc07dc71012b89289843a81d267b03cd5ddc4b3c28984b524e7d7d1c8dc66e2036a0b9047b1a8c85216e89542f1720b2083823d91a73d8261
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,61,126,145,155,172,194,259,263,348] 0x577769eeec1dddc3bbb8f77f3eeee3ddda3bfb2f7f76effc3fddcbbbf577fe3eeef1ddd87bfb177fe0eeec0,snapshot [0,61,126,155,172,194,259,263,348] 0x577769eeec1ddd83bbb8f77f3eeee1ddda3bbb2f7f76effc3ffdc3bbf177762eeef1ddd87bfb177760eeec0,snapshot [0,61,126,155,172,194,259,348] 0x577769eeec1ddd83bbb87f773eeee1ddda3bbb2f7f76effc3fddc3bbf177762eeed1ddd87bfb177760eeec0,snapshot [0,126,155,172,194,348] 0x177760eeec1ddd83bbb877f71eeee1ddd83bbb2f7f74effc1fddc3bbb177762eeed1ddd87bbb177760eeec0,snapshot [0,126,155,172,348] 0x177760eeec1ddd83bbb077770eeec1ddd83bbb4f7f74efec1fddc3bbb077762eeed1ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xdf4f17ce541e51979724b8adf96d4cc7c8ec1c5e09ad055e44764eb8da663fc310d5a74237ec53de18dbc38a2286512d07891be56321c5093133b98fc72f7d3c0519d0781918a053951dbc8ec4673b7878140a33e0e04710e285b91b7ef2f7c1bba392a128b6a7144d8ef3f817bf131c09123bc1e00f297516a072a1050cacb925c58de86e88ec6d94fe86058a3c1edf29be514e72a0ba9c94af82e623b6fc77c1c4cb9d1dca8fc4dc8e20cbc3cab5713823d83021745796f9568264d23b27db7e3c538627120380b086321ca93edbe983e46fd6a08726e02de37c0a6766a1dc89dd0b5326f14f891c2ce16bcc498c20b105118c8ae5c91938790e701c1dd3a7344164a119f17511369a23cb1261b6873da3f8715434c63105928783dbe04d4871434684a41c16418ebc00ddfa75ce4a33e0f0276cb20b08e0c2188dd61792be1c94e284760e2ef831410963951c950c5bc3df89b508b61a32ea12846750c41771dbf7c0c75631ef3b715c5b0f2a26dbf2b674fb131b7d28d11b4882c41459019f12059451de4c786b03464a18ed9d537e48832da0ce83c15d9852b88561106945397243c8f293929308b7a1e0df8f0c779649830487166769d74dda73438b06d674a19b7e37538f2c72d8ea2ea17c51f9e0ac6dde92d94c4a4c24fb708b7d2c754591ce0931bf5e05b1d49844b34fe8dbc6d789a19d21290645b438010f46748482610b9941033adda47963969ad19d6f4b778b0863a9308966b350d19bad32e1af1772678c7c7823951263759c1edf0481ce4a4b319d1263761c2be03f1418ea4a186437a08ec9a9ded1e44c7dc483951c6c67dbf1259882cb925c145da28c9855f0af01dc637e64d1199d794743eee1a8bab12dc48e16a76c674725df8b1d7800c8c0df275cba84a72508cfa11e71b177129c9435da26e11d888a866121a0e10cdc445bc4259e67c483951c6f7e3be0e15425890333a188082b7b45c964992d914672a105efa54029d71680c416f063eaed4259926b4851688ccf0437e6da2c21e24467dd87120e54725df8882f845bf4e0cf06b7adbf35bc8da0e9873d3c10da0442228e112de780ac75459225094ecbd250acf8984b062391c6c3ca4c28316f3866c33258f2804bb44c28314711152f014f726f43cf07c583280439b1bb
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x4d8ad9567a6098e59cf5e408668e5c7053c25f6de96fc53ae1b67890dbf83dbe9e05bd1048eb5239c989c6d63694fb17d918a89b0f2a74d1a2739dfaf06ceb90a58348dbd14e9f62fb131918a36fdf492637ea8ae23b476deaef208e7225c3cbbbb315a25c3cb1cee1ff0c7817c05e0c326c98e37c1b41cf44325fae1532d473275c50d12d5403c1ee1aa2e9c088902ea1260bf44b51b4086663c2e619d189096af31723276dc008963a68ea165470837f070036dbe9def6f8383c5fe2fd06da14a4d53ae707b831c3e4ed9dc09425fa1b408650be30117c878166ab65392982540a8907001c6d10a1e0df9701697ab65300ef79434c630f04cf26409db59522437c0f056d6391b7a5c2de0f70b18ee1ba6ebb1d58c674d2539814c02c63253ace56325ed5bc929d8c64a1df0f0b4e705c90f22e40e72b198e04c7d399753438ef0d683be58ed2688e281c1a3b13749311da184eef063ec76277b1b562e9d7de597d8e9a73924c6f1f7d24a7184b2218ecb4143897277bfc057a3a735e52e002fb38037b472a392efc784dc13700378893033e4d8a2a112d0a611997e84d42330f00ceb8449b124c0cfb7ea890e16126067c9b14f9126047687122b91516341b637c8700becca61da708b761be02fb3db446623bde5f09b89874d0e0918c6561e5234a0d43844dd4eba6ef7ca3090e10700931be983f17f96d4b5242e11a58ea8b21b412858ea5a00d7a1737684a1de3f0793b64441b411f83cbbf4e291d508fc1e524c28b44668b2253b1d59824e427013744589cfe2df0637ca75c22b91f8616a10250882f87bc22def31d51644ef3d209104164a70df70a8942627105f0013b69b14f91cb893020bdfaa2408d25d418831df830b0539717249424981051724b821e431211c960af3445d12d712dc487236f878009ba26111c993a62b309a75d3a0f0938fb18d62e72ee0def977a5bf2e0c9e0c4161c02e0a84096c76f4feade16a0b653129374984c754feacf4c4a78326e9308e362203c19dfa3caceae1cefd145a4448dfb2f4b4cc634fef0b78006010f24cf26417553b91d7ae7022850d1e0cb929d3259f0b787fbe06757121e8ef3c709b7d4efcc5a3a619fc9d820a302980518238f27031d494220a1121ce383074c865882b801755e1cefd5bae738
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_18 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,31,59,117,126,145,155,168,172,179,192,217,269,348] 0x57776aeeed3ddde3bbb4f7ff8eeedbdfdb7bbf6fff7eefee3fdfdbbbfcfff67effd9fddd3bbb67f762eeeca,snapshot [0,126,155,172,179,192,348] 0x177760eeec1ddd83bbb477770eeed3ddd93bbb6fff76efec1ffdc3bbb477763eeed1fdd93bbb077760eeec0,snapshot [0,126,155,172,192,348] 0x177760eeec1ddd83bbb477770eeec3ddd93bbb6ffff6efec1fddc3bbb477763eeed1ddd93bbb077760eeec0,snapshot [0,126,155,172,348] 0x177760eeec1ddd83bbb077770eeec1ddd83bbb7fff74efec1fddc3bbb077762eeed1ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,107,115,141,145,153,172,173,179,202,348] 0x577760eeec5dfde3fbb07ff68eeedffdfe3bbb2fff7cefff9fdda7ffb67f7eaefed3ffda7bbb67f760efec0,snapshot [0,107,141,145,153,172,173,179,202,348] 0x577760eeec5dfdc3fbb07ff68eeed9fdfe3bbb2fff7cefff9fdda7ffb6ff7e2efed1ffda3bbb67f760efec0,snapshot [0,107,141,145,172,173,179,202,348] 0x577760eeec1dfdc3fbb07ff68eeed9fdfe3bbb0fff7cefffbfdda3bfb67f7e2efed1ffd83bbb67f760efec0,snapshot [0,141,145,172,173,179,202,348] 0x577760eeec1dddc3fbb07ff60eeed9fdfa3bbb0fff74efff9fdda3bbb67ffe2efed1ddd83bbb077760eeec0,snapshot [0,141,145,172,179,202,348] 0x177760eeec1dddc3fbb07ff60eeed1fdfa3bbb0fff76effd9fdda3bbb47f7e0efed1ddd83bbb077760eeec0,snapshot [0,141,172,179,202,348] 0x177760eeec1ddd83fbb07f760eeed1fdf83bbb0fff74effd9dfd83bbb0777e0eeed1ddd83bbb077760eeec0,snapshot [0,141,172,179,348] 0x177760eeec1ddd83fbb077760eeec1ddf83bfb0f7f74effc9ddd83bbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,122,136,155,156,172,187,194,236,348] 0x177760effc1ddd83bfb877771ffef1ddd83bfb0f7ffcffee5dddc7ffb777772efec5ddda3bfb177760eefc0,snapshot [0,122,155,156,172,187,194,236,348] 0x177760effc1ddd83bfb877771ffef1ddd83bfb0f7ffcffee5dddd7ffb577762efec5ddda3bfb177760eefc0,snapshot [0,122,155,156,172,194,236,348] 0x177760effc1ddd83bfb877771ffef1ddd83bbb0ffffcefee5dddc7ffb577762efec5ddda3bfb177760eefc0,snapshot [0,122,155,156,172,194,348] 0x177760eefc1ddd83bbb877771ffff1ddd83bbb0f7f7cefee5dddc7ffb577762efec5ddda3bfb177760eeec0,snapshot [0,155,156,172,348] 0x177760eefc1ddd83bbb077770eeec1ddd83bbb4f7f74efee5dddc3bfb077760eeec5ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efed1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xdf02d04e4ab2ee00704f888b1e58348005ec38a23f118ce7071f23487058da9d70e111a7833ba746812d846620b11fb1b7796b2685141f9f22a0947d4ce196b3384252807833c52e0f2c008d284447d5d56e66a09e176e3b8a05da849418abd0de658f2cba67532c58321996801af3763cd540333898e67b039223359cbd01e6a8830f011ab7e220b18871337510b883e16f4e4a588235a8266593568f0f1120da725504b8b8f04771263322c41547e3cb13b49ab3381c570f7827c3fbaad1f960d7338380e28415c31e286ee960dbb4e0f6f69bcc5b65972c9b8919ec22f86acbdab39598cd377c2a094eb8c608b025d2f6a77de0ee13de3d1fcdd81ae0e6917e3bdc1b1053c1d3cc9d78ef282781673d39c2d06eaa78244da75cb1cf0958c9c7c63031411b8734b934821c1327d682b761bf3db13e822431f707870dc39235e242bd0f294c88793121bb0ddd7130f0489b43ea827891c054eb8dbc414601110917ce024452d1220ebbd755b99ee4863030c1b4882c4151c4441b1b46fc4c61b4b30c46220a5d819c0eec77142506ad3ae45fe1cf0af7969d722fb7005ec2ea31f1815673bc71c10dfae7a2f690070fb82678244da20c6fdc48ddd275c8d63821bf4192ba8318dd870007043180e6882d6be7715a028053aeb3f0e49c7d1a04b61bf28b446e3821057079720b3fddd6fe13e8f121120e086fc2f60d7a8050987714eb96d05ec2fa83f212907109246e225c985c660e6ee4b768f290e4eec37f1c00105f089434b7651d27986fc20be2470677bdc1adfa32f46d04a1240a7350e47252fb0c9cb925bd596ac177c3be044da20db521c50e0a735bf2dc739ec710b3e76331237eae707634597140bedbf1de96fa562e73824c6fd442260523b37e4f049cd453c2960d2b792509e09136883302acc49029b1392ad2067c5a1441acd4b7bbe0dd66fc787a88538a07143809cd38d9260c483098f0cce1714b4858c273115c1b217c6fd1c8dc506fcb71c6dfba7de93da962edf91b7ef2f7d29cf184acc4e70498dfaf07841ac804fea7214027703ae07913ec9cf70811a54026383138daf87dbe9e171ce13c21b63a69cab7e24b51052df4f128838e7470540e8a7852c1a46f84cd8fc220ce7a6012f6a259106f20392c73b7e3c3139c12637eab57
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,116,155,172,192,348] 0x177760eeec1ddd83bbb577760eeed3ddd93bbb4f7f74efed5dddc7bfb477761eeec3ddd97bbb177760eeec0,snapshot [0,155,172,192,348] 0x177760eeec1ddd83bbb477760eeec3ddd93bbb0f7f74efed1dddc3bfb577761eeec1ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb1f7f74efed1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x4354c9944ea192ff2da964463e1c132749b622425af0f8bfd3305139918e4848f38ff09b7b49e639e9d2891e4b53974278b5d0626da1d2891fc1e4354d386d68c1315c2d891fba6e02f08b7bdbcce0c22b9630b086f431c5bbc8aee05ef81c005f22f717e864631f106882d12e31f3a62c65e6a31fe0ccd2c33431fc486fc60c45fa9910c243801bf44b3d19e4bc1ee099dace9ae006f131a4c4e20d105acb8e9a5fa264a76c96a8a844b4dd2678a057a286b968074d8357141121c2ce0f624132e71058f225442220d2338c7de4ab9011d91d88cee22105f103833bce8312210b5531f0e016cc41a1e08f0c71ce71c50de6a650af8578160624374fbba583319487a43158c083539fba5aed3d19e4a4c61c88b9041618caed6f2f79dc1e6e2709b899bda5ce0e288fc3a45a91dad1a109e84952158da871302a82496c89510888354101e42da130967e9c8235f0663cbc008317198bfc6131b4882c41446e235bd3c98e3f01b5a81d3af890de6ad4841ac9345191ba396627e0cf01de687042375209f24b52595704ced675c5b52d4abe0a0890793b49b6e2e5041dc5402b9c719199387dc404e786ad3e663e7babccd6e4a0759c88c63cae2ee1cb3ed1c662b26493186df5e0e1f7017898c4e0d721008be9f4263706f7b43d6290ad053ae8e32648dbc98c6051122d45410a015ce38c8cc9c3e26abc484ba4cd644ace56630b17c92cab899c1358c27cd6909f424091ac8bea0817b0ba84662327b670d5081bc7e0070678a5c0b838263cc4838a5ce3c956a4b2aaf0bc96be11dd1498fc07ddc393120e28f4828f0ccc24448a6701f75cede8dc2cb9dbd19739c40ded38c9e4a47b4eda7348dc45f338096439ac657c90835b81bc7df01c219121cd240eea16a4b2a58c1c7d3c420b8e5989c41a20b2e2917d6303b43ccb8babc0c9d627071435c9f44eda73d1365c50f206c9bd262b6458a3d672b19e1fbc3f80fc52e05f0b77b5c4ce1eb779630b6a59570bb83ca09309882c41473825a989c6d7c05106c79518276b3ae189f833c07e116f7847e6383120e48487c2c50493186d220b1053798c946645d82e42bb11e95bc2bb93264d58513799b5533820ca64deb49d7798ade1e9ec8859713545a617d37a95f1e08aee4224c79721c3d5c870678c7bba
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,122,155,168,172,194,348] 0x177760eeec1ddd83bbb877760feee1fddc3bbb1f7f74efed5dfdd7ffb177772eefc1ddda3ffb177760eeec0,snapshot [0,111,155,168,172,348] 0x177760eeec1ddd83bbb077760eeee1fdd83bbb5f7f74efed5dddc7bfb077760eefc1ddd83ffb077760eeec0,snapshot [0,155,168,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb1f7f74efed1dddc3bfb07f760eefc1ddd83bbb077760eeec0,snapshot [0,155,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb1f7f74ffed1dddc3bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x1991bf45f22d2160369932c58057e217963cb0618e06b835acb14f0c1895d458e83806b61701aedd426407455de6d36ed3725bce38d912035cda6c4b32f772db94df03769b4c7253a28c305f01af42f1714e4ada657e6ee37c1bdae0d5792170e0c6ed2c1940a89618f5791b79c443a2b918c7c4c725a8e391506244ed92d45d5c3e42f6f3197a4c264f1d146d620d105efd597a4c23a2a17b8a085e33218ac6deb79504084441b73812288dd8dac64441882de625c858c8dad6721d80eab7d5bafbe1e03f06912a20be0d9930c48244121a820c4e4c21c508ed0bdc500ea874863c62723971138321d50e9efa784dbf218606b50bc9cf10513086d1ba6634910435c8a36277078b904390d706b50bdbccc4b32f563444516806bd0bc74a1b41d15e1220a1108c60618cb164fa1786d05d9112226c416c4e451ada9654771a3e9e08417c1a0d7a17b85bc1edf008c44586247b33c2517620b454a28decdc3f26136a0b9030c17c06bd3745c53886ed37c085ee16bd184589cf44a882f837c26e396f7b78fc006ed36f0e8ada82ea1741e9e7382da36a08d6a271da0c78630e0f22b8604ee0da837fb1450e05b47a22730b661bfdef8706e6b0645783c346209e1de5eeb37b5bf885b427a3b61c2392a7cd3ae8702358e90641bf8e0f6ef0e4ef03838174091e31419f0c81e1ca273921224e20f035139227775bdedde1ca93c29cc2da0cf83a6314df89720641c002f906d88aa1d858f1740b91bd26d46f1f84c47d64626790e085e17d3798dd84d51051dbce5c1b6dd64190ed631457e2178b4046e6259225e887382f9176964cb0684f6f97759bba62688283821b66464190ed6314defbc153526f5b9a3c3531e5a018a419374d07c5008eb0b4431842f228d96248923ea1c03a309e4f0a73c96acc13b597c876036b313984c43fc05593427b835bed658c76cbb43188f49bf8ed673839226e9b8071022a38c94023ac1d44738c57c22e02ef488d7c1edf291a26692038f4acfe92ef0d0e28745c00de23b5ac993c35de62b41a5e63c1e583706b7a5bf1798a20d0e071022a1c04382b2622fa1c377eb0618c0714382870ded6f7f769be0457380066c5f22ed3801bc476bc4d22a0bf532659a8cf8e4ac803a6d25c91e33e23716ab7bedc4df6f07b899bda
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xde5efc778631f59feee780bbe9e116f97816cbd44a222110433e59f2cb93fa9e17ac882dc44b6650c88ecf232035b3627107833ede61b6e8fbc3ee326f7d3e472419f1ce4be4b79302ad0498cb6639e882b863c1ae16070467cb3e597082f8824a739297b9bc4dc483820f2678c633928cc867cf0157e1ce0e3e9930d3ac193ae1c90e8eefde18763aef4312170a1a26e41c3918f0c3b1abf0a269b5e165cf379c72522a1114e707102ed3df779fbe0e0d276d1506240eab91abc8aec235275c6384dc4544cf24170dc3973196170c637bead40e3fc440eaf01784dc4cdf9707b771c2a250a251110de22f70cd8664f0157e27d13be20b62f10e614436bdd38746bc862421acc9379d1c6e03ef83834c634411c9540a382237276ce9446e106882c7150bc6515822bb5c2639b1ca866433eafba73cebc627106bca640e84f19187143806f1427ef2d94446eded706841684f191871438041e3789b8860a233119184460bc3fba9a13f7971c6de191b9e4475e235071437edcb7a33c953cdbdf65106fc375201792bc688ddc2ae099ca9107207b9e3ca4bdc5da4f322b9c010a21641bb160cf2978f2c14b825a10e0061c2fa19c626266b787c3de0d6f4932646e645a73d31a8a844b1d789923d285e22438588e32648dbc98c6f1185a25787acbd5b9273f855c2670047d08dcca20e287013266d41829bb109e46ede5a79836446a4e6266b78fc1aded702f7c1bac313866c8dc20d39b07803aa20b19f6f3f83dbf119b0ccabc85d04dd91c86395e46d442e1e065c86d46ed1bb5c2cde76fc863e1be23390f510846a121a75f7509cc9002bf0b91bda39b37886650dc31211e88be1d30ea91145e42ee23e87620d21ba723084441a62422fa75c433c13df2ef4b7e51c71068664db08321794c7b7b5bcc83522a088643d0d3d23b87c74d2f73789b88b1e5832c9838247d4dda699e3446b22b272164dbbba476fc771c5da22b86bc8f47255936f6aba8624aed2bd03806f1e263cb4588afc48370b08f4f0457a0828e4a1bedef917cb8283220c5751e5b07c6e1890c33e9a766aa41a91cf596d32d9b859bbbde77068b8283220dc1f0bdc45f2ed70bb7c0c75631b710be4db04cf0e9110687d37c882c3b062412196d08a8f03392ef848e4f340ec6f2ce8a336
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_19 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,107,115,141,145,153,172,173,179,202,348] 0x577760eeec5dfde3fbb07ff68eeedffdfe3bbb2fff7cefff9fdda7ffb67f7eaefed3ffda7bbb67f760efec0,snapshot [0,107,141,145,153,172,173,179,202,348] 0x577760eeec5dfdc3fbb07ff68eeed9fdfe3bbb2fff7cefff9fdda7ffb6ff7e2efed1ffda3bbb67f760efec0,snapshot [0,107,141,145,172,173,179,202,348] 0x577760eeec1dfdc3fbb07ff68eeed9fdfe3bbb0fff7cefffbfdda3bfb67f7e2efed1ffd83bbb67f760efec0,snapshot [0,141,145,172,173,179,202,348] 0x577760eeec1dddc3fbb07ff60eeed9fdfa3bbb0fff74efff9fdda3bbb67ffe2efed1ddd83bbb077760eeec0,snapshot [0,141,145,172,179,202,348] 0x177760eeec1dddc3fbb07ff60eeed1fdfa3bbb0fff76effd9fdda3bbb47f7e0efed1ddd83bbb077760eeec0,snapshot [0,141,172,179,202,348] 0x177760eeec1ddd83fbb07f760eeed1fdf83bbb0fff74effd9dfd83bbb0777e0eeed1ddd83bbb077760eeec0,snapshot [0,141,172,179,348] 0x177760eeec1ddd83fbb077760eeec1ddf83bfb0f7f74effc9ddd83bbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,134,137,138,156,160,172,179,192,213,225,348] 0x17f760fffc1dddf3bffd77774efee1dfd97fff8f7f7cffeebfff9bfbbd77f6beffd5dfde3bfb877760eeec0,snapshot [0,111,134,156,160,172,179,192,213,225,348] 0x17f760fffc1dddc3bfbd77774efee1ddd97bff8f7f7cffeebdffcbbbb877f69efed5dddc3bfb877760eeec0,snapshot [0,111,134,156,172,179,213,225,348] 0x17f760effc1ddd83bfbd77770eeee1ddd87bfb8f7f7cfffebdff8bbbb877769efec5ddd83bfb877760eeec0,snapshot [0,134,156,172,179,213,225,348] 0x177760effc1ddd83bfbd77770eeec1ddd87bfb8f7f7cefecbdff8bbbb87f769eeec5ddd83bbb877760eeec0,snapshot [0,134,156,172,179,213,348] 0x177760eefc1ddd83bbb577770eeec1fdd87bfb8f7f7cefecbdff8bbbb077769eeec5ddd83bbb077760eeec0,snapshot [0,134,156,172,179,348] 0x177760eefc1ddd83bbb177770eeec1ddda7bfb8f7f74efecbdff83bbb077761eeec5ddd83bbb077760eeec0,snapshot [0,134,172,179,348] 0x177760eeec1ddd83bbb177760eeec1ddd87bbb0f7f74efedbddf83bbb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,172,175,179,195,214,348] 0x177760eeec1ddd8bfbb0f7762eeee3ddf8bbfb2fff74fffe9fddb3fbb077fe0eeed1ddd83bbb477760eeec4,snapshot [0,141,172,179,195,348] 0x177760eeec1ddd83fbb077762eeec3ddfcbbfb2fff74fffc9fdd83bbb0777e0eeec1ddd83bbb477760eeec0,snapshot [0,141,172,179,348] 0x177760eeec1ddd83fbb077760eeec1ddf83bfb8f7f74effc9ddd83bbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x1c88dfd9007383b9181491c86f19d07ad1647639b2be11b8fbf4e02f0e78c65a3186c2793eccd8312ef85910760247171c63e71779e17526528e3468a74c91cdd7266ad21630a1c24770b562e99443791f1b5fba7e2def2f7ebc2e5a88910f487383b198149d03a19b2b13863a9d338ba7305facbd796a7d9c1a763e20eef380a1eb9151ce0384782706b7e5954738302dcf84e026c5a88c7f80acc86e3f18f7e8dc70f5ef819541c218fb71cb4631d186967f79fbe123f0c14b8e9f6de6efc512a1ef248b315bf2dc77ada736e743360f7acbb83022443507245c6a09900709b78736263b470967eb1718feee780bbe9239089137673824732a96f2b5f6faac5dbea31de03ef877ebc3d700378990023250f97b96cc1ef247121563c33e5b917d8c049fd19f225943ec9b4e988cc72237f11907af883c2ce156f84e4bc1e4480c7943e49119d07bf79fc4c6511404e5c22459fac5c3df22a3c108b11f42244fa27999367104dd8e289baa2e99209299d422ce0f089139ec9b26691586f8224df1701f7e9bde4570e083929cf2ea2d4071d09e2ea2d20715c50e13225143e782e1f5ce94c8a413b92d21681c2cdf97067836cbd108a255106f4665eb1d5c66228280896139e1ebe2bf06143fc193ae9d62e6a391119a87cc5649165508449844b378922a099a23459c993461a62b1142d04722625e15f0f9b8eb9f27818ad3a1c4166c32f783c22c30aa7d8c5639111a32aa3e2b06248b3049dbbdee2270b595423b2489e1544fc3550fbccde25c413b18e451e8e2111987acc5637d3d008ecc5636f0f9a87f86bc05e0c701c9223ac19f4794ec6a1f63aa2c9128cbd8522de09c08be59f8e45c721eb59fa7d1712234e03efd4ec7c484dd97503d6491662a87f87fbe244a8e4543e3b0392c2d867d3244f0a7d0e4a8a80d61c5cba9bcfdf107adeda39111427f53edbf566b97537e5c18e0da2b91506241d157d2ba90c4e2441f112cdb038bc3719aef33513b2bf9194994fb12453b67ab5bc378944e79c657f063889bcce1f323c3e61eb99e391943f33c248b789b8862b3b19245c09bd25a42c6198a763e006fcb8d5c2ce150dfc46422c4dd9ce0e3eb08df15d4c922cc56fcb71c4602e358bac613a09ad0f78b6d67ea1f4628dbd8f2b172240bf518a232
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,153,172,179,198,210,244,348] 0x977f60efee5dddc3ffb0f77e1eeec5dffc3ffb8f7f74effc9ddd87bff4777f9eefc1dddc3bbb077760eeec0,snapshot [0,141,153,172,179,198,210,348] 0x177760eeec5ddd83fbb0f77e1feec5ddfc3ffb8f7f74effc9ddd87bfb4777e9eefc1ddd83bbb077760eeec0,snapshot [0,141,172,179,210,348] 0x177760eeec1ddd83fbb077761eeec1ddf83bfb8f7f74effcbddd87bbb4777e0eeec1ddd83bbb077760eeec0,snapshot [0,141,172,179,348] 0x177760eeec1ddd83fbb077760eeec1ddf87bfb8f7f74effc9ddd83bbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe262cf961079683e22b8b2031e5840748b5dbe0454711385cdda6de373c33262b23914046ee7aa10c9e593b689644857808fcb2658341f0ee5c2cde971037e8f33631217c64073a23f417d65c88810cac614189cd4d5074c660f5be0c6fa7786cc52489ce9e67bf5a3e9c98e4ab26799ef8387c5b618c17689b63a21c809148f6472a3e9c99e62cd712311ec8e4de22f93cc59ae4631d2706b7c1c0719b1c95e63be9e204c7066c6609b1090e3d3c5258c174169131c8f4ef2f7a4e002e6379862030caf42c0067cb1e4e61dbce4a1c03760ba85cd1d2de5a6e98c5be0ddd4cb263d1e14d4b14067dba6de62c0067cde65834714ba89cc444220b7bfba6dda6f6b84cf7526308cd3fa73a4fb423d45633e0d91c05e0e33a0dd6ec37be7963c8c7150baa643b18864922258119a734433c0550fad21610b7850f9c977c1c2cdeb6fc4c704cd1228e38486f591d1091787c6248f48cf89ee49164da22067c1f383e36c0bdc8846fc86c83181f39963710bdcb50df96f337da8a83b187ace2e5ee392b71145cb78e1f1c94bdca2e86e22a112dc00b9b944c9f63b00f986bd44e33e2ea2d4144e2f283e322c3e65131bb8dbc9f7bf13b7a3d8ec70dc0f9b35f85bbb43cb1e456f03b027412443e7c63df016d05ec1af50d0ec09b8a2786e7003835c4c0d797b8e4ade26e2289e17107c5139ea11ec4dc266acfce74f311bb8dbcee476372322409f621930698168fe4fbdf8a20f835c2b4da8ec067c1f31d270677bfc3e39307ac66c72550cc31384dbb4e202de16a03a21c809146642d09ba3882640a0564792466e4b98df071316cc7635cc090f8a5c0044a931842236f39d31dabe01eb1bbb8018c4f034d88b40dfe5d42ed861db4c1f3df007cf770f2d1d20918cc1bf4dda6f6b826a1c50608c8e2e7255b32cfcee47633300cf848c3913d22cfccc03361d226f11101f38e2efd3759bdf7928ec06fa3a47b32cff8a63360f5ef3f84dc199b08dbd9aecc5dfaf103859bcee1518086f82211b419351c722a27d917d48a87084f3cc5e0b3243234899c8aa6032c98946161c20e02e7540a27011208cb797c412800918cb247c1c89dcb85bb951180890c0437c1b41dcb85bbe2e2d932498c7605a8993543e5d423e33610bbc390f793347229f67873c0f7e2e0d
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,156,172,175,179,198,348] 0x177760eefe1ddd83fbb0777f0efec1dff87bfbdf7f74effc9ddda3bfb077fe8eefc5ddd83bbb077760eeec4,snapshot [0,141,156,172,179,198,348] 0x177760eefc1ddd83fbb0777f0efec1ddf87bfb9f7f7ceffc9ddd83bfb0777e8eefc5ddd83bbb077760eeec0,snapshot [0,141,172,179,198,348] 0x177760eeec1ddd83fbb0777e0eeec1ddf87bfb9f7f74effd9ddd83bbb0777e8eefc1ddd83bbb077760eeec0,snapshot [0,141,172,179,348] 0x177760eeec1ddd83fbb077760eeec1ddf87bff9f7f74effc9ddd83bbb0777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x5cf891d6a2a0847d13bc9c12033c8a3e941062b1161e157302693121354cc862b11670fb8a2a081161e151f5c3f5158ddcf0bc2ee46f01f7e9c1e31d08806fc37c5ce1d9d1744cd31f22b9e668f626e376998a63e112706870520347d21c1edc7963aea2a044863ee22707945c7961519dbdbf88f426d1834f0a2311161e9071426b119a3e90e062b9019e1613cc89515ef5b85a47c84932a9bf8a2e3c2f0d4714a013c2eef0ecec8f24288fcc8c62b85b28ad4110b684f163066c7496d306bdbc47257172d49738a011d20e28c8dbdee0f3d88e4a9f31c56f5b8a7c39e134dc84d659045727cdbbcdd45840be8ba107c8383de447e2348621e59bd05d418c28053e7c48dda6e50f0a1ad9b12c2115ca014ef9c95410458df9427941045819d6f58eba7497081e5847e245e03ef3b779c2e71c9dca162a2e441b6c4eb04c639d6fd444021f5177099b6275839d171c3e61eb28994046de22c11219343e64c93159c9548a63331593ed1f41eb3cb1324c57beddef171d6821eb315ef3f85bc079a74c914128fa280a1c160c1ba0d7b788b6c47e67d86fc770c88636889112a36f1120ee09aab2ae16f01d6d4336280f06779c4440df9c945f02240d76f6b80033a39287af7adbdfb9d2961eb6224df4f07b87dc1838f929c4322118ed4701e0631f2ed971db6273a0e913546dfbe959fac5f78646a19006fc3923a4123b35ce2084ce24378b7a472edefa7cd3ae4720e98cc08e41d3df90c7967c1ad0f98c603a44912ed6f824061eb42ebc0c91c48599006b60d472559f3d14e4871f913b87db9e33e6e7c7866e4738df06eeb84dbe1ded2805bea6056e1ac7960c5da23f4c88cc04722db6fc96f27386f111c8922b3139d6f8965c7254423cc6674c62ded70b5b6273a798a20c6eeb395bc91c848c1d323f4dd0e3e4a70f589c24271c558c6fd16a03a42428ec03d7c18ded70e780adc422b91f83e61eb0e912454ca9db3972830a2cb50253a178ba0519583287cf23c00df9373db62c6239d6fd7833c3ede3c1f8e2847e799cd8a670de2515917c6608626f13cc639d22a901999046662b26d93551201d126e0938ee5bd2e2071977e531ce3b432a1348a80d706b108846318f0c2460a1ac2341c9435c30918291a0375bb4ded117c3a41af5831c977c1c1a
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x198ef891a063a3c10da0ce1c48dfc6f1f8725ae18c32a9e96f4046e234143063a1bf184a12475d44d9319410368266a8051b88d05bb18e86fc6128496fe3873c5f6478878e7a8d04f3277ebc0b4847d23437e547d108a25510621e108d1f6124e33517706a8fa89be0f6eff80021e108a26cf05c1ae2470f868a5a61bf120443c8a74ef879596ac88834ac649aa4c68e21c7c6fc21e0d7424b863bda8ef08791368839918c2c8ac5c56e59c408fcb777a5971778fc13e1ea29d13678210f712380bbdf79a2d04b9221e0f28d0c6661e60f20cc77eab9c1d20e28b5ca32e2228206f8c471d22d4843dc3e468427a124e101be086443fbe278b28213e670818c37a4392f214ebbc58cc04d51d2391b7a5c3e7b59325ba8f344e69c5c6301cd5a03de7751c3d6fe28223f81cd64ea915c36b41598b700e2f7553381494c564c9240eea3773c3ede3f07b7daf331be087c6d1c48e03f0b4b92343199a29d136c9b1c51990e20e461160893832345df0b72d0b6b5758b8cbf7ebc1bdfa6f7a13c63a3c88da11a04b6259b18e13c75d3ac1309e1ccd85138880e929fd46e27418ea5b65972c993afbf4e1c8da312d09283132f4984c75baa884490a7490e99c5cb8e31f1c508fd0b85b42f96f2dbd0dde2f90e283a9bbce03f0660c44c246e6fd384dc00636a83139862b59fa740eb108f841a74071e2313d49e14ec64cd780a2a3888a018dea259bc4f01e1f16b839a46950087cf7bdbc78520e083741b65a4189379dc0766c32f5e2c1d10e4ac190924564c896a83745c72d94c70dd7bd2de6a7cf3d84cd526b69ce93bce59fac5d474b77392c7a545622471771313788570df98ccc57bf2e3b93ed1f5bdfcf636c53e87253a4a77d6a0b4813499394571d247d4717881bf2de3b3a8ecedb13ac1ce8a3a64c33222549df0c9719b3a94128fadef8dbc45822458b971d1f472578d0dbd3afbcfdf4f0f9c5ce105c528af8f4785b049768704224a3abde4c56c893c8c80de2d1e9e2923ea63838a118b78988ea2b5043c2d0ba1d45046ef0b8e47c0d3ad44e2ea2b3129381e8c26d1e728ac463c511bbe2426491c558c37a0e2e36f392c7156a1bf2ddc70e5bc438a5c2a7c9456a0831588b044879c1251c5cc6662b27070b3833bc76f428ac4624e01bbef3f8cccea
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_20 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,134,137,138,156,160,172,179,192,213,225,348] 0x17f760fffc1dddf3bffd77774efee1dfd97fff8f7f7cffeebfff9bfbbd77f6beffd5dfde3bfb877760eeec0,snapshot [0,111,134,156,160,172,179,192,213,225,348] 0x17f760fffc1dddc3bfbd77774efee1ddd97bff8f7f7cffeebdffcbbbb877f69efed5dddc3bfb877760eeec0,snapshot [0,111,134,156,172,179,213,225,348] 0x17f760effc1ddd83bfbd77770eeee1ddd87bfb8f7f7cfffebdff8bbbb877769efec5ddd83bfb877760eeec0,snapshot [0,134,156,172,179,213,225,348] 0x177760effc1ddd83bfbd77770eeec1ddd87bfb8f7f7cefecbdff8bbbb87f769eeec5ddd83bbb877760eeec0,snapshot [0,134,156,172,179,213,348] 0x177760eefc1ddd83bbb577770eeec1fdd87bfb8f7f7cefecbdff8bbbb077769eeec5ddd83bbb077760eeec0,snapshot [0,134,156,172,179,348] 0x177760eefc1ddd83bbb177770eeec1ddda7bfb8f7f74efecbdff83bbb077761eeec5ddd83bbb077760eeec0,snapshot [0,134,172,179,348] 0x177760eeec1ddd83bbb177760eeec1ddd87bbb0f7f74efedbddf83bbb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,153,160,172,179,192,206,211,229,255,282,348] 0x177fe0feee7ddd87bbb677f74ffeedfff97bbfaf7f76efee9ddfc7ffb0f77f1eeed3ddfc3bbb077770eeec0,snapshot [0,153,160,172,179,192,206,211,255,282,348] 0x1777e0feee5ddd83bbb677f74ffeeffff97bbf8f7f76efee9ddfc7ffb0777f1eeed1ddfc3bbb077770eeec0,snapshot [0,153,160,172,179,192,211,255,348] 0x1777e0feec5ddd83bbb677764efeedfdf97fbf8f7f76efec9ddf87bfb0777e1eeed1ddf83bbb077760eeec0,snapshot [0,153,172,179,192,211,255,348] 0x1777e0eeec5ddd83bbb677764efeedfdf97bbb8f7f76effc9ddf87bfb0777e1eeec1ddd83bbb077760eeec0,snapshot [0,153,172,179,211,348] 0x177760eeec5ddd83bbb277764eeec1fdd87bbb9f7f74efec9ddf87bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,179,211,348] 0x177760eeec1ddd83bbb077764eeec1fdd83bbb8f7f74efecbddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1fdd8bbbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,126,134,138,160,172,179,192,348] 0x177760feec1ddd83bbb577774eeed1ddd97fbf4f7f74ffedbfdf93fbb577763fefd1ffd93bbb077760eeec0,snapshot [0,126,134,138,172,179,192,348] 0x177760eeec1ddd83bbb577774eeed1ddd97fbb0f7f74fffdbfdf93fbb477763eefd1ffd93bbb077760eeec0,snapshot [0,126,134,138,172,179,348] 0x177760eeec1ddd83bbb177770eeed1ddd87fbb1f7f74ffedbfdf93fbb477763eeed1ffd83bbb077760eeec0,snapshot [0,134,138,172,179,348] 0x177760eeec1ddd83bbb177760eeec1ddd87fbb0f7f74ffedbddf93ffb077763eeec1dfd83bbb077760eeec0,snapshot [0,134,172,179,348] 0x177760eeec1ddd83bbb177760eeec1ddd87bbb0f7f74ffedbddfd3bbb077761eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xdfc70637adbe224c6f823767042392cd4ea86011a28d0de427273891d506d0c754fe8da02fa9cd4f09c5db505c838ba17b799c1ede38ccf80a1e86288880b5c7082ff12048f672783e22e8e24b2a84f4188e9263a1101df8e2e71279498f8c743822d70893891c07e0d6f808fa74a1c106bc48a9d784f2178e4fbdf63acc9944ee204e81d28e4fbe23068e08c7c63a6ea1d7595eb793931c5d362c9d240ef7f87d1ef1bf13085d5bf83a51d15e123188310be10bc5fe3a4c2489845fe1b78890c4a60de15a2a435e8a30c285f45889a738ba82035e85ee16f07b80fbe02d00c28e9230c18506bd14685e2d06eeb80e5c8993130835e85ede6709b78fbed393a6ec9847544f10da18ea31818a3d6ce94c5a57911f5e42cc523ea17a12dc3559127403dfbe20f7ef6b7985d00f7a785e425d00f7a7856441ef0e2a6ab7bfc35deb70637d3c0030688b0eba3451120dbf87cc9326122ed152cc31103188662dcfa5f1308eb024611628b93e6a183c2887d9864c230688c56a2b391bb88b3833c1e198f01cc1a2316e7d2f8984758df0be491463451163d00c74f1f3bb1308eba224306984843c60de170d0c3ca224e02bd14f0a377116130b8a5c07149aec11f5c3e7b8ef7f87ef3331d0880985c48a4292d9926c8a5988dbc4482200f28d0c6628971a2bd2c7e03a811012d8e7447edefb69ce3fbda7a2889044091cb9f31e377fc05df0bdc5f24220a42a25e8ec4b64eb8799f248796d89c9868a1e68f2abc4e93bedde3f07b7c1c3f4eb887c68a3318f2a25c68a3438320be843e1e518c6ed380af71defbc85e2c5b417c0bd8dea4420ca0cc4e922e40ccbca613dbf83896ed0e921990f3275f7508974eb8c305f575537fb7514109f384f0df07148dcdfc52ac872601baadccd1f5c3edda6f7e3d23ee4eb8d146d0b9ce246f4876c3b41a189a786bc00e1ca34269f09e849330d93ef121be0d1443e3680f30791bdadcf199f15f84dbd63ac2d5d67eda5468281cda83314f9b6c4e921ba58b971cbfc1661270d1443e73d1bf0d1783520f84f424868a331df1577a0bfbbfdfc70fd10ab5f26318f9402db11a28cc4e931de10f18e97383a417c0cc4e3eaf017b0d14526895441b1b4b682614e78d17833bbae13427a124b521a28cc45edbd663691f843c345
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,137,153,154,172,179,206,211,225,229,348] 0x97f760eeed7ffd87bffb77f7cffee1dfd83bfbafff74ffed9dffdfffb8f77f2eeeebdfd83bfb877760feec0,snapshot [0,111,137,153,154,172,179,206,225,229,348] 0x97f760eeed7ffd87bff877f78ffee1dfd8bbfb8fff74ffed9dffdfffb8f77f0eeeebdfd83bfb877760feec0,snapshot [0,137,154,172,179,206,225,229,348] 0x177760eeed1ddd87bff877778ffee1dfd83bfb0fff74efec9ddfdfffb8ff7e0eeecbddd83bbb077760eeec0,snapshot [0,137,154,172,179,206,225,348] 0x177760eeed1ddd83bff877768ffee3dfd83bfb0fff74efec9ddfdfffb8777e0eeec3ddd83bbb077760eeec0,snapshot [0,172,179,206,225,348] 0x177760eeec1ddd83bfb877760ffee1ddd83bfb0fff74efecdddfc7ffb8777e0eeec1ddd83bbb077760eeec0,snapshot [0,172,179,225,348] 0x177760eeec1ddd83bfb877760eeec1ddd83ffb0f7f74efec9ddf87bfb877760eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1fdd83bbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe15923ce4c712231874f7e9bc7e1e8762380343647e281ed6a2379a2d40486cd765526c50e4c5339b12146407a41230c0436c9c83827142bbb06dde9717f87a320e226f7f7e4a2723387cc3ce9a81a19c4f7e487038f928491f06244bac018d2b1e38f8d0c3c01e66313c393881e678708443c1bf2e02ef386861e00f32c19389c1edfa128491fba60df86f8b8f0b644a525d111c2a9099ba945642e2110844bb749d649c18b7e9bbb513a678c562112649e24423c2b11fa7ca3a4c622de912135299e36b42db7bedb458befd060af2138257a0e6c8381681c953899ec11fa12d63dbbbdf06e9f835bcb43812ce0c4c664f0a2210e0c620f02c7a93b1e5645319b7e9c2a4d43c383c11d222c27308865974f012ce93a88844170ab7bfba6de3efc77b5c26b9c06506561e0191efa53622fd1978780b7a5c9defb2d56ae9f3a5a21777d3bcb2471215c007172fd265531cdb08654269150f474c71c94bf532044b2240e4a45717d1c04ddb1de3aa2735362ca63012698e2fc2e39297e96a0368df96fd7799c3e0d6ac210c51de3b90e089b947e3008d15e8e89b3aa5ceb7e2b6ee2221cb7e49cd4d8c778e747126feac20ee475464e8c3567f1e539d1c49611bc7e15efd53ae717790c77abb4c8b222a710e36ca61a2879d3afbbbe0cef83834e1b6fea7806030de79a329993a8e070db7f6900472441a6c60cc71734309a77b5be0e1ff149c8cc9b31c189048a2441a28580dfc6ed4d423413ec5db8f29cb838447e239375c385be94d8a3737bfc50e17709b7c22f70ee26a4e249c4198a780b93bdf6311684332458784ad5cbb69bd3891c9468a4582fb12048fc458df96f7f7c373c4e62781389be90f38da1e52f1e83347bd6ddbf21c13ca547fc2e500cce26387250f41689088712af02d22e641940b0168a0cd1fce246ef0b4230d0cc8652e65be939291145dc1990ca36d03df066e0c70fb769bd2deb70e50601f31d236a144ea1938f9d14e4ec4b83121c06202fa8323799b6871050c97f83de1e78e40df038a73d3976fcb761bd68e31824ea87853971d154105d40f9f0789424986ef0e193a01f32521d28e8a85b0f786d8b729bb58c22f86d1bf83aa12913c28620f7975165a3451a187a1377bbc625867d5f89e12d0163035845b63bc1f20c9bbc
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,116,130,168,172,179,194,211,225,348] 0x177760feec5ddd83ffb877764eeed1dddc3fff8f7f74efefdfdfd7bfb87f762fffe1ddf97bbb17f762eeec0,snapshot [0,116,130,172,179,194,211,225,348] 0x177760feec5ddd83bfb877764eeed1dddc3fff8f7f74ffeddddfd7bfb877762efee1ddf97bbb17f762eeec0,snapshot [0,116,172,179,211,225,348] 0x177760eeec5ddd83bfb877764eeed1ddd83ffb8f7f74efeddddfd7ffb877760eeec1ddd97bbb077762eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1fdd83bbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xe0017e8e4a33ee0f6f6964c9d723e923d1104b35a021a997ab50ddc271383ca273c8b1d443245042f316b801bf1df95ce03a6b6645407cc9484810e991113884b35a42d0047e48117c9c44888b6613489949b8c6245706b385d479e0c1e45418b504e212cf771bf179488443d0a277102743801be23a51d14b6cb2e59312046601d12d9074e3821994254ce26391de3890dbc8f6725240b1e4ee43ca0cd3daf7e5c3e5836f4960dbdae0f0c9c3a89b1247225837c1e57001c950bb0c96d39e09096e00108b80043c6601b78e9043dc31aef70637dbbd245737791201d458c6f686d13200df07807486605a82c60e4a85d5191dc8c5624411fbdc5baacaae29a8fdb605c71919c4abbdc3ddf6ef4b859bce4e24778be44586da16d965cb261b40866648a2e2fd706115c8901219dc8bf4b6610c8da3859bcedddefd10de48e392887915c6021b43c2167cb26647a78091cc623cb890cee475e5b3086515cb3e700378839a1c9448327491dc4ce1f0ec07488ae10cf0bb769c2a2fd17b83a2af30e28701c00db08656f2d0f26f1218a6a43ce9a8392921778fbda44b2240bdc1f30f79e24b8c46e12e9238f051f8865525dbc471122217b93509e024710993521b20d71b6cbddba6de3efc77993385b527d13cc8ae7006f4b83c31c0df0d0c3d03310f33c78e245da58311eb7b41e7df0a22037448e259a864b829fd5b32cb8cbcc9d86f42890de48e1959c5f8a4f1e78416385a95de5836f6b83dbf1392976965cb2618e41fa8fa5da63c9116384a0157586642faf2916220e18f3c3e5836f4960dbdae0f0c3430aaf30bcbc22bbcf29247ac649495de3af27d0966179a4ba95098cdc1aef12ce8fc6ea218a46b855c3fdf8ef6b79dbed2ed2cb964dbe94e222f8c70b667949d7abbccaa647ac9b777c1adf03800be45ee18586e9e1471738911f05fbbc77841c943ce9c4647923b776f29199176910687042211a48c686f39287998c4cfd39b0dbc66c23f23f076137a725df07015e68f2943787998c49a81958c9c3b0da95788cd88fc9e042f8798b825bddf8ef7f80b32419b06f88e471237ccce8e6c3360f3976c8fdbf4dde6f8787bbd2250923c66c9bd392976b7d3c1a59f91f43a447a70d922778ef6b79a4898b66b1744412cd456e1b78193fc5fa472
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xe1ec2db84dbf83c29c4466c7458e13ccd67cf33e1771238305b418f0c520f85d06d41d14e4eb002da0c790e507c649ad2071c24518f700165dba84e2189071ce00123886515c89686271003a61cd1900c7b88935a44b0c7b8989cd108ac61936896b041bff7b5bb46f30c8165cb26e246fd133c89644217b9c0107c647a6e912cc4b0e29bc45edc1a6310744629c4418c07373d84545932c19bc4caade9428a0fce002f917b9e8c8ae4486f8960a9e179e5779e3cf08e0d6f39bc4b264379c9490b0a283f7121bc43ac1d1225b84465e7003711954c93583525cdd7bdadda6f8071c2452ed0e38b6c4720ec6fca63cb1eded2cb871c2456479244476f256479244477c18e266f3965dc48122bcce40731eb9c70b93886241c7211091c48159717696905b62d7074f7e448e0c426888dcdaa5972bbb7b5c440e987483365da2d72bb96908a886e31e18cc3320dd11b9e4b5de1d81244477c18dceef3b8984440e99c310d50dc901d775e66791e1f2cbb891bb43b788ed67d89962d51e54ca23b3c1195471e77e108c77a388c9c2f90bf784cb89e1ee26519ab8559f08dc462a271e91df8edf1c43b78cf86655dde1370f5b8ec8b8de9dfb86bc5186e11c93fa8534fb6fd778ea1a31c9370c48a052fd06b83585dae22316910499e0db1b88f226393c12de067c888dd60844f22a2fdf10eb11504dc31ca8bf891c3fdd36f3385498e392a1c890a8711848c0535305f224111778671bde621c867c2df0f026c60bfbcf4d892477be71b22c16d0ba10704cb11603b871259a9d755eb47ddd2ef7c985c2c2228c245ee33a38def337a49c44d512463f8c522156f48eba7582c686f8e2e9aa59a9c5c3804b38df6fd492219b0f013b5eb06255c498f8e2e1c5ded623e37632bb9da6a932bbcfe1e930890ac80e16f014984211248f0d560a7126f43c783b8712582ef7f890579de9701d6dc37e1c51244985be96d60b51456f81584326c922b483759c5c90bbe0121ef496f04ef847f1056f1c3e4dd0700dcd1f15bc1c95691c3f45722a0e742114e6924512c5d42bd15db7a4b187002258e4bbe0e1f4ce16dc7963c15ce7835c48e156ed37adbf1e158650312c620ec3cd1e3ca5471017c866c3325b3128491e1e75b32cf8dd44b3e1f6fc467cc620f02cb98b4725
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_21 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,153,160,172,179,192,206,211,229,255,282,348] 0x177fe0feee7ddd87bbb677f74ffeedfff97bbfaf7f76efee9ddfc7ffb0f77f1eeed3ddfc3bbb077770eeec0,snapshot [0,153,160,172,179,192,206,211,255,282,348] 0x1777e0feee5ddd83bbb677f74ffeeffff97bbf8f7f76efee9ddfc7ffb0777f1eeed1ddfc3bbb077770eeec0,snapshot [0,153,160,172,179,192,211,255,348] 0x1777e0feec5ddd83bbb677764efeedfdf97fbf8f7f76efec9ddf87bfb0777e1eeed1ddf83bbb077760eeec0,snapshot [0,153,172,179,192,211,255,348] 0x1777e0eeec5ddd83bbb677764efeedfdf97bbb8f7f76effc9ddf87bfb0777e1eeec1ddd83bbb077760eeec0,snapshot [0,153,172,179,211,348] 0x177760eeec5ddd83bbb277764eeec1fdd87bbb9f7f74efec9ddf87bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,179,211,348] 0x177760eeec1ddd83bbb077764eeec1fdd83bbb8f7f74efecbddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1fdd8bbbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,88,100,117,126,172,173,175,194,195,348] 0x577760eeec1dddd3bbb877774feee3ddfa3bbb2ffff4effd9fff9ffbb877f62eeedbdddefbfb5f77e0eeefe,snapshot [0,88,100,126,172,173,175,194,195,348] 0x577760eeec1dddd3bbb877774feec1ddfa3bbb2ffff4effd9fdf93fbba77f62eeedbddd87bfb5777e0eeefe,snapshot [0,88,126,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877770eeec1ddfa3bbb2ffff4effd9fdf93fbb077f72eeedbddd87bfb577760eeede,snapshot [0,126,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877770eeec1ddfa3bbb2ffff4effd9fdf93bbb077762efedbddd87bbb577760eeec4,snapshot [0,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877760eeec1ddfa3bbb2ffff4efed9fdf93bfb077762eeec1ddd83bbb577760eeec4,snapshot [0,172,173,175,194,348] 0x577760eeec1ddd83bbb877760eeec1ddda3bbb8ffff4efed9ddd83bbb077762eeec1ddd83bbb177760eeec4,snapshot [0,172,173,175,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb4ffff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec4,snapshot [0,172,173,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb0ffffcefec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,117,157,172,179,211,231,348] 0x377760eeec3dddc3bbb07776ceeee1ffda3bbbefff76ffecbddfafbbb0777e0eeec3dddc3bbb077768eeec8,snapshot [0,117,172,179,211,231,348] 0x377760eeec3dddc3bbb07776ceeec1ffda3bbbaf7f76efeebddf8fbbb077760eeec1dddc3bbb077768eeec8,snapshot [0,172,179,348] 0x177760eeec1ddd83bbb077760eeec1fdd8bbbb0f7f74efec9ddf87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x2428845376738e20efd534c49858ba75dc3e2316f69e0898473a4d69718b5c31c0e9efa56ca4a4e1f7065bda73a6e792603c09e21290938984625e03f0151528a36f69ce9b9e1e01998cc56f2345326bdb068a233e28ef8641624659fac5d3e61d30e92804dda4e81c71334bdcf29e0d4370dbdbcede3efb5c3e75823e91e964c77670fade468a33164fa7113ec8ae3972d9938848f8349c1046664d1088760be4b1737e8760c9ac6d11a706b801bede2b87983c1bd63a28cc53c29c4df16fe37961e60f00ccc6622191088c9d6a29c4e0f22b96a2b26454225b8885f20ec123d389c26df6f01f85a6011a28d0d91e5c623531893a07603a642b53888bb108962035a78545df0f9e69c1ae0018360fae3378722ef8332154e416d8e5cb2eba9a71385bbe145722a0c1a75d45722a108831c500a75cc1a2311c713703e7c4cde7706b854b665bc98356a25c61251cf44229f3799f10785cb902520929434a0c3c11284c1a4c2e2822ec732caa4c95cf8e8a4a4597276d64c21957712053aeb79e0f6fd2e784a4136a69ebbdbe0e16a64abf64a45bcf15f87dbb4df6a0e0b2031c108929164c491502b6d0328b264e212937a4c5a2db1cbb84c4c2b058e8ce7a7108f898353e660d5972c98e5c5b6e1326c49229c4deb6fe1177c1862d1285389c1edf4ef7de685f21b4084563c749e0d27da12506263a92cd64c8d084f4249389bf44e21e44f048d01b412cf7c44c262d2788e8a72519f0cd997ab6a2f7318ce4a3f04420f591505ee7001d9e3d31dc575865031832b0e2a2126e45ee70070fb759be07a29740e8a736df927113cc1c5a3e9245e8cb062d91e60c2264d99cabcd474a2ce1eef84eba7585a82d00e6c33e18686e96d4f1e7840c2c37d1c520f15d860bbcbded6f81944c754f90760464f346fe37a1457c3d19b37f1bd1be03e529149c0f465c4993787dbc75b517b91204911903918749bd20ec6fca3e26151198641e8cb06ded6fd1712a45326c80f12ccbde2406503204814f11d15e8cbb244b31e194cc9d5c48e3cc7c896e2071137c5c07dda707915c8a85b31368c7ce2011a7078e8af751c118f8462b66df070693504911198cfa4071e985b37f384c767389220c48623b45713696cc38f118b9187501d82f90e4785a2342ed0ea04874b4
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,136,141,160,172,173,187,198,348] 0x577760feec1ddd83fbb1777e0effe1dddd7bfb0f7ff4ffeffdddcbbbf077779eeff1ddd83bbb077760eeec0,snapshot [0,134,172,173,187,348] 0x577760eeec1ddd83bbb177760efec1ddd97bfb0f7ff4ffefbddd93bbb077761eeee1ddd83bbb077760eeec0,snapshot [0,172,173,187,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bfb0f7ff4efee9ddd87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,173,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb0ffff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x51392603e7be03010da06fc71342526a43dfbd643c879f7c1c1a50ccd3c34e45f79a1d703de1e72e406bb12dbb43aa1d285d41ae2e432f786ac75df9115834e19f2808890768e34b0507bd97bbe5e0f2bc18ea9e1263a76c3dfc2ee0033a91747762638e086f83821bf7069bdadcf98fac5dc3ef0dde5bd3d6549b13ae079435af355956eb0e3e5ae23f2cab761bdfe131d7443221f263bd3d1f57538f4a87d9b6c933c293fced68d01c52821bf87913d208dcc8c78527788dcf488d03c8f14b899c2d7c8d1d59123330d3867d40271f11b98e0715bcede9718f84dc076f6b73ceb0b2a3b59c1064e3335a8ace44e0f2547d5d4f862a2edf2f01dc647722d10a4e144cb559c889090247e9a73d993b621e59526c6eaab39de71bfc4489d012ed744e20b19ded6f7f87c2311163e444484e0e1aacc4b8b06911218f898e37cba9b7a1bbd7551c10dfb835480834a8b1412871e134d896309e679ab77b85cf051122de4bc6b77852a1c787dbe165a8ccc4498903b81d713621cd3840fc0e4ce46199c7a44582245a8b91b121be5e1e93816f2b51e176ee7836b312209808bfc21f1b42d7ce922583381990eb84c722f8798bbe31db041eacf391d27ad2c2f78f2135955d577be75c851a76cb404503ae3e47787c3e5ce22e898fc2ee0f09844b2f2183386b4db23f042516b86315e86d50c606207491c10dfb121bbadf06f1eeaaa013a498f84483821bf7067835c39dfa6f7b827c0538fa1c9b50870250923c3a81d34fea120b68da82ea12ce0f85b46d42220ba9c2adf88c29b4c5f219b0cc98ec895af226e86401d8e03efcb80074539b480d63c62b6575d06e612138e93801b885fa2f92cf83921d144812460da2192669d7998bbd2df132d4748b663af331564c76f44a427a1248882509dbd3986eb18627203ce77e3d408c88c63a4e0cac78bb485d389272090a1e6662ef3b801c2ae13706b7c0b2e2fd0da112c8903340eb074837710f08646d03ac33419809ba221e28706d15c3a4123198165c368e166f4a3cac4b909c189c00db02f94749beadd750418ac6de2114f90c803b08c544a8c803b0cd7e1ef06cbe5c00e136fd13ea9ee6d28d153767603a626edb4a48e300acf89b877e79a1308422a453d470637dbc00306923d3891c56fab75cc2a760
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,119,156,172,173,187,194,211,348] 0x577760eefc1ddd83bbba777f6eeed1fdd83bfb3f7ffcefeefddf8fbbb4f7762eeec5ddf83bbb1777e0eeec0,snapshot [0,119,172,173,187,194,348] 0x577760eeec1ddd83bbba777e0eeec1fdd83bfb0f7ff4efeffddd87bbb077762eeec1ddf83bbb177760eeec0,snapshot [0,172,173,187,194,348] 0x577760eeec1ddd83bbb877760eeec1ddd83bfb0f7ff4efeedddd87bbb877762eeec1ddd83bbb177760eeec0,snapshot [0,172,173,187,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bfb4f7ff4efeedddd87bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,173,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb0ffff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x5a82830462e2344ba1e56cfbcb4fa97698daf052318c7037c47e6e78c808fca095bcad078363090ea918d911be9dc96f977e9bcfe0d318c3b85b686e22a08ac1d50e92cb8b54f1f6318ccc3c06ee242efc77adc2c990276ceb01e00eab1b4705be24541d28e8b47e64f22589b8763276935447eb66858a25b87dc3559716d960dc44df296d95dcb505976fd3751374502ac993a63680f026f597aca23aa1260e951c55a82eadefd73151589c04325273b1f16f8911bf26a9dc1eb2f38e006f959724dc1d60938495c2be1551f898e7701b40780432b2e51593544864c750418f875024a98e131ccc95dee29707aeaaa081253d3c758b18e174370b447120ee2c61389bd6dfa2830ec6624330091e95747e26e0e08ee43903b95cc56dcb6631f1d5383dc48e166f3263c2194deb2d4e74b260ec2bb8e7419a2d16f5b768754332131c7508e010c9dc3856a1f1d42804f2236810cef95c8d1e1798cc71456a014deacba3c2b261ed0b005a0c9e1366ed1973c3e3a2acbb7f1c1ae22715f7a4b6659f376965dc3e1b41d1538920331f0e0968048fc4b2788705be266c1d28e8a1d40e9c28ce2046e3a487637a446e4482c6160dbdadfa3df57654a967533613ddbcfdda52e0f0a8fac482ec88a0444845a3856af34d84191af837bcfdd4b3a99b1be5e0f2c603aa7494262ec99d4cd8e17714197a8b25bc88ec94f0a486e2e4094f0dc786929c48a9081f70ec03ab1c0439192b7adc4ce1671e16a08848e2ad9d67ef0338fbd6d3fa625253ac211043b01bbc313771c1edda706b881c2a24c22511109c439b37ec8dc1d20ec0c348ae4723d494383c1bc7e1ea7b997a882df2f07962e1dc38427337adbf16da0e42c115e84390c81e0731e2db16006401d30eaeed1e05bb05c82d406401d54e6c7490e51c511623409ba4b64e207243841e058bd2f9152a2c0f02342189c1bde7eed3883c408e908ede4a71f6da074ce031d211bbc9779dbf158c16d83abbb0e282d41691ba8dfa709b7e48be459129d6907457a287a0339bd62521285680dda22b28319b0cbddf2f078704dda5139d28b8eda87a2a3e90e0785513923d5e45ae16620d87dc91a7b326c48fdb9259557693627101d26f690e1bdfe132d488fc1e83ae6f583e7c1859521c0e243a483e582a1b8cbd
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xde6bc155d4b136d4ac4c3b9bcdde7eef3761bd627688c993a8fe50628156a0b404442209bb4dbcdf12c20ba8dfa38fa2c9e8edc7502bcc467cf4523f07ad40bbe2ddc7101b4c15e4da9c953c233e0f7f06197a894444220abb447c3950cca1b9bf2ddc281785508b23b08c0e5433284f21c13c2f5757526c4665bbce0c36f035a9db786ef8b7f1be538908b0464f200f407bce544980e287008dc1ef0f3a7850e01efdf2ef7b7c1c1be0d701d6448902f73231388c71de917d98da36845431c77c41ef3a69ce4eba3360f989289c04c73b3a7cd15c4c7e156fd1c005f22f711e86469ee2fd225c8fa47a18fc1891a06db16907cd32a710217abc64025b5df8f0a837dbdfe133801bc476bded2304ee48ae1b407cc432e0044b131db629ee4e2387dbdaa0c3ac168c8f61c00df931f80fbe5e0f2c00dfe3a410f378912c8aee0c6f8b7dac8c23e115d36347711991d8890b664d4acf8ec66de4f0a22384dba7b056f2c6649b122a2cf965c1d3242ef883d03300e8efa43dee0f8ef274c656b3ede19d28e8a3361992d9967c9f646e0c3038446a19f32316cdbdfded27f5c41be2df2a2511109e10ec21c066533423b26790e09e1ded706067dc26df887bf7acdb42408cc165cb26af412d98da47e19857a1bcd06258f6f6b84c1e50cd1205e10b0811a08c8bbe4c24fac71ce021a30cd96395f084abaaa7d4af02211102817761bb4e006f5b7e872a4fa9c9c6649ee438128491f4a54e68cc98eac63441129e13c8702ed0cca94aa1f901d829eb2f384d5119cdd49e6438177c9aa37783e119d0e0763513f0c78afbdae0c6f943e65df0e2a6c4466232a3b8c06ea760a39b6e9f863bcb19922089669f539b6f4867ca272e38ddcbc67633a5311d67ef25786f0adc41be278591b9c68ca25d927b9388c754f71d60b8e9ee3b18890ca24e01c108c5e8dc2be03ef8896709e4381d8f7c49eee0c6f837e275811b88cd6aeb3f2f1c2793bf5d850fa6f1bcdc2a4faef7f7e9bed0f987bde5a710199079d0e04a12479d293dc5da0f3923d65c9c43a287a37c5c2b86e08910e109e65e976866484438a0c799189cc50d0c60e24c4e4396f2f787be2df2efe06022f95b3a6f510a8a36e7a1e56cf47f4e21c484947ca26e8a9b8b70b96d3ade46674764f16fa7777c1b
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_22 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,88,100,117,126,172,173,175,194,195,348] 0x577760eeec1dddd3bbb877774feee3ddfa3bbb2ffff4effd9fff9ffbb877f62eeedbdddefbfb5f77e0eeefe,snapshot [0,88,100,126,172,173,175,194,195,348] 0x577760eeec1dddd3bbb877774feec1ddfa3bbb2ffff4effd9fdf93fbba77f62eeedbddd87bfb5777e0eeefe,snapshot [0,88,126,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877770eeec1ddfa3bbb2ffff4effd9fdf93fbb077f72eeedbddd87bfb577760eeede,snapshot [0,126,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877770eeec1ddfa3bbb2ffff4effd9fdf93bbb077762efedbddd87bbb577760eeec4,snapshot [0,172,173,175,194,195,348] 0x577760eeec1ddd83bbb877760eeec1ddfa3bbb2ffff4efed9fdf93bfb077762eeec1ddd83bbb577760eeec4,snapshot [0,172,173,175,194,348] 0x577760eeec1ddd83bbb877760eeec1ddda3bbb8ffff4efed9ddd83bbb077762eeec1ddd83bbb177760eeec4,snapshot [0,172,173,175,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb4ffff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec4,snapshot [0,172,173,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb0ffffcefec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,137,141,172,175,194,233,348] 0x177762eeec1ddd83fbf877768eeec1dfda3bbb0ffff6efed9ffd83bbb67ff6aefed1ddd83bbb377760eeec4,snapshot [0,137,172,175,194,233,348] 0x177760eeec1ddd83bbf877768eeec1dfda3bbb0f7ff6efed9fdf83bbb67f76aeeed1ddd83bbb377760eeec4,snapshot [0,137,172,194,348] 0x177760eeec1ddd83bbf877768eeec1ddd83bbb0f7ffeefec9fdd83bbb077762eeed1ddd83bbb177760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,141,172,173,175,193,194,198,348] 0x577760eeec1ddd83fbb8777e0eeec1dfdebbfb9ffff4ffefbddd83bbb077f6aeffc1ddd83bbb177760eeec4,snapshot [0,172,173,175,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb4ffff4efec9ddd83bbb077760eeec1ddd83bbb077760eeec4,snapshot [0,172,173,348] 0x577760eeec1ddd83bbb077760eeec1ddd83bbb0ffffcefec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9ddd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x2539292ea6230595a2a466c1d85060750e4acd84f09c943d01ef6d4acad0f24686e5a89d3aeaf1de6efb78afc393139d28440c5a79488b09849ee0c0ef1d657c3f794a789eb6b5b5a9989f777c001b5b11c36d08b4e82784e4e9db21eb11d12fbc3baab1d49844b379486056368a9312a28d8ea4985061d144941d8e13138195cc9c661283067c9e27b3238787f7551680b1088a87050d26f4e55be0a5489284fc8e1466d1f3800cbd6511ea471e287122be4eeab1cb502a789eb69c45d907826e8e345831cab7c11cbdda71338afbf165eef956f2b1b2d9a3059b04a486f472d914c7878586fa38dbb84e209a8462f7d786a3359b0a1adf2efc77c5c1e451a25c3c01d858db1693ae736454acf94029e226e1d15e69c26e1fef34949737513a7d894ea0c50296d86603200ea874ec1424a460971de8a725de3a20894fbda79891a54029d0de92c6d182882253891779dc265bca8216729f6253a83140bc48df2ad4140a3b04eb929c3de4a4deb525d690a2f466a8303aa1d49904dd140a72a32c9944f30246122b8a8f38261276a380f04a3e32f1498a0479865cf103889bd2e2b891deb4c9c444220a3ca2470ea89148e465111b93b04622e30cd066692ecf68f4b18f873bcbde970016905d419f6f5b84dbf1e1570ac6d7c186270c80e24f2957813a11c2c4e4fb70f491e1e40f38cf839a1ef2e836a37d274539b27d84581e40f3a8613ea4a1395238c9c84c99b13298715c3dbaaf0e4e94c8b0f0076067c4e82371895944c7544a2220c4a46ee15123d09846b162074d38871b38627110983324eda6c4468232de5ef3f801be10f7879d098c75247ef798d2252197c796eab0652e08c7ce189a95b32cf909fbc3df8acf93ecf0e0ca064379bbe2e15ef30e368302da1630358af82218ce85e42d42c821c8358c755750ce93ea717222918ce2230516a0bf6e7419f0af85785a9bbbdde6f8aeabbb4baa88c98f3bd2db82c218c633e19d079e0e09c49901c5f7690dc0f06fc909e72a1828bf4b83be2ddc16d035884a5846f78f0449819d27d4df25d46e036b13a671763a8ce85f21badf16f7c2bc5d42e807943b89bdddc6e515d41e71808c3465e7547949bb1e3d0a3845b6a6146b9f589a7d82bc18522c437b7bfbf5e1ebd99894a2f3129d51e52f1e
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,118,141,149,172,187,206,213,290,348] 0x177760eeed1ddd83fbb87f761efff9fdd83bfbaf7ff6ffefbdfdd3bff07f7e0fefc5dfd8bfbb077768eefc0,snapshot [0,118,149,172,187,206,348] 0x177760eeec1ddd83bbb07f760effe1fdd83bfb8f7ff6ffefbdffc3bfb07f7e0feec1ddd8bbbb077760eeec0,snapshot [0,149,172,187,206,348] 0x177760eeec1ddd83bbb07f760efec1fdd83bfb8f7ff6ffeebdddc3bfb47f7e0feec1ddd83bbb077760eeec0,snapshot [0,149,172,187,348] 0x177760eeec1ddd83bbb077760eeec1fdd83ffb8f7ff6ffee9ddd83bfb07f760eeec1ddd83bbb077760eeec0,snapshot [0,149,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb8ffff6efec9ddd83bfb077760eeec1ddd83bbb077760eeec0,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9fdd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x66bb7d5e1c8720f9b35d98ac7557e318d1044a764789688d6870513f063833be543917b83aa9c46fab31591fbf4de73800be45db0df07048c733898e36a90c4daa179069d8b5ba6794efe37965db0df1bb0dc4472794eec38345da647a3258c41d137891b98ea872259c749193bf459fac5ceb05e31990cc0eba47b19b6f49f1817651f2325c01bda4f3277c9b44b64e21cd9193bf2defadc96d48c96512781388c75259d25c8dc9c427013696e48c9df2f06380e5ee7002327855be1df8f09b827bed5c492146fe9f52e08cc8b64f1e4d3a798b8a1e5579214cdac4c637cac21bfacb9130892b86bbe1deb70e514e1ef1983c7898dbe9468b86c90a9f5441a7d46601cd5846f6b7d29e623b098616ef6d845f001e169f54c73c218c8f40deb2dddecc2213c1f0ff87a73939547bce94f2978f131a13d0622e291c8e95be2e1ea79898ea194629d703de8a78f7931ae70754794bc7b7eb35f2639e65e801ef44dbd2c38a2fa50cbc2d6101c57a06ef37ebc3ddeb6f793621eb0f2a799b5373a3ae1ce78325eb2db27d4bec9f6644131918a8a75b39d34becf574f7528477733b3a6ad9e10e772135437e676b672fd418f8b7bbb67718e9e80f1f0f7ef78f062210f7bd01e3fc3f44df0f53627120f43d00eb822c3a687bf833bcf2ff882c8e43180e6a7cced675c264a82387ab5b5a9989c6d709e0f32864c0475c3a6bcb46749f52fb17c98e25d444b22bb7c47392ff131c3d61e88f7a8653ed0620f2acc4883be2dfa14e54329d34c7218838a1efdf4ef7b85cb6a1da1808eb874de20f06c41ade26e23d5ced66272fd41f10e5334de6129c3e6b53595c18988fbf4e1317c96cc4c725b07cf7c48960f9931d3c1c1edd61d356a448f3a2acaced675c3b1931c4482217ad989e3ca76b3ae2d4d656f5a6fc890c8fc19a0f5b224459c63e0d87963ca6277adbd177da3270f32cad0a71e5df0280439a1f30f7efa5c642581162d6d6551e5e2670f784d1cb86b87cced66273ae708b7bc4c73c1089064e8e10f21e08930f293b8136f801c265adad4cc4e76326388c04510dc1109dc386a9e23c12d4143ea183121e09164a18116136cf0438ae1cf14384c38e1c5322498fc63e0defcb83220de1593b04762325a427d53c47703a6989c41bc2c786989c3e6b2b
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,136,149,172,175,193,194,198,217,231,244,255,263,267,348] 0x97ff74effe1ddfcbfbbb77f7feffe7ffdffffb9ffff6efefddff83bff87777aeeeefddd87fbbb7ff60eeee4,snapshot [0,149,172,175,193,194,231,263,348] 0x177760eeec1dddcbbbbb77768eeec1dddfbfbb9ffff6efef9ddd93bfb877762eeee1ddd83bbb17f760eeec4,snapshot [0,149,172,175,193,194,231,348] 0x177760eeec1dddcbbbbb7f768eeec1dddfbbbb9ffff6efef9ddd83bfb877762eeec1ddd83bbb177760eeec4,snapshot [0,149,172,175,194,348] 0x177760eeec1ddd83bbb877760eeec1ddda3bbbaffff6efed9ddd83bfb077762eeec1ddd83bbb177760eeec4,snapshot [0,149,172,175,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbbcffff6efec9ddd83bfb077760eeec1ddd83bbb077760eeec4,snapshot [0,172,348] 0x177760eeec1ddd83bbb077760eeec1ddd83bbb0f7ff6efec9fdd83bbb077760eeec1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x123889044189b17c867c948b2626e6f3b854b635ada8694022200ba85d237ccd46612d8d6b6228e286f838be6272d11d14704c8f58dabc58ea22c454a28c9844a44f73c88e949e025208a144eb853af16f4602b2b39b318d4343a24d31bf510a74adf1700387222063a9308966cd87912c185f27008e5a8166c307e787323d88eb6659f286b769bcde152caf7cbc53e0cf0684148d025b0df965c4a739eac5ce7048f23d1cba62e5df23727994304a14f73ccde0e58e2bd0b5091e46e4f30b489422c0628212835eaf0991ef877bfbc32ed0fb8b6c3905c827b93504a1ddc6efee7260d23422090e01af179119d60c5b6631eee2bbc5df18c071435ac8c6d56fd0e48f21306ace4e70f0270fb7b560c5882c228150e0c5ae03eeeb7cbc1e4ebbc84eb01f363aac2c5dc5882c231c58c6a1a43807cd418ded0d7a1c23941f386e0bc85dc58470fb18c3e7c2cddc70b78544a72525cf10d43823a511f61b83824d89d8c6655dadf287cdbb49ee26e123ce983a486e21c03e7be0e0c6f39e42b2e6511d61c3eb575b32cf970a4f33088e0846e61111908c4c7dc404f77078eb08f626e1d8c46e9ee37585e4e2646e44422089b89ee2372cbb7e8caa647dd4c6eea1f46493737c3c3f11908c143ef75e2270ab8ae5e36751dc93be9eeb9e2d98eba8d0259a8b93ea220e0c5cf13ddc1e4f3277d8ea736259b6d11a04b64dea3eb83c1c9dfa6fcb87d1daa3dbc1cb8d895900b2a91935d86d5287d3eb07f64f419d65c76f0dd707a403c538e39b6d0e41ac628263839243017bbc23769bc3e2ff0ab7bedda6de1c9de021ac3a50ddd8b488219f21a98cc33e502b914db6b40308b881eea46e19f7111945c50444388046e3821990cfb83074a5b31d8c66433e4446f9775838211b9d8cc22b4058438837c5bcc7c02d40e947365062814967bb831d0880966f6a5859844dd66e6649b8d1435bb8e18a7b9388c63438114038ab0b2e3b23f7c5be57842713787c1e7be9d8d11076f5831890f235de4f727124024502e3b23d0e1be5e0f70ab7c1c07df892bd6901f34f9a75ded8c626293695e04b3f58b978e8ec8c9647b18891ef022e3a32591ec62845bc08b8fbe1df2f01ca023200ea976891fbcfdfc1ce0e5caf20db06c8e4ecc5438128491ef59122090c94e870
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xdf2a2f58ea4c24fb2c6c6d6dc31848c05e3c2214e99c45bcedd363aa7d93dc9d3de7eeff8377392c01c6d3dc9e01b5c6f433e6010bcb70e3b626519d2711e529c8834f122bc3bf1ba570ade102f90cfc6f9bafbdede1dcc45ee1eb3029805bafc133bf1dbd8b459f0e006f861a30b596980474a45f23594c05881ac300879f7acc6362d6f0ce7b08f1b59cd93a0b2d0f79805e89be58f0f06f7c489411093748611e150fa7b86d6b3e4441e0898508f466b39c6fc3b58529ea09d8ca659f18e9435c488f0f06f8571bb13e89944c236b8529cab873bf1e20a864f0472a31392cc94ee3543ca8656b6b2b313a74c3ce1ef506704f801c19e1af01c9464a0851b188c4e36b503a325bea9c40db06c9e1c8c97229df940fc35df8a73dc20a013976fa785620d3b59cb8e2646e46494493c0c62851989d8c498d44227c8bdc76b595a7818c4b2b3b5c7977bdc53e0c92bd3a07603a6129dc26df5464ad00ba81f34411292bf0382435123c3e674558dac653888bb438123d9144dc0f9f0ff7c0f7131f1371410b31306ac64e24468585dd4c9b87855c2a1c37961ae58c992ae63bbae18ef97830b0b5830bb997ac4e2c41611918a1a0f9a830949bb8e2fae154a860d39c275f883c1e6fab75cce660d26d13090c484a65570e5eaef204649df9c268a342d8749e6707f598c19506ef1e2dcac660feb1b833a28c8fb1be0e96f97727c318358bdd6328a9306ef3de685da17ba75d8f2f33df4a2a5e11bc3e2feefd8ea3202ed275d3a1361994c23cc1a47d59c9834984b1bdefa30787bbf8e20f001bb4dbc5138cd8966a0c502eee0e8a392122b880efc61182ebdd7888a0c502be01b80b485a032f451e3824eda20b7f04b319b0cc90bc4c263af0038a026512d13711ec38e7100e0867c3361328984c7dc445b341a4476f3371070bb831bcc2cf86c8e284570e091ca6c29c863193089675da1990cf93887366318cd86648c9de3f07b7708c91dabc3b79bc263bf1dbcc230695b32cb970a237e0f330594c4ec65832a991f7535c2acbb881c31994873438ac9d62f5d0532fbf838a371db52daa626a32565c5a10df4289627be1e1ed75c36446a58da712117067de6b11d388f08de1ef837e236b623a78132489725223261a70a365e888140b36183fad4ce944dc
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_23 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,137,141,172,175,194,233,348] 0x177762eeec1ddd83fbf877768eeec1dfda3bbb0ffff6efed9ffd83bbb67ff6aefed1ddd83bbb377760eeec4,snapshot [0,137,172,175,194,233,348] 0x177760eeec1ddd83bbf877768eeec1dfda3bbb0f7ff6efed9fdf83bbb67f76aeeed1ddd83bbb377760eeec4,snapshot [0,137,172,194,348] 0x177760eeec1ddd83bbf877768eeec1ddd83bbb0f7ffeefec9fdd83bbb077762eeed1ddd83bbb177760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75efec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,16,80,99,116,122,134,136,168,175,194,236,250,348] 0x77762feed5dfda3bfbd77778ffed1dddf3bff377ff7effd9dfdebbfbc77f77fffc5dfde7bfb17777ceefd4,snapshot [0,99,116,134,136,168,175,194,348] 0x77760eeec1ddda3bbb977778eeed1ddde3bff077f77efed9dfdebbfb077777effd5dddc7bbb177768eeed4,snapshot [0,99,116,136,168,175,194,348] 0x77760eeec1ddda3bbb877778eeed1ddde3bbf077f77efed9dfda7bfb077773eefc5dddc7bbb177768eeed4,snapshot [0,116,136,168,175,194,348] 0x77760eeec1ddd83bbb877770eeed1ddde3bbb077f75efed9dfd83bfb07777beefc5ddd87bbb177760eeec4,snapshot [0,116,168,175,194,348] 0x77760eeec1ddd83bbb877760eeed1ddda3bbb077f75efed9dfd93bbb077772eefc1ddd87bbb177760eeec4,snapshot [0,168,175,194,348] 0x77760eeec1ddd83bbb877760eeec1ddda3bbb077f75efed1dfd83bbb177772eefc1ddd83bbb177760eeec4,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,136,145,168,187,194,211,348] 0x77760eeec1dddc7bbb877770eeecbdfd83fbb0f7f75efed5fdd83bbf0777e3eefcdddda3bbb177760eeec0,snapshot [0,136,145,168,187,194,348] 0x77760eeec1dddc3bbb877770eeecbdfd8bfbb0f7f75efed5fdd83bbf0777e3eefc5ddd83bbb177760eeec0,snapshot [0,145,168,187,194,348] 0x77760eeec1dddc3bbb877760eeec3dfd83fbb0f7f75efed1fdd93bbf0777e3eefc1ddd83bbb177760eeec0,snapshot [0,145,168,194,348] 0x77760eeec1dddc3bbb877760eeec1ddd83bbb0fff75efec1ddd83bbf077763eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f75efec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xe15acba170b2c5aa1934c12b0f248b1699d3c2ca3f31b43dedea24707bf844b6463ad8290bdc2c0f7ef8b79975534320e2c14c5a5822178b541af59607bc6fc5aa18c11d83de9e1deb6ed3729c44e1fef803a485d392a174e025b65972c99e6af214faac5d0bbbd6ddd92388f85b20e98748bb631e0dd52ade689c43928664e026ed2c70be08d21c25933c79bfa9b145ea75d16d33c707f088385bdadddef7d91834d5afc1fd3ebbc7df08cc03a472324711f37cb33a18a27883a6b2659eccef7ac725df9bc4917a491304bc4917a4911a6b30cbb50916586fcf85a4d51c81edd8a6a1b51788cde80b775b38e3c6fe30b0e088d1e42301517a7d7883c5f781a710e4698f13613c164cc6ddda70ff80bbcf4dd86689aa7252ed46fd65dbc3dfa0be4b1b3237babc48940dd76e19e64e4ab8145dd796babc398fc70166870b84392cb0630b5439387056a9bd6dda47e10e49d025037d565bbf26d319393208c123b1e0ce46df5df2ee854a4a2f79a27419544a02470d345f257562d375db8733c22b07bce4a5e32ba8d37777be079a19a044074a37714e43de34daeaf1237c2df56ebacfc63e897460f0677e7c656f39c313dc9d04e2123869b374e02ad7d67fbf3dd39c953c61af2c69c509229c499d06da170cb045b1d143ab72e235ef81972b2e627115b79dbc3df9b2f4bb45b65972c9a45443517c91596992031a6eea779ce101d423719be24e2781eab891bd659727f59b1c66dda6f3c60a1ba2f1867d063bc322b1141e96c8817e86b8b902fdddd111378fbde9ba4cf23e22a23ccb3a4e4f1f84e826ed0bc74538816d965cb1e38811a77bd1f879aef5b78f1f80f7928379dc185b3a6b49401ef59f867d376b6798f9ea9703c3fdf9ef83777c2de1af04f7d3c1ae0041a5e68b6565ac868f309f5834acf4bbeb2d582c6e965a2f92186ed18b42df3951cdb74fbcbded217c384b054d8a7d566a5e3e1ea2f469a20a0f787a167ab35847c20d0f29d03954738e6c30b0e4879d3a02fd0d3868d8b5730dceef0f7be36bdfaa6a506e1c53892cac37cb1b851adf4e546270f58dae6c33294e8181567c1d117c98456fbbf1ddff0af796a05441276d35a73d0f59ce0c0a70122d8c34602de73952df4c23bcf3952735916a3ee1eefc4e241c5184bc377c5c1b
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,16,116,145,168,175,194,348] 0x77760feec1dddc3bbf877760eeed1ddda3bbb0fff75effd9ddd93bbf0f7773fffc1ddd87bbb177760eefc4,snapshot [0,145,168,194,348] 0x77760eeec1dddc3bbb877760eeec1ddd83bbb0fff7defec1ddd83bbf077763eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f75efec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x836172109506c8306ed087a36b0e986b198a9b139196315f05a30ea1c6d9d236f65526c4e649b10e28b996a874522dc7793b7739211171cb4630d8f89836e70a2dde3f09b7c3b7064ea7b8dfa7270e98734640dda4eb93089227006d23d6ee7b1e58e592446d647c4f19cca0e06f15750ce96a8af8dda6f877bfbd6e206ef1b4c3322e836a0e8a727627117cb5c8aa2504dd26789e245b38823bcf71e0c1d2909846b2db0cc83aa88c2d7074d146897de76f89eb678378f6f7b84dbcc8e5c6fa3f0e208ef1d28e8af1e2dca8bdb86cc52504dd26789e230698253547322d106246021ba0db2c4db80a062506eef7ea7548ef21c9c20dc0a4b3dc54825301751efb8c8e2ae2418ea3bca523c18884441c3ee1af0637acf1e0baa2303de8aa393a2303741761868c2c5821760af12802e8732dddef59eccf5b5aa0cc83de5d06d41c9c48eb5437ce2818927327a389286755f42e838416a9bbcdfaef58ee636b2471060e4a1ef6eb22a8675bcce32709b7bfbb057a0c31b48838dda3275916b041860be05e47b731f2d52651ba8ba75cf77793285aa6ed3880f575b220c9b48c9d63cef3a3cb1cb1b587bce4a49158f26ecb649c45971768dea9a70d79cc98f2c755b221316988bc220a131080382e2631d540c24345e2103859bb0de726f4e0172e4f5278ce65bd6df6ef7f7c1c0763687bd6ca9e259e9280922c6d19807bd3b6b3d1a6f0b565c4c2119cc8de248bddfaef858b431f58b91f48d6cbd11a08cd0981ef4ed993787e992de3b36070ce20df14dd380a74538891d98ea9a9119128140b37499e47785f44a00f7974036cdde37c928238dbb44d4c77a8fc491dde2d9446e77e4fb3c1d353bf3e0c6f58ea8f4525012460f84dc4fb275c35c1ad23570b1bb45c8df999fd1ea4db3b1b88237edbc391f0160f084a2e4711109506c8305cf48ec4918e32d51b50a66279a86447e33a0f7c81f890491de66ef06641d58df9281b50af0dfc6ed37ca37e1100be035ea011bf0880b54318dda217ac14838deb1d8cebcb5f45e8d3562e48e38dac1036c9d34e611595de6f562d2c5c34e19fde3ef0f7bc3140d5a1789b8dc263ab18dbea61544b928388260979087bc4682335b3f0b7830b6750a13ecc9ab6659727337c48a30f78e3c464b67de3ef3c923bdf
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,80,100,122,138,141,168,175,192,194,206,230,252,255,348] 0x77f60effd1dddf3fbfd77766fefe3dddffbffa7ff75effffdfdbfffb8fffe7effe5dfdfbbff1777f6eefc4,snapshot [0,80,100,138,141,168,175,192,194,252,255,348] 0x77f60effd1ddd93fbbc77766fefe5dddf7bffa77f75effd3dfdbfbfb877f67effe1dfddbbfb1777f6eefc4,snapshot [0,100,138,141,168,175,192,194,252,255,348] 0x77f60effc1ddd93fbbc77766fefe1dddb7bbfa77f75efed3dfd9fbfb877f67efff1dfdcbbfb1777f2eefc4,snapshot [0,100,141,168,175,192,194,252,255,348] 0x77f60effc1ddd93fbbc77766fefe1dddb7bbfa77f75efed1dfdd7bfb077f67effe1ddd8bbfb1777e0eefc4,snapshot [0,100,141,168,175,194,252,255,348] 0x77f60efec1ddd93fbb877766fefe1dddb7bbf977f75efed1dfd97bfb077f66effe1ddd8bbfb1777e0eeec4,snapshot [0,100,141,168,175,194,255,348] 0x77f60efec1ddd93fbb877774fefe1dddb3bbf877f75efed1dfd87bbb077f62effe1ddd8bbfb1777e0eeec4,snapshot [0,100,141,168,175,194,348] 0x77760eeec1ddd93fbb8777e4fefe1ddda3bbb877f75efed1dfd87bbb077f62effc1ddd8bbfb177760eeec4,snapshot [0,100,168,175,194,348] 0x77760eeec1ddd93bbb877764eefc1ddda3bbb077f75efed1dff87bbb077762eefc1ddd83bfb177760eeec4,snapshot [0,168,175,194,348] 0x77760eeec1ddd83bbb877760eeec1ddda3bbb077f75efed1dfd83bbb077772eefc1ddd83bbb177760eeec4,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xea088387dba8df170638a8b6631d2820674a0134219c048c5da48313fc769c48dfc70998ea4c23760f485e458c0d686b1402af0dda706385cc7526170891784f326a88ff12c245e3370b38af33a4180be05e4c690f587486647234edb144b188300d6f060674725248efd774cf014eda65435bb964390ce838adda3801bc45e458c0d60bd93b6b1b39289a59607231869bf561643d4d5168f79bc186581238de2725dfaeea7774f31b0512443d74750ea0ce8c745b63a5ef837da71b19d18eb7e67237838e088d49e331f18e8923bf5dd4713061a30b302a76c3d69b139287ac302c9d5976f80e65bc758db71db529bb39918143a443d19011ac3a41d1de3b14f76972f90a176a8fc8ce59326b77a448d0e96f8b7c3bcb5972740e65bbba3f0c05b86b1324a6fd7883be5dde701ce8af4b636addd6cecb539912ad9184760e6916038a5eb8fc13710ae44c22c0be836cf1e468916c4862fa0db42784864765794771bbdbd68de6ed2116b77e1eef7f7ea4ba39913a0374b7750dad9d3dc9e031c090cee42283aa5cf876e2592f59cc8c769f5116715f84cf3c19d47593ebc35ddda347844cb53c19cc89744abe1fa344975bc31b4882c40c9d70d6322c9684abb059e0dbd24ba1b7bc84b5c8973a093088be75f4d8a25cc1a6093994768c125db182bccc34619f3bf1bfcdeaf0b2e30dfb799bbfde6f063856cc50dd1df8e96468e1aefe049c2435028ec11768973a09d7f833498a3d0c603a21c98e012e8e827326d417209227275aa0c6035b1da3bf31b495674b2db1245608c6342f21007489d025592477c5c2cdf037d4c124ab1b79c9f7e7bcd5a620c8b5c2f88e591f4e4fbe1e2046e8e94f5b393c72e37cb1725a225ce64c5a393a699b4af5b2edac5d3ae7049b9eefd8da4ab1772d905f11e5df06f364004ab4fea6ede69bc3dbbad5cdfa19a0ca16c864031e0e89c9d8da4ab6e59d2cc56f34e0cef31e1c70425a12ad3c5bda25a26c4e65bd6392923890af343992cb8b6c5b225586e934fbce4e26f377dbbe0deff0c466076724898378904c24fa9c9d3762f62dc91048acc8f4d3924779ac7526106bc5f01ad5b270637c04da30892446de4c2df2a7d53627328f2ef5b845c0b37886b18f2c5e2229d2867436f17d07bc35a1af4f16e9d095078
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x4671881bad3183b9f1218bc9d346e1464a149bb4c8b18d0bdc2cdd41b883328305753c01099bb0def6eef7c1bcc6de36a0e4e8722429c949221e037616303588728ef0ce83cedbc19006b10e5bf2df0ef3c6743329942ba83aa8721903168984aea0ee21cb7adbf237707528eac470d6b69906137242416203186ee4ddeeeb7c3be2df6a78137af34392c724e947135976f81e6833a122b1d4441bd6df6ac6c8ac450575316b79ef597968dbc3ce30d22fb1d58c65b2834ac188be46b26aad506749d726aad537e5bd6e0c072537630ddf171053dd73352a13c0662e2031036a16c91fc780b841e691ef13493fc3b973d42e92163de2692816f877bfc48e161c94c403300e9ac99e02f2922b0cca3bd72f0ec18837e5c3d71036a165dbe08ef0ce96c8b54575282067463a63ac6ed6dc63add470b37adbed3898cc88beaea6240c2c8a0879783aba8dd633adf8b1d77ac41b17cd744b7acb24cf6f1dbeadd7b9eef3779fc2bdda47795ea1e05970d0c92849170637696cc74a0f28782646da62e287a0663be2e028dfc4645034faa38c6f69bb31287738566118ed0c9c7768e3e1ac2c614a2311181ea4f49c3950327a988e2650c294084bb0964f1b2991c7c35dfa9e906faa1a1361308ea1c3f5ad9438a04750e1af065e68da64cf1d283b08aa39b36a4e650a3845efd595589d2da8ce83b82203a52820c744c2a3f1d143b0b192dcc7783361990ee6fcb799c2be2fa6ecb44b26647ef81672b3150323d0f0a63a5b2088387c4c2aedb6bd12eb19e1cb7d7837c316fcad07752b641101e90985c19e0bf0f5672b3138996f5988b667c0b71f87ae200ec6fc63e0627e0cef3f7dbbbb451a25d8ea7271828780a14c75628a75d3a0848369ad511b8c75de76f591529fd1b78dac44070c0f018058ea7270e9b70c4c2a010ee2d510e5c4c246ef5a37c2fd1739c118ea4c2de76fb787fbcd0f01c94984c75392acb9bb49c819d2d94ebc9c819d1c9782e36b3bf4705e41c35deb70637e3bf366c130997a47624718f967c785799bc1d41058c31d0b4abb4b546ed5768e4a8f41c942d944eb66e2a1e16bb4b647103313891bccde737d5bafc26e0c3898c40b645aa70a9eb2e2626118816c8b540e9a6ed34cc75310130a16d09e57806b491a4500ea18ea3e01eb
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_24 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,16,80,99,116,122,134,136,168,175,194,236,250,348] 0x77762feed5dfda3bfbd77778ffed1dddf3bff377ff7effd9dfdebbfbc77f77fffc5dfde7bfb17777ceefd4,snapshot [0,99,116,134,136,168,175,194,348] 0x77760eeec1ddda3bbb977778eeed1ddde3bff077f77efed9dfdebbfb077777effd5dddc7bbb177768eeed4,snapshot [0,99,116,136,168,175,194,348] 0x77760eeec1ddda3bbb877778eeed1ddde3bbf077f77efed9dfda7bfb077773eefc5dddc7bbb177768eeed4,snapshot [0,116,136,168,175,194,348] 0x77760eeec1ddd83bbb877770eeed1ddde3bbb077f75efed9dfd83bfb07777beefc5ddd87bbb177760eeec4,snapshot [0,116,168,175,194,348] 0x77760eeec1ddd83bbb877760eeed1ddda3bbb077f75efed9dfd93bbb077772eefc1ddd87bbb177760eeec4,snapshot [0,168,175,194,348] 0x77760eeec1ddd83bbb877760eeec1ddda3bbb077f75efed1dfd83bbb177772eefc1ddd83bbb177760eeec4,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,136,168,179,193,194,232,348] 0x77770eeec1dddc3bbbc77774eeec5dfda3bfb97ff7defef7dfd83bfb577762eefcddddc3bbb177760eeec0,snapshot [0,136,168,179,193,194,232,348] 0x77770eeec1dddc3bbbc77774eeec1ddda3bfb97ff7defef5dfd83bfb1f7762eefcdddd83bbb177760eeec0,snapshot [0,168,179,193,194,232,348] 0x77760eeec1dddc3bbbc77760eeec1ddda3bfb97ff7defef5dfd93bfb177762eefc1ddd83bbb177760eeec0,snapshot [0,168,179,193,194,348] 0x77760eeec1ddd83bbb877760eeed1ddd83bfb97ff7defee1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,179,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb27ff7defee1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb07fffdefec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,42,46,78,96,115,116,122,160,168,175,194,217,348] 0x477760fefd1dddc3bff877f60ffed5dfde3bff977f75efedddffd7bfbe77ff2ffffbdfdf7bfb3f77faeeec4,snapshot [0,46,96,115,116,160,168,175,194,217,348] 0x77760feec1dddc3bbf877f60efed5dfda3bbb177f75efedddfdd7bffe77ff2ffff3dddc7bbb177778eeec4,snapshot [0,46,96,116,160,168,175,194,217,348] 0x77760feec1dddc3bbf877f60efed1ddda3bbb177f75efedddfdd3bfbcf7ff2ffff1ddd87bbb177778eeec4,snapshot [0,46,116,160,168,175,194,217,348] 0x77760feec1dddc3bbf877f60efed1ddda3bbb077f75efedddfdd3bfbc77ff3ffff1ddd87bbb177768eeec4,snapshot [0,116,160,168,175,194,217,348] 0x77760feec1ddd83bbf877f60efed1ddda3bbb077f75efedddfdd3bfbc777f2fffd1ddd87bbf177760eeec4,snapshot [0,116,160,168,175,194,348] 0x77760feec1ddd83bbb877760eeed1ddfa3bbb077f75efedddfdd3bfb477772fffd1ddd87bbb177760eeec4,snapshot [0,116,168,175,194,348] 0x77760eeec1ddd83bbb877760eeed1ddda3bbb077f75effd9dfd93bbb077772effc1ddd87bbb177760eeec4,snapshot [0,168,175,194,348] 0x77760eeec1ddd83bbb877760eeec1ddda3bbb077f75efed1dfd83bbb177772eefc1ddd83bbb177760eeec4,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb077f7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xd39bb37a5bcbddc6e1b8629a942220c834e59017d2830c407504250bcae5e9bd0ec0748ebe62017911a784dbb8df9212b768dea4ed9be532adc23101620b2099e631bd6de06c5a0d586bc35a1ab62d6eed33cda6378c1898eadea3103ca466424511fb883859c2addc705c3561750b9abcd9886d3168369311c42a20db1d430a9db2181814ebe382112314435e1750d6b1d430ae20e166dba3bd0694194175354445dc1eeff72862057816110641870c2abc133cc75222abd43c81e717706253631bbdca31d534e17d2c20e0a388af0e0c6fb55d43329023de77ca9a70f38cca13dc35dd3edbb768c6316206bd33dbc3de76fe04642301bf8dec98475431c88c06fbc19110861588f3173a53ca78628ce5750b50374f5b3aa70f54309f5aed9e0c3c05c122821783cac75631b70188c305a4b879e3b67831b5890d9889c84cf31f16dc24331d4cd0ea878319906e915436be0f70c77dbc182391d28b821e40f031d58c7bf26e11881376b984f04cd263022811091c83d0c7c4e826edb561ba991970494032fddd87a132a5b90dd06511554b0df6ef3a646791790b3637e5c48df170e63f0e208ef11c966a1e84cf12377daa05de5b25d8f95f621326785d433063a879f7bd0962392232ba247258c9c6de68f29e114c603ce98ddf8b11b7b5c316fab75db5632f0f4079c32018c19d07718eb0652611f44c8c194e1cb7f37c5bede028ce832898d78026798b499e19d064378fbf1de738210981e40f031d58b41e00ee27103327080ee6ed378e5c121a8e8898533498c57716c8e204671308ee7c44502bc849847733afc3009ffc26e246f8b7e5c2bdd8164035e9c418686e8bb49c8248bcb488ac5a18686eb74e99ede711ac8be83222296888a01ba2db6f34b54445419217b78eb2e3a096b83a471745e6f898ea85e5b2708b7695dc2282d92396b1b4c611403ce1ae98c27863f09a9783adf58eac6384b0ea23e9c18e0f31450bc450e16704c33e1e7631b1478361ba0f3c199430c6362d6f0c8d65a2222a0c90bc1afde3ef78e002f22d712453769c823191218929a6371211374fbd25932c79e001901770baa6526ec2488bc9c4c6205b216105901942c070b3769b8e83111150642f8dca6f38b5c4452d12d92e708d446720c85f08752500cac663334
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,46,54,99,115,134,136,137,155,160,168,187,194,210,225,348] 0x77f70ffec3ddde7fbfd7ff78efee5dfdcbfff877f7fefee3ffdcbbfbf7fff3feff5ddde7bfb9777e9eeef0,snapshot [0,136,137,155,168,187,194,348] 0x77760eeec1ddd83bbf877778eeee1ddd83fbb077f7fefec3ffdcbbbbb7776aeefd5ddd83bbb177760eeec0,snapshot [0,136,155,168,187,194,348] 0x77760eeec1ddd83bbb877770eeee1ddd83fbb077f7defec3ffda3bbb377762eefc5ddd83bbb177760eeec0,snapshot [0,136,168,187,194,348] 0x77760eeec1ddd83bbb877770eeec1ddd83fbb077f7defec9ffd83bbb077762eefc5ddd83bbb177760eeec0,snapshot [0,168,187,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83fbb077f7defec1ffd93bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb07ff7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x4cf0706bbc9d784f32c45d41c150093546fc8d44f0980434ee26dfa5750c40b3f0e0c1751a89bb516bd2f858dd618a0737899c6659341905e441858387093762ee784864377499ede3ef5b777be15a62cb16ccb04e162c98e4b1c4279acf560a3230e0c700b10454193ef0c3929b90d6ccd11b832722fb18f79c1c038451f77ac2f60d686acb101a717723506568bc31037a9659b94ddc3c14ee299e3918caf75132898d1ba93725a22c742487488d419587378cdb92a3eee53769bc7def2cb1608723aef2c98e4bc48df8efcf7c1c132390579b4c99e19936a0e4e5d02e42cb866c31e63e1c9564dbda43121286d69e27ad9d1592ea0c4f113244644ec63ab18f7eae0ce0bef798c673658f0cd863c472e1332f4e8ae0c787090c46ea1b4d88cc9155c2683131d54187635b31d15c1824311f93cc992245e1fa2ab84dc2ade76ee263c19b3711154e4e5d02e46fc98ea5d0deb2cb1608c6339b0c79b5047264bb13d11884a6d41d50448220860212b7ad5f4af26fca65075f98c28c945707e41c2dd86fd318515a8060fca2b500c19b8a5c1edd84ca1068c6318c3145f02231794930b8638965830c610bdbc7593115160c318df16e4abe95e483f419aba8c5a235a1006305da2c2067c334b0663a8b218c69ea1d6706214471782ea78c4590624202c1b78fbd22e4a78d3769a65830c737c5b92e466f81698c4f58316103b033618f2129b5088c19d26ec3821ba6e031d53dc6642700b409badfc57515d85a0a2b5b70eb3845c48de3efc9095bd64d88cc8984c7512188fde101d8662278d1a8245e1fc1b1b5106c5750ceb7adbce3840bb90bcc75631a720e64f90e1526e665131a0e887142d45c939931686302451219c208d6cd6429c176e6c430e0cf12379c85e0c426789842d263ab7037adbb0df070b37683234ebacb8e285ae38b91a4e001a7378ef2d0c484a19d06bd3b69aa0f59c5ce28c6319d079c3581a763cb178e1833ab9d6f78e2eb4184586f83cee134e9f0e7827bf5378e238b108aa1996e9515433a2c80be835a1afde1ef3a0f106c23486b509433017906bc3573204d4a0e131a1e70df276c35e72598c311d0ba98ddddef977b4c9763e276c35e72598c5cbd070c4f425164035a1ac8e208843cedc2b9791a6e5e6f119831682e8448
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,135,137,154,157,168,187,194,221,240,244,335,348] 0x3f77e4fefdbfdfd7bffcf7fe9eefcdddf87fff877fffeffcbffd97fff3f7f63fefd3dddabbbb5f7760eeec6,snapshot [0,137,154,157,168,187,194,221,240,348] 0xf7764eefd3ddf97bbf877fe9eefc9ddf83ffb877ffdeffcbffd9fbbb2f7763eefd3ddd83bbb177760eeec0,snapshot [0,154,157,168,187,194,221,240,348] 0x77764eefd1ddf97bbf877fe9eefc9ddf83ffb077ffdeffcbffdb7bbb0f7763eefc3ddd83bbb177760eeec0,snapshot [0,154,168,187,194,221,240,348] 0x77764eefd1ddf97bbf877fe9eefc1ddf83ffb077f7defeebffd97bbb0f7763eefc3ddd83bbb177760eeec0,snapshot [0,154,168,187,194,240,348] 0x77764eefd1ddf87bbb877768eefc1dff83fbb077f7defec1ffd97bbb077763eefc3ddd83bbb177760eeec0,snapshot [0,168,187,194,240,348] 0x77760eefc1ddf87bbb877760eeec1ddf83fbb077f7defec5ffd97bbb077763eefc1ddd83bbb177760eeec0,snapshot [0,168,187,194,348] 0x77760eeec1ddd83bbb877760efec1ddd83fbb077f7defec1ffd93bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb07ff7defec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x29ca1c9410b77319b8cf87dbdf6fa98ed6eeb5f8328671e8e5e31ccf17f837be1dfac310cd8f35715376b7e7c355971c999d0f33239579119c6391e713b49b6f33de628cb889bf2e2447709dc23339d36bd6f275859ca740c0acc51231244eb05b2231a1c78549d07b53ccd3ae1eb438ef0f8321ebde70d2468ab2618c2710e4a5c90f4079866772f4263d2dbdadb13ac26f4e2eb54e0df0f98ea1e758311e83a25b65971d253881a70cf8975616382634b13914675823d0e086fc7587a5dd55e5373ae1f6f377bcb6762711eb8368792f1b69ce747128f0ef5b7e9be159f86648bef167a036c4eb07494eba6791784d54f19768e4a1ebdef964035e3a26f52cb196047c1791623859bb89b0577a6505841c1427b7987122f1bc85e16e085836f1f8cdbb4420117c3a45da2db2cbb779bf8df2f0156be712198b6c5b4e5e35b3b7b779e7250f312537beb676f6978f7bdbf56d89d60e7509e5972c998a086f24a1238e9245543906bee5e46b0d6c81c5edbbae246f851f4e2665ef01783c75d0d6b1d77ac9c40e90744b6cf3420c577ae5eb543c8b18e671c485836f4965c86f0d19c04b444852f19ce8e25be1deb6ed0e4a6383102d316cc4942472c9b776456191b3aa1977375abc7791f4e2667531d44b025722b0c8db627267893c1dc69bcede6f0ab87eded2edbcd0e2e712de1978dbda7266d8ef1f7bdbf1aefa446152cb938632c2404b7750c9d796829d75bbf0d78ca725631ad0534cb775931d7b77632b2e49715698b2c58226e7858c6d4eba7396628660e4a78d3a07834eb9768e4ac7538806e835f1ce0e01643774725e0c384f73bba95a0ac6539c8660e887253afba9e18acb16084634d4918c8901c1391efd0e021c24396ef03561a718c0734e201a34ebcc98638318dfc2d51918e26dfa26e776883c41b9bb48725880d5868f7869b95822d314108bc500a1c4e46f353918734e009b9ddd275d658b04de7713375071b62d2cb93af3699a69c208ae31c4ebad9d6afc53dd4f0677ca8720e8ad51658b2e500d7d2bc8b54dda1c043849bb235bd2f8587250c285f433e2c81d4235035a444627117cb44189222a0e039ab4c59607351a8588582a28d89c47a7136fd0df21be0d196005e42ee23d3d2f859bb8a3e9c237adbde3710bc8a04b76
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x5a62cb106531a1d22c13859bce2ed0be433e71137e93098eab2c57e1c6d64c5dadde17696a8f2ddda70ab7e3bcbdf0710193aa1f24e21f4eba7584fac18963c6dedeb31d446e620122481f89076383e0910477c35df9930b845c19e05acf8e4e37e2391740b90dda6de325d4187255970cdabc9bf218f4c71388b2657e6f69c187458312cb8984cbd63a91a463cb4c59638305903321902d53778b6659f1c97859c2adf2a7f4e8ae0cdf16ee0b104552da115c8e43821bf4d58b68b9846a70b2e67bcbc4a325d16cc4f2391c10b6888c18a0c7b898f3359319904943a21a48d0d8e24ed3380ccf80bc5046a2338b6831e83c579165dc640d3867cde231418f71337e4b2ee114d80c4032099d2cbb779bf490046fe3bc467392b2c989e9b124841b0b694ab248eef0c0a3491a2b7688b7bf126e08fc48c9b14393cd5bb5bf3df9276ce4a47c22607acba06f10f5ef3189e490b97a8b8ee44dc248c1b0c0a3491a296d1b50af83a2b1d53761e422aef5b7e66f12260bc88b772f2476fc4e6c2343ac2be0b093205abad9f80bbf2de5977c3c03313800794b828ef6622ddd3ea72523e313d118754a3e879786bbdedef92813761d23b92cfcbbe86223931f038adfd5bbc22d17a75d0e2b1f117a76341b9140b2030de1ac1ff79dc5fdefd1f43a24674faa7b96eeb5f83fef1f7c27585b391c98f81be0dd0c1494033a0f3ef3a8fc8bd3b95ceae5e4a0df96f7f79e7543320b41918c9742537a04868dcde736a0ba1bf3dfaf0b83d63323a53881bb433a0f387ac92033a2e2efcf7ac72566232c83a81d33a53880e4a1eb6ed0cc965cb261986fd1e809d03ae97146621e5247121511879538911c8f5279544c21cb779be151d1d8cba033adf99c963bc47239d0794675bcf2486f5b8987581a2acfd6ce8bd24a5d544d2f215abad9dc91c053d49dca45450e3028d2468ab267106fc53b64915159ce93c49dbe02acb9464a1b82eae337a5c3fa5593fc450a329039e55c40dda5061d763da74941b1214ba13233ac6f30b43bdadeb2710f224c23ae9d6139a73a1998d158c827423486b46165c122b6fc7872b2edfa705ee6626c2931740b43214a55b76b7e6c50234a75c9223491a298ec74b0691998e6543e5e3e2fa83380a3310f01251c4024e2812820e74908
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_25 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,136,168,179,193,194,232,348] 0x77770eeec1dddc3bbbc77774eeec5dfda3bfb97ff7defef7dfd83bfb577762eefcddddc3bbb177760eeec0,snapshot [0,136,168,179,193,194,232,348] 0x77770eeec1dddc3bbbc77774eeec1ddda3bfb97ff7defef5dfd83bfb1f7762eefcdddd83bbb177760eeec0,snapshot [0,168,179,193,194,232,348] 0x77760eeec1dddc3bbbc77760eeec1ddda3bfb97ff7defef5dfd93bfb177762eefc1ddd83bbb177760eeec0,snapshot [0,168,179,193,194,348] 0x77760eeec1ddd83bbb877760eeed1ddd83bfb97ff7defee1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,179,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb27ff7defee1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb07fffdefec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,134,155,168,187,198,212,229,348] 0x877761eeec1dddc3bbbb7f760efec1ffd83ffbdf7f77efee1ffdc3bbb077f7ceffe1ddd83fbb0ff770eeec0,snapshot [0,134,155,168,187,198,212,229,348] 0x77761eeec1dddc3bbbb77760efec1dfd83ffbdf7f77efec1ffdc3bbb07ff7ceefe1ddd83bbb0f7760eeec0,snapshot [0,134,155,168,187,198,212,348] 0x77760eeec1dddc3bbb377760efec3dfd83ffb4f7f77efec1fddc3bbb07777ceefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,198,212,348] 0x77760eeec1dddc3bbb177760efec1dfd83ffb4f7f77efec9fddc3bbb077778eefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,198,348] 0x77760eeec1ddd83bbb177760efec1dfd93ffb4f7f75efec1fddc3bbb077778eefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,348] 0x77760eeec1ddd83bbb177760efec1ddd83fff4f7f75efec1fdd83bbb077770eefe1ddd83bbb077760eeec0,snapshot [0,134,168,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb4fff75efec1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,58,115,137,153,160,168,179,194,206,229,348] 0xf7760feec7dfdc3bff877f79feee5dff83bbf2fff7defee1dffc7ffb377ff2eefd3dddc3bbb177770eeec2,snapshot [0,115,137,153,160,168,179,194,206,229,348] 0xf7760feec7dfdc3bbf877f78feee5dff83bbf2fff7defee1dffc7ffb277ff2eefd3dddc7bbb177770eeec2,snapshot [0,115,137,153,160,168,179,194,229,348] 0xf7760feec7dddc3bbf877768eeec5dff83fbf2fff7defee1dffc7bfb277f62eefd3dddc3bbb177760eeec2,snapshot [0,115,160,168,179,194,229,348] 0xf7760feec1dddc3bbb877760eeec5dff83bbf27ff7defee3dff83bfb077f62eefd1dddc3bbb177760eeec2,snapshot [0,115,160,168,179,194,348] 0x77760feec1ddd83bbb877760eeec7dff83bbf27ff7defee1dff83bfb077762eefd1dddc3bbb177760eeec0,snapshot [0,160,168,179,194,348] 0x77760feec1ddd83bbb877760eeec1ddd83bbf27ff7defee1dff83bfb0f7762eefd1ddd83bbb177760eeec0,snapshot [0,168,179,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb27ff7deffe1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,194,348] 0x77760eeec1ddd83bbb877760eeec1ddd83bbb07fffdefec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xdc97099b8e45b5b3269d64c7455962786ba227e7b371e668e7360ec274ce4a4185826f83859c26a528c7162eb2658f6fd379bbf1e1e9d2c3a61d10ec2d5047fbd27b6acf8615229def32218da7762ed7089e68f2918506d88ce45b84f42495f83322ed70a85ec1ab2ed375b8cdbba17b2cb07150709b05d5468b733a5291543562f817b5d56e674a579a86b77e7ba5e166f491b82653231e64f6e47d0f3866c2c2418164480216cda6392ad98664320e1736a21248dcdef7148b641d30e890603345750ec4c69b4c72559f18837a485e23eabc03ce62018c5d577bdc665b32c98b08da83a2f153768c6d2610e293eacd82d91880985bf3e1170f436c1ad22aadd8e4a43d1bf2cb37746012f68d15c3e37e4f098ad632b5f454acfdc3e37e50c22a64002db841ac3f872331e0bc784c561e559307a37bfc055821d148aab3e3a51c6d3525c1de62c9b7e9bf1ded70c7797bf8515a2f064e2326e39704b7a89723e86b08d03276fc890c8608d445188cf78e5c527688ff7e3ba5dfc1d045e41a724e28e898444512b3d5d0faf2046a16a88fa2f2119869c98489723eaec91b9c3951d225c8fa233e156eef7f01ac8f0a8ad178a0159307043462ee2c2325ee71bf8dda0ed076039d1199d8cc7c8d4de76f8693147a3afbde4eec75d26116a891ab76574a80534c8447beb148686a184faf0a9e68343315ad5ee641e665322f0938b65198976d0fa4ff0f4079ae65bedde5efe382fc393a59d05e1cb3f5029309bac49c4eda2a472ab57df03cd0c569092778e549848970e2bc85c10cea66c2373873320199276de69c5459f28c847e39d1cab7a9e69c2ae0ba861e68e337041881bd46514fa93098eaf349906f8b8a9c3fdf0a8b49384ef3bb13098eb078467529512eb3f27da8b51a9bf8dfa090c47e8bbe2098837a5c3162796d03b08a90e996008fcf663a29308e6c8dc26124344d48f50f391f5153c2a7abacb16085b48df8cc9988f577062d326c13286d46ed1e528dc135b311eaeb547066ef382e49c2700890ee2cbd26131d640e73aaef3cd1e52b6550d31e5372b3d3af2d50e830cb23e98ac72bbc7df0f1978543a45971d04b92a1adf121f547475042f1dc4eba4c263a9ea1ed4a014eb86ac34f5de59316137681e745191f77e7bf8e15471d63dbe2
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,115,168,173,191,192,194,202,348] 0x477760eeec1ddda3bbbef7760eefcdffdffbbfa7fffdefecfdfd87bbb077763eefc1dddc3bbb1f7760eeec0,snapshot [0,115,168,173,191,194,348] 0x477760eeec1ddd83bbb8f7760eeecddfdc3bfb27fffdefecbdfd83bbb077762eefc1dddc3bbb1f7760eeec0,snapshot [0,168,173,191,194,348] 0x477760eeec1ddd83bbb877760eeec1dddc3bbb07fffdefec9dfd83bbb0f7762eefc1ddd83bbb177760eeec0,snapshot [0,168,173,194,348] 0x477760eeec1ddd83bbb877760eeec1ddd83bbb0ffffdefec1dfd83bbb077762eefc1ddd83bbb177760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd83bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x2613db167ca1b50a08b0465c1bafb9e6167ca1b50a429514ea1b3c18e849dc4e85b1a25f8bedf9e1ea370e924ee2510e18487c31e1cf08a94a23790012704644c2460a2ee64a1e6261330d1529c090008dc465c2a719f1456c67494dd92706148668e187a18c71c344bbc856c6e263d00e296c6b2658f708b7e9bf82cd92403d11dd631ef3b873c19de5f05c40cdcf6d89ce93629d739b22160d2c4e582b6a51466010cf916c3c931f3a2ef3778fbf33a2ac14c025ed1a29c508b67714d8916ce289b1df0f1494105b90cf9d7d177c3e991bcd2bba60d5a0a75f891bed22d91611ce19f20c28af769740b97c2c5e66f12e2436a63b6c79de1efc77be8835139d756c828313f89959ae24311fb1d4ebbc2c98e28ad410b260d396b8b5445ba4c1c00de2dc26dc3c0cdc41ace0c116f79b1c06de174110a2f23a0ef313ae74926e2bf18db20fdf8ef0f898a3a1480a3d211498515f1237964b42e82cb160947d5b30e1a3f8f594faa26e3da6204deb8cc98475d3ac2cf8ee25c9b9cefcf857bbc441ade4ee275d70d93a04588a74faa7bb837bcb4fa9d63799c222510ccc3c85ed2e4a370ea0736393d77a13d06982eef82930b31df6ad054188972611d7d64ce205bcacf9e66f123a29370c74b661a2ef3b831498a3d383139a736393bc043564390cfad5c8fbbe09919834c02f290f39cd8e4ec7563191f5bdbc05e206f8567cb79b9cad0784573926e1880ebea1a5831d7c5dc4c263ad779b7875f3a870aa3bd09e2611d7f7e9c506f688d2454b3e799bc4a3bce206de5779eafbe0de77060ddc58f82fc1a7787bf144da20ce8a4c21c788c8c22b545191d411b8b6639b1c9d6ca6013a813b94348dce02c1a77c1c39a4c13096c8ce83bb42c614acd6e11229cbda5c925d1d7d6f3c2282e980468a45b22a9bc48fb7553101d7d962c9f58f1d7c98474a3a2b6a0614b3eafdf05f8a9bc70f470160ba36f7a592ea93147adfa6f85672b3118c0c80b5475e70db7a4efc36f2741370ebfc2de1f92e940ab6631d1d1693105d7b670ad40a31e26e18e8442745a3d71509dc1ac59f2de4bb55d1e116f877dacb259f1d28e8ab26378ad9b79cc630d78c04bb505d5c4b1b58c81d15a61cd93c2b2c39290613a6b0439b3698759347de3f0b06384baa4c51e963dbf4
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,65,116,134,141,155,168,187,191,198,212,213,229,249,274,348] 0xf7fe1eeef9dddc7fbbbf77e1ffff9dffcfffbf77fffefee3ffde3fff877ffeeefe7dfde7bbb2f7761eefc8,snapshot [0,134,168,191,229,274,348] 0x77761eeec1dddc3bbb1f7761feec1dfdd7bfb477f75efec3dfda3bbb077f70eefc3dddc3bbb0f7760eeec0,snapshot [0,134,168,191,229,348] 0x77761eeec1dddc3bbf1f7761feec1dddc7bfb477f75efec3dfd83bbb077f70eefc3ddd83bbb0f7760eeec0,snapshot [0,134,168,191,348] 0x77760eeec1ddd83bbb177761feec3dddc3bfb477f75efec1dfd83bbb077770eefc3ddd83bbb077760eeec0,snapshot [0,134,168,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb4f7f75efec1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x30297b443a349836881940c9ea59886e836c74963b0878968cd67a9ad45411c0730297b4c2419a3bf1cc89684a21d0892843c77e5a8bcc915448d6619130bfc1985956f8379bc07309087843b1da2cdbcc9b5eb5125d1dfb84dbf8df6f02e97086f30942460dbbda843881838024323d8c7d8c7207706bc80985bc74e40d90e6f320330090d97a5d91b2704d0ea3641218d26152cd68308d0ccc04901478a1c40c2434f9b25d7302435208a4051fc40dfc318ebeef0a2616f1ee7e3647be9b698c63a43301931655c1edf6ef36c145002771e558c67371b27123833c2ce3570f56341be631acb16085d01bd871438075c4f9a861bd4b98dfa28166e932038012dccd845b5961dcd9128ba8380f716588400d7117f7995e2595370b87cf060e4b6e1e4b5f02c419b1730b04631914164446842f06bb78fbcce166f806c86122ff2c10ba0dfc4f51364c7cb524e78d0c4ae1e6437a81c9b263e2da0725900b2c18a08909924a23ae51d49de2590f312883d6b2be1ef0fb7b5c1e854c244eb935259127e539e700df6d82abb43b050c079d64475c503c1c26602590e6a230f0709683f2c89e8ecc125147c0f066515bb6fe0eb9bdae2271ca6b48ba18a6fcb855c18e26705f7bce1b2741cc94368a72f5a26c944b575a0a344bd6f9063e285216f08b5bba344c9a2341bf9d50e4a22850312e83ca5c1392c7f23dfc2e6fef0e5edaa198fc3ca786ab136622ddf87bc5bdefefd59ac4ba39937f514e89b2516f3d137c3f1b4882d43675f3a831d58c67263891375092da7a4c51e8ebeb2e24e1e0f845bf444da20db9fbf56d431d50bc1a70ce21f58c671239d373db63c192f387956a69db44da1f49384b71198df93ea9ea849ad6d5da5790e1149896e2302612335430b53595bc31b792008df92dc6fbc48de1f16f7ea1e643e9c6d657be0658079c674cc44faa7b91364bae0def7c7702653251e9143eb63636a87d40c9ea18546fd9d6c4758cbd01e3ef6c50a2c67775bdae2992e896ea0824e1c8e0d6f3558c8cc5428a0623e88cc7048983a48e086fcf84dfc3db1436dc25aa08dc4624c2460a2a470437e3b99d7ceb02331c50e0aeaa37ee221d6046ee1fe1570c785ab3e37fac3ebb706b9b4a823872233119318d474b0fe1cf06f8bfbe1e158e2870c22c
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xde3f0f77e7c2c85189293b68ba0e01dc2be95d47231dc16449db4d89c5c35a4440f7ef8385dbcc25189609aab5f500ae33816cc5500928f859740b97bcc444875c25ab196be95e4b9d2e32e7462059632f58eab391121d70eedc18e2a5780eb87993bb135545fc527a59dc43c81ba3ae1ea23b7c5f2701dd945fc3de166fcf86bc1ee09cce09d03824674370c40b4c5c62d6d4028ce914a7c86c95f472347b89aaf3163b8df2638a2b500a350a262063320df06c8c804f9081a41e7122f391a48c74ac5b1ef2f80ace3e136fe14305c13c89dcc4484db26aa38c4607ab13ea7cae5e4b7798b1df8275e4e200d913e484a10311a784dc3ee4e7110cc03a4907a8c94570914cb917c8ac37d1bd89a5e8d091af1ef1f87c364332184919c390e0c081b8587703b599346c8233276936d1a88ce7192d909d03643af9881ed6b2a644b1ddbac3643af9d2d8ea4d53c4a8ae120a0545b3225402a583c4f0f89abbe01b2704f88864c4fca6ea6790c084822d9c6426c5cc1990c98c75308a8af86a4d5df00d90f12b052e48d14920a3211b88cd1063951c8f064e823b8df927c90b85b4719325c91a47b66b1844992e3213613099104a23bf0e75654b22122717f80fc31df01288c9824411fef3b79bc26e167149718b4c783123540274b18c4ce2638ce364492048f61cd83216d0ba01e51d40c506c9bda64bbc186c81cd0e49eaebe95e4df9079839a3183a599454a2e3259657d37c1c3e3010df06c84810e69c98a0d47db9a0bc834eb2c11219937b5c1eafa579386bc446d41741c18c97ddc1992bbcf9063ab18c59084016926e778eb04df0163433249c0d3924048c3a499019937e83643c4ac1534e5c91a292413e485c2da12348f6b225a9281db505b424691ed12a1e75b29e5ccc0490de720c8dda1a336f0b41c642c84dcac137c19ec3cb9980464f9071928ad8eac63dd838c8cc9bf4e2921f45f03452486f8b79a7271a29bc51067411db0eb139fbf2e1370b3881c0b17c069d8c675f1b22d91410f4846a57d119c3ac4e788186c89085041eac4c2f48e2970b1c8ce3231c2e316c86021be0d9192e88c23d92893ae8bc3b9d7d18c75dd79029454024c23a81d2f78f07e45e27a96a5c18df01c0463e258500a338ee75e43326fcb84dc4445d0df38a8c76
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_26 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,111,134,155,168,187,198,212,229,348] 0x877761eeec1dddc3bbbb7f760efec1ffd83ffbdf7f77efee1ffdc3bbb077f7ceffe1ddd83fbb0ff770eeec0,snapshot [0,134,155,168,187,198,212,229,348] 0x77761eeec1dddc3bbbb77760efec1dfd83ffbdf7f77efec1ffdc3bbb07ff7ceefe1ddd83bbb0f7760eeec0,snapshot [0,134,155,168,187,198,212,348] 0x77760eeec1dddc3bbb377760efec3dfd83ffb4f7f77efec1fddc3bbb07777ceefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,198,212,348] 0x77760eeec1dddc3bbb177760efec1dfd83ffb4f7f77efec9fddc3bbb077778eefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,198,348] 0x77760eeec1ddd83bbb177760efec1dfd93ffb4f7f75efec1fddc3bbb077778eefe1ddd83bbb077760eeec0,snapshot [0,134,168,187,348] 0x77760eeec1ddd83bbb177760efec1ddd83fff4f7f75efec1fdd83bbb077770eefe1ddd83bbb077760eeec0,snapshot [0,134,168,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb4fff75efec1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,73,115,117,118,122,141,153,154,168,175,179,198,206,212,213,229,286,348] 0xff760eeeffdfdc3fffc7fffaffff5dffcbbfbffff77effe9dfdffffb977ff9eefffdffebbff077f7feeee6,snapshot [0,117,154,168,175,179,198,206,212,213,348] 0x77760eeef9ddd83bbb47776afeee1dffcbbfbffff75effebdfde7fbb0777e9eefd7ddd8bbbb077766eeec4,snapshot [0,117,154,168,175,179,206,348] 0x77760eeed1ddd83bbb077768feee1dddabbbbefff75efee1dfd87fbb0777e0eefd3ddd8bbbb077760eeec4,snapshot [0,117,154,168,179,206,348] 0x77760eeed1ddd83bbb077768feee1ddd8bbbb6fff7defee1dfd87fbb0777e0eefd3ddd83bbb077760eeec0,snapshot [0,154,168,179,206,348] 0x77760eeed1ddd83bbb077768feee1ddd83bbb4fff75efee1dfd87fbb2777e0eefc3ddd83bbb077760eeec0,snapshot [0,154,168,206,348] 0x77760eeed1ddd83bbb077768feec1ddd83bbb4ffff5efec1ddd87fbb0777e0eefc3ddd83bbb077760eeec0,snapshot [0,154,168,348] 0x77760eeed1ddd83bbb077768eeec1ddd83fbb477f75efec1ddd87bbb077760eefc3ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec5ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,118,134,138,145,149,168,179,192,348] 0x77760eeec1dddc3bbb577764fffe1ddda3fff4fff75effffddf93fff8ff777eefc1dfd8bbff0ff760feee0,snapshot [0,92,134,145,168,179,192,348] 0x77760eeec1dddc3bbb577764feec1ddda3bff4fff75efef5dddc3fbf07f775eefc1ddd83bff0f7760feee0,snapshot [0,134,145,168,179,192,348] 0x77760eeec1dddc3bbb577764eeec1ddda3bfb4fff75efef1ddd83bbf07f775fefc1ddd83bbb077760eeec0,snapshot [0,134,168,179,192,348] 0x77760eeec1ddd83bbb577764eeec1ddd83bfb4fff75efee1dfd83bbb077771eefc1ddd83bbb077760eeec0,snapshot [0,134,168,179,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb5fff75efee1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,134,168,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb4ffff5efec1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xf7a230e4fbf8df1375119cda8df96ed37d3c18e059848c04c9b64bb225464b76266931d1a88bc26ab202ba83145c67102bbd1f05917130eb87040e2870494027e0f30ea07491f0e1ea8bb87ca197998e889b68d44671df8e9475c8f841f93623b0e2fa2aabbc6f122f9680946b22df02ddb899c2c2f6a7f496a8aa5bb0ed11a9c35e153ccc43ea194f0aba888306445d0be87490905c60beb8a1bf4a559160f32e2e2ff37a043c1ef251a230bfdc3ee1670b86c8f3c64013544487706e17132e754ab3ae373c86a50e50da7a9658f537a42960ec675eb01a75c6ee1c04709dcac1445f6ea870212cb6a4e71c8dc65bdade3f14f7e9c51e1e931c96a4cd4372bd15d931a1626ed1e0cdde5a92ca95d844411896814024680e6ac8899bc2adf01336639bda64db225c644815a62cb18f84811d11881718e326f51c5d6a46050e6cd820c9bb0df9f1337c15d45c641c1901bcedfa5791b8573aa55b2037e4b04df4b6e11788b65915ceb799c3e45e1881718b64de9702ee5e1e71a28d0ce92c76798a8209aa19a71970f58c5bda4f98948c66cc55a8f01cc0ab981198bb96a448d500a7ccdfe1ba22832a8e2ea08647ef383d6cbd5c523eae5f4abb9d6fcb833be56e7b6c58c472659eacd4656f5338bbd2197a7452e82bf08989cc6311c5f3d824371913551788b666b22a8902b2a5916f83899ba8de6f01d49a9db4d8a2a89204816620640b421cd0e2d2aee75bf2defc76c920f6b38bef0f7e2b04228171c3def45df4928cb5c4636d406b945e74a22fb1d58c6b7d5b2bccc6142f60d6b16b7608d48ed6f0f8308532d998156fa45f5b2efd1ea69e231cc7a56faa1a5b29d73770b771c78df4c22b7d5b2ef1d4021ae4ebdce8ee48b626d935547450e4779c8c921c4c3ae714ca1ca060d71dc0eb89cc24831f139ab31834bd203741b62f6dcea163ba1e05f0ff85b0b50dd117c8ac1e418e86fc37c8360e2ac68bb30a92d738cb7c3bbfddc1980c983a4502ac66122f7d6d72cab8a0e3236d06acb369f330298053b7c2e5952c8b899bcd631c6fd6cea0c7194c8116c48ddd41d51c649e2300f0af8aef1f4ed9dd8ee3c507a590d4c0232f582ad9f7c07711bba33cdb5c3fa3e384cc0a60145d9764eeca0c2766f9783225d0f29d5385a98f0d7313b7c1b9d
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,39,134,145,168,179,198,212,348] 0x77760eeec1dfdc3bbb177768eeec3ddfa3ffb5fff77efff1dddc3bbf07f778fefc5ddd83bbb077760eeec0,snapshot [0,134,168,179,198,212,348] 0x77760eeec1dddc3bbb177760eeec1ddf83ffb5fff77effe1dfdc3bbb077778eefc1ddd83bbb077760eeec0,snapshot [0,134,168,179,198,348] 0x77760eeec1ddd83bbb177760eeec1ddf93ffb5fff75effe1dddc3bbb077778eefc1ddd83bbb077760eeec0,snapshot [0,134,168,348] 0x77760eeec1ddd83bbb177760eeec1ddd83bfb4ffff5efec1ddd83bbb077770eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x631efa78583647191881718b641089d40e9789446a3821936c8950cb758c40f6646a1309ed847baee8e577e5c2db9c389b8902113afcc71912e32246a20c39a31863befc9432b4c59616b8630c773325791b84b8cdfa71037c2a0844192d094473771927c939e2ee6f498ac99236f45551e919cb7966b1234e2ea017a386bc8c662b1254d80e2e4725a8967c6de1bfddceec387dbf2e206f3780ec751b7efa442260d5a8b18de64c88e0dd1f4e10b2223187048f643d16f869d0ae84b3158c7d8c6f32662bd19e4bbc77191cdc984e32631ef8779c9f24e7e264b8a1e824833a5e96f0643e91cb7c4ccc1d609a4614345248273f796cd72d71cd912ef323a0efa6120244248123468a1e70f2b72cb6847b66bef39eb7bed785096047e2445afa6c4e2447bdf88d177c5bf88df9c485c69b166b91c90709b937c96414305a32cf941998b0614d8f17f761bb9df91e5c76c3a88f2bd998c6f5bdf4c7a43cc86f4e633156d4a0759519807483a2719281d645c2a26d98ae3ca7173846fcb7c1bcde0cf0b384d20f503d2609da4db38913359129e11a1d77843e4cd647a8c96a485c18c70ab889bed6e3d2628f44fb50c3de615306d1a19848bfcc627bcd7785e42ee99470ab7da21e0f35ce1e64e0de02eee787a8d446720c90bc46b78336a0630b4c5964ca05ed5f43320ea2bc8b8cdfa7100e46343657b23d40e4cd31f184ae62b72a55dce894436f3b193ecf2c1b63a517409384560f586ad399be0e0cad48c05c3e2d00bca0c048ddd41c8c5e446bde1a73ec155da1da2bf06286da3e3273d430a078384cc0f501cd246c25a0fcb2266096d2bbc74518a4710e94b76660ef30b4c2ea8f2ef837b5c44e390d0c920a2e83f2dd8769be29ad13356ec314df970ab89830a2bb12886de1eb17b17f96a4cd7662cd3099af3379917f96a49950e6bcc966a9cfb9c0dbe3df1be8e40c506141874d8ef3f79b5f4df9717d71877245d0e93854a071850bd835a8ba2ff2d4a0f8b2245d1d2ac15c2ae02c7945a83141a2a6ed34cf5b83e16d0e8a3186ea12045cdbd62394700748da84d8ef3b76931851387ac3207322481237799be2e173d6cb90b2c18a2c12e745fe9980ed3854caf45e4cc2645c2e59106d835e72345507bd119be2de62ca963506c122a25ce94727
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,168,173,192,193,195,348] 0x477760eeec1ddd83bbb577774eeec1ddffbfff4ffffdefec7ddf93bbb077771eefc1fdd83bbb477760eeec0,snapshot [0,134,168,173,192,348] 0x477760eeec1ddd83bbb577764eeec1ddd9bbfbcffffdefec5ddd83bbb077771eefc1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec1ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x4f097ade64f067191daf84c4ba5a917f8bd67324261d2b8541b6220867de8b1c9df170b96ce1c03b58e904583ac25d2d48bfdbe0e0d882c40cf450db27a8ed68c9647b18919c3ac7adbd14da644323586d835e3acdf06f8495e4a35911d7061875c18a2819e64615264a81cca3229e18ef35436b7630970d77607707998daf85c4b5300a785698b2c5009dc0ed688c18c47946d6a23e17709b7e64c910f2818ed675c5a9932443ca063b59d706467327bfad05717bcde176fccc4e36b3a522318f8f065a61d28ee47172648e446fe2343b90e88f07c3d50c235044244122b427b873bf4de727a875876b2ff6f83837c051069d7c9022245a62cb098e36452c189cebc76b5a62cb098eb4c2e807bd1745fe110887c3ca74a1308ed11a8a1827609844b23b45c670bb855c35e0c12d5c6474b3100e387148d445e1dac758b2ae177061718b6464ba2311926270db2cb13a77383db9d411795f4dfa6f81c6476b9929374ebe4c23a5f0b96b679650c1dc16a6627df9711384d5f73b5bd6c95e4a32ff06e8984c84460a28c64e323afbc1ad19b47c3b586b939e8cddbfbd4de91bf1841c1acb368857a9f0e77e66277ad9dc095e4a3e0df0b3833c07afa0c6197a745246bc196555f4b9edd4ee84c759b157d1c65c3edf02d31658af218c069c3464a224e1992bc8b8ca3ea76c628dc2e266fd0ebe7506ed2ca95f0a054eda2a891a8570cc51e9e64c7c8e206b935298d3009d28e8ac9745b1cdd92e8b64f131894a773ae16ef343cbbf4b9d06d98c462b7a2ef97743bda24e28acc7c4b41b798adb529f93a0bcc874263e4fca7894105c822086b86de9e2e262cb541862b1c89158969c2ddf0a73cea8a082d04cf13b6a2b63ab18e1208ceb97b6f3881bd2de6efc93ae60d302b6c4eb0726df892d0944cc11b79d0519d47a42f18acbdab39306a75d8ea36f19187143810b1579c295954c6313eabcf87a1bede6993488947cde39c5c39a708de1efc7881c0751592d0945c358529324969c1b4eb8f4876c61151592d0945c2e4ca073438af331cebcc93e4741b9a2689644f12b9d1c5c628cd6a3d6f0f79aa074f996ccb3706b631d1f1ed4f3336d387c9d81eb315cc95e66c4edf9ee7778fc3d6dc1c98ebc9f28eda81f837c19df03d6ce94db83a08bcb7c0c75
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xcd13243b01d498e28ace2fbf13a808454109c40ea21c89222e50ce066a0dacc5de97061e061a779c3cb77e6c621a1a87140e211e1170b5890872199ad30f1264d0ec70b13ea9ee8fa10f63811bb6febd65e71c39e0df01e8f475f7a2a6f5e101d8901a8ace2ea084e811c86407124e81ea5c8c5b6df0220f87dc40108b75048623faf24c714567175040c61464b8c6fa9804a284da47a09637e28d4a3d70b37f1c18a3d1d7c423bcc8f8a87140eb545a60847845c2b182ad953c0dcb3af9d2d3621a30cf9c9d0e4c89e0c0d0c6669e06e5ef49bfaa1c3a870d473a23f6fef0b13ea7a41221d7d4104c250e7088e747175039d75410cbd46e287d8eaf2d0dfa178ebe62b26df0ab87dbdfdf2bd2d4028d42393cd293087de15f06779a211644b201718a19234b18d1b8b062d9074e3b41d50ea11ac42245f393ef8779c9bb3809bb55f0f06deb46f863c72759a92477bfc2c7b33d6dbae62b10892e8968a0831588446dec753af9824922884e0c51e93ea9bb1900c7b881c1be0392393ae9b1315d1eb833c64516ad5047637f462f0b18ea4c26d42d51698884e0c708b7d3c0ba4d42e5ea6f483c49dc040c1d230298049229e339b8818e28df5df0efb5c8dc519b0cca565a5d9185b7d4e287080e091313c07701036ee77db31be33b7a9bac84b4f537d59007701036fd53e43951c8876039a8954faa7bb87ef537a40e54723c673b80760e649b1199ef0ce7488343eb71db52732389070037c30d185ac6d3dc230de3b91b7c25c10ee3203787c075b188dd9108a74f011e91c62303a813259904e844ba38c9c822ce113cd0c6eb63e18f01f79637f11612dd3d49f54f76fd78a3c0586242e0c401a71978770ea073744b869c346749df0ae8d6c63b51d188b3837352e282d509d026d1270819c4ca1f3106f323cadea220915a3789cf3102d537e6b8c6eb370991273757e067d0606ec8dd2c154649c810331d48c6b532f39c4912e47d0ee22153881dc58f130b78fbcbe02ef49402b532610c79094463afa57903829c80e95cf8ee7bcce1f32254029cfe0c71111b81b62d72210de287d399081939e1d10e112e86664b763aa25d10af2d658a7d53dc8a3de3d238daa87d37889a8e647497a9ef9780bc2ce1ef05f84dbf230997fc6d2b7646a131ce94221
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_27 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,73,115,117,118,122,141,153,154,168,175,179,198,206,212,213,229,286,348] 0xff760eeeffdfdc3fffc7fffaffff5dffcbbfbffff77effe9dfdffffb977ff9eefffdffebbff077f7feeee6,snapshot [0,117,154,168,175,179,198,206,212,213,348] 0x77760eeef9ddd83bbb47776afeee1dffcbbfbffff75effebdfde7fbb0777e9eefd7ddd8bbbb077766eeec4,snapshot [0,117,154,168,175,179,206,348] 0x77760eeed1ddd83bbb077768feee1dddabbbbefff75efee1dfd87fbb0777e0eefd3ddd8bbbb077760eeec4,snapshot [0,117,154,168,179,206,348] 0x77760eeed1ddd83bbb077768feee1ddd8bbbb6fff7defee1dfd87fbb0777e0eefd3ddd83bbb077760eeec0,snapshot [0,154,168,179,206,348] 0x77760eeed1ddd83bbb077768feee1ddd83bbb4fff75efee1dfd87fbb2777e0eefc3ddd83bbb077760eeec0,snapshot [0,154,168,206,348] 0x77760eeed1ddd83bbb077768feec1ddd83bbb4ffff5efec1ddd87fbb0777e0eefc3ddd83bbb077760eeec0,snapshot [0,154,168,348] 0x77760eeed1ddd83bbb077768eeec1ddd83fbb477f75efec1ddd87bbb077760eefc3ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec5ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,79,111,138,156,160,179,192,348] 0x77760fefc3ddd83bbb477770eeee1ddd83bff077f75ffec1fff93bfb17776bffff5dfdc3bbb877761eeec4,snapshot [0,138,156,160,179,192,348] 0x77760fefc1ddd83bbb477770eeec1ddd83bff077f75ffec1fdf93bfb17f76beeff5dfd83bbb077760eeec0,snapshot [0,138,160,179,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbf077f75ffed1fdf93bfb177763eefd1dfd83bbb077760eeec0,snapshot [0,160,179,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbf077f75ffec1ddfc3bfb077761eeed1ddd83bbb077760eeec0,snapshot [0,160,179,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbf177f75ffec1ddf83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ff5ffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,39,54,81,135,141,154,168,191,198,210,212,230,249,267,348] 0x1ff773eeeddffdb7fbb7777fdeeeebdfdcbfbbf77f7fefefbdfdd7bfb3ff76deefcfdfd9fbbb3777f2eefc8,snapshot [0,154,168,191,198,212,230,249,348] 0x177760eeeddddda7bbb777769eeee1dfdcbfbb577f7defec9dffc7bfb2f7769eefc7ddd8bbbb077760eeec0,snapshot [0,154,168,191,212,230,249,348] 0x177760eeeddddda7bbb777769eeee1dfdcbfbf577f7defec9dfd87bfb2f7761eefc7ddd8bbbb077760eeec0,snapshot [0,154,168,191,212,249,348] 0x177760eeed9ddd87bbb477768eeee5dddc3fbb477f7defec9dfd87bbb277761eefc3ddd8bbbb077760eeec0,snapshot [0,154,168,191,212,348] 0x77760eeed1ddd83bbb47776aeeee1dddc3fbb477f75efec9dfd87bbb277761eefc3ddd83bbb077760eeec0,snapshot [0,154,168,212,348] 0x77760eeed1ddd83bbb477768eeec1ddd83fbb4f7f75efec9ddd87bbb077761eefc3ddd83bbb077760eeec0,snapshot [0,154,168,348] 0x77760eeed1ddd83bbb077768eeec1ddd93fbb477f75efec1ddd87bbb077760eefc3ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec5ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x289b1d50bcc5a39b9246e81bf4235917cc1a20637eb8cdbdbbc7df2f0786fe9f53c193086c89ee50d23707603644e2077066632724a3c19c8dbb4e1cc1787583a41b231d77cbbd6e1f714782e4553939740b90dbc783081a65046b22facb90bcf32631cc7167cafcdd36f826502d250098f90701af2d111608e46f9dd870f86c9330e1131d5402612e0c6f591209db4eb9d288d6c75631c18035f320502c1e119dbd242f267840c74138a0781e6bc134f1276c3b8700de5a128b444720ee6f4b7adbc71b2189c41a20b0f00755c405aa17c6f850bc47d5971d28984cb1df13d2d6dd31e10370f9999330deb3d4de9058e0d6a678ee09a95062815c40b2edfaa17a661bd6631b2c49855e05cc3363890897e1c8ec11b843522b41f7837be2e33ccf264020d4eda2550fa390105891c48b8975229dc0a0650065e93b479c754e2ff1237a47010cd9bb43462f2177714379bc22de66fcf85820b1031df864077085c22119aeb2c50d8dad3d48c9e22128d912b544e7b7d5bae36ba40a33c8e4a1cdde70b779aa01ae92d51698770e116fce17077058222119ae4a3e0d883570a343193bcd16b69f53b82d4cc4eda531db23d3c04a36f49d7cc40c750ea0c9c63fbf4e02a7d7836627df9f06780ec800e8ad50c40e084fa98ac42275f6400747881c4439ba7c939e1d20e8bd22652df590af065e68c622e4b1889233297233d237ca732596ac15e9107d6facca6636f347a59bc50fbc3de16efb59ae4e85040845ea7be5df0ef88ea04b41b78845718b544f91881391bd24f711ac3b8f534cf1d413c299e63af089b8e737af22820ebe74939d12d148238f63aa338ebec634eb91ae8f8b895bc989778fc401b7f01c422b8c453a2549744b4796a78380fc1b796a780ebe36f25d714642e4e8453a2553dc211e115ce0bb6468658a28cc5638fde3bcc8ebea1fe1170677c28a344b8847862f221b79d043a29972359d403b1bd226492e9e6846b858c294423c2b23188fe931328a3d28203b837f7a9f0e49b7bb93aff065e4a9ee4538e4442237f792f0d5e44211e15f089146897108f0c7787c055169dd991062b108a29d9ae345484475868a62b25d7110422b54e0db1d89682115aa708b87a8956fa9804c562111b78d0c60a5a32cf9325bd262be202d45410caa
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,98,154,168,179,198,212,236,348] 0x77764eeed1ddf83bbf477768eeec1ddf87ffbcf7f77effe9dddc7bff577779eefc3ddd83bbb477760eeec0,snapshot [0,98,154,168,179,212,236,348] 0x77764eeed1ddf83bbb477768eeec1ddd87fffcf7f77efee9ddd87bff577771eefc3ddd83bbb477760eeec0,snapshot [0,98,154,168,179,212,348] 0x77764eeed1ddd83bbb477768eefc1ddd87fbb4f7f77efee9ddd87bff177761eefc3ddd83bbb477760eeec0,snapshot [0,154,168,348] 0x77760eeed1ddd83bbb077768eeec1ddd93fbb477f75efec1ddd87bbb077760eefc3ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb477f75efec5ddd87bbb077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe0f71111209c438b9d0492308f6fea87cee43010cf89753ae46ba54983471e7582d56f1f856f3378941b2bbd05ede191ac5d509ab97ef3b7c236499011108d6b66799276c6ee763655124786acd74fa9844eb0c7526170af844c634fca7106c89f5e0def30dfe1a398d6249c8d74022adcbde0c5bd4e43c04346c4dde6b2a90dec6246e2c986c9091de7f1aa95747e4fc86643b09c84c907706c8712de6b2a90dec5050fa352e8077298e9d60e929a90cd18358ebc074670d90eb04ed261708b857be1de657c1410343503be311f47895cc08fc68675d63af1206c9c52662b2ab86bbd22578b49108b04a3e318d3c09c463a9d28e4e71279a2bbb7e846b39331d77ac6251c79dc2404f324f76f1c3b932844819918ea9ee9942240cc8c7541a9c5cb7af323129d24ee11dbde6ef1f857be0dda23e8c564b41068948c67c13a5f283290446b51589299d48ce12bd78241f202de6b2f64442479ba1110b8e4b41b78834c5619f0cd06e8c6671717d4241b7889071016b83ab06a0eaee5962e70c5046f4b799c13e156f946c8758638dcbe13c890a55d1f9e9023250dbc858eab5783f88d1182f2166c70e779fc2e106b2f49c02341191d618ea4c2e05ef30ee485e1c839196cc79927070ba69846bba05cbd45e7995b36f8973039246e276d120642deb70d7845c055b318949848901b227d53dd0b93b822ed4362373288e5471e78912ed1f04c24e026e88ef8b7c35df8f0adea6f485b718496cc70c58221798b4727b97bd01c8c89024a0d0c73a1c04d4072487bbbfddd6fd08bec5add311ad3c07702c22c4d436f1f4cf6f5b83ca1a1b22de548aa1b1ca8e4448877044831d58c65001220d937c5c19e1f3cc8e4e21e1b2225d10a327631869cf774a53891ce8bc6dcf6d89e5c6c8b66235924437e63e30931d77ad72fe03ef96e5e3991c8a72137434324a124596063e4fca73c40c7274f722ed39eda9e05efb77be7321a188193f2327e0dee5b8ceb6e3092d9ae80795a4092146922066751dd997a9ee235f014ebb2270e007253b645f63a91af87289063187813b699e235b7b4e74dcf31b9238e6ea1f4f70d2440c60de15ef2f78fbcc50f9d74720e4632528af7a49ee45392e93f3c1be0f0c9c40cf463c1b88165c3640e00d148d645f4f72711b78890
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,116,130,168,202,212,214,348] 0x77762eefd3ddd93bbf077760eefd1ddda7fbf5f7f75efec5fddc7bbf877f64fefd1ddf87bbf077761eeec0,snapshot [0,116,168,202,212,214,348] 0x77760eefd1ddd93bbb077760eefd1ddda7fbb5f7f75efec5dddc7fbf077f64eefd1ddd87bbb077761eeec0,snapshot [0,116,168,212,214,348] 0x77760eefd1ddd83bbb077760eeed1ddda7ffb4f7f75efec5dddc7bbf077f64eefd1ddd87bbb077761eeec0,snapshot [0,168,214,348] 0x77760eeec1ddd83bbb077760eeec1ddd93fbb4f7f75efec5ddd87bbf077f60eefd1ddd83bbb077760eeec0,snapshot [0,168,348] 0x77760eeec1ddd83bbb077760eeec1dddc3bbb477f75efec5ddd87bbf077760eefc1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75ffec1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x392cc818eadb0de7ef6b844b6510307bdeb688c52908d03209bb5930f58ec6590df0627a6391c07adb35de0cdb0de70d92bc133c5cc08ec985c50e11426a0d43643b19824e724a310327d4e6474a2610d9095621e3b1f067831c0b82f70fb7c48904e79cc894433a2f71cc8903be2655323c91c7252fd0cc99aedda4eda6c4e944c22fd1c9466448d0f5b83164dbe2de59bc49845fa39297b9e65be0df0ad4894433a3928d9388875423e26ec98436463aefa5bb4c755bd3db9b60491de792be6793205029c944164c21b236c13dccbd63a9c943def2071a1d8d45e364df16f80e4a1e75a917e9e0c7833aa087b7c54ab3b197fd4565fa4faadeb7c5c35e0c7017775c2c5b20ce96a8af24cbc795b604c263af0b10e4b1adfa17d8bdc9bb24687483a2f32399119d0fab174e9976c8ce1e80f7ee9d3ecc890e9d1ea3cb1cb5bd11077e9bcd39c9c94c265ff1b4bd2c416206b9c12889206204e2216c61a7234ddefa78162f283c2188e001b644616b83a61622260650320da4de76ec2ba5c07233dcf88f688c431168c87a6ee6312d903a5c054f026f539a20b4d6874f7e648ddde17ac3a42063919c003a4b044f0082c40dbf5df06eeb7dacc5246976440cb5119996b90602f8780bccb80ae0d39b9cc93885d024807a0374c9757e2198b4058c179271036c88cdd86f309461c14d8eed37d3be1433067c3749d34dd918d32288c437083440c47b389081b7c1bb9de6b6c379fbe2e1370b9bc5bd26eb1ce93c44914edb708b6c49123596d8b54840de3ef80ebe36451697643a5bed4fa9d78ea8e464edd7756c86203d4b22df035dc86e71338568a92f69244422a2d31070d63b6b2e799a76f7cbc2225ab7083a49e21031d7ce82dd639d27889229db2db16a908045fdf0704c6c85b62d521008beb2e4f13d19c40b2e8f293753ea2062616f5b7ebc22e0ba2a112cf0638b92dee5e3645aa091cc40b531141dc8ee03645aa38986c8c753b18f3840ca079ad4cc3845bcce242e3312ce46503a178c40b4c63af15115cb3e1be0d9263d5e498e28ad4025a25772cb20f0f05106b2e78815f4af252f4ebe4b5de670fb83dc44de932a89234ab3090d9238e1a722fac193885d02488c783a2491b9789d071e3773ac11af7c2f3378912448d61c922fa133787be0
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xd5bc0ce4a9c44336ec0e4a1cd627bcc8e249952e296e56327121d226c4e4bbcdde716b86301cd4d8867f7e5bb4de38d143a247c392c7bc5dd35262599c26489df7abbc80b546da4da8b208e41c5ddd3c237607320e68d1618866cdf96e537bc4690d78c613625b42396ee9e0c1ba0d79cc8b93bcede7b22b7525900d6869e378c66220b12f777bf43918714b8a5c10e892166502f6195ac14b929b90d6a6d4663bcd392ef4a6481e81a18cccb92b2c43906bde3e1ba22b1bd4374318de6eed1914c784f70c6165b324e0defa779fbe0df1319989e9cf2fb1641688b542fb1c337c5bbc44b21c8b2058c17b2d537a507c83836d16c8b222ff17ea0fc5f69912e316c8b222fb3c0d33cc4fded713384cb64e116f3035a1ac6d23c185ec5902c6116ce2817424c26f4e9849139ec76868649864797249311c03976fcf8329bd22c21c9bc44db799a350647bde7a46fc4b7a1b64fa9ba933c5fa2fb701465e47c1919c8d609be2783119d6085f62390b237995ec625d7710e45f698f2bc95d9bde2c0319b7e846798f2c138c9bcddd84725c00b7239c271133c832188313e6744670db3d5dc01c1324c6e9b8a45fa2fb42596a5bde9940c410e445bdf96eb3858c664fa96413c089630117e8e4ac4f83f4198bedc2643917e8bedbcc6f137116345902c64d4876860284b23516a460283f71a9c648fe1d62bc960906462d2bc9e0dbbce35708b761bde369a0d15d4c66632916e6a4872df971137adc18e05efe1eb0b3e90a9c9490a1eb5971808bf436462d12703ce9c42f7707abb6c6319d07bf845bcf44b22113761ef45551e96cc6022fd0d919009e04541d7d8b49e024e079d388c4a221c7037e7c2c2f77078e4a9bb0f7a2a994cb6630117e86c9bbb99617b98eac630d706b56ccf324ddcc793c49cd7a36e583dfbe24544d698eac5a532a87c9221ef78d0be934e714631bd4d3b6f485228ee145b47564071ab831bf3e1f708b79874d6f1371242e21f3991c8ce4a1eb24e120537674a18687bf79dbe178346f5377bcd2fd0d916c8a2d4faa6a8ea874a799a8b544ef33e246f953b75f090acce96c89f64f097b8b92714248ef7e37a9bb2d71cc8bddbeddf0708896a8a844b1d283ce9c4901c26a0d4db0392ac88bf4b1a2f72c98de244c4eda7d4984739
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_28 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,79,111,138,156,160,179,192,348] 0x77760fefc3ddd83bbb477770eeee1ddd83bff077f75ffec1fff93bfb17776bffff5dfdc3bbb877761eeec4,snapshot [0,138,156,160,179,192,348] 0x77760fefc1ddd83bbb477770eeec1ddd83bff077f75ffec1fdf93bfb17f76beeff5dfd83bbb077760eeec0,snapshot [0,138,160,179,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbf077f75ffed1fdf93bfb177763eefd1dfd83bbb077760eeec0,snapshot [0,160,179,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbf077f75ffec1ddfc3bfb077761eeed1ddd83bbb077760eeec0,snapshot [0,160,179,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbf177f75ffec1ddf83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ff5ffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,78,98,149,154,160,175,192,193,206,236,348] 0x77760fefd5dfd97bbb47f778eeed5dfdffbbfcf7ff7ffef1dfdcbbfbdf77e1fffd3dddc7bbb4f7762eeedc,snapshot [0,98,149,154,160,175,192,193,206,236,348] 0x77760fefd1dfd97bbb47f778eeed5dfddfbbfcf7ff7ffee1dfdc3bfb5f77e1fefd7dddc3bbb477762eeedc,snapshot [0,149,154,160,175,192,193,206,236,348] 0x77760fefd1dfd83bbb47f778eeed5dfddbbbfcf7ff7ffee1dfdc3bbb5f77e5fefd3dddc3bbb077760eeec4,snapshot [0,149,154,160,175,192,206,236,348] 0x77760fefd1dfd83bbb47f778eeec5dfdd3bbfe77ff7ffee1dfdc3bbb5777e1fefd3dddc3bbb077760eeec4,snapshot [0,154,160,175,192,206,236,348] 0x77760fefd1dfd83bbb477778eeec5dfdd3bbfc77ff7ffee1ffd83bbb5777e1eefd3ddd83bbb077760eeec4,snapshot [0,154,160,175,192,236,348] 0x77760fefd1dfd83bbb477768eeec5dddd3fbfc77ff7ffee1dfd83bbb577761eefd3ddd83bbb077760eeec4,snapshot [0,154,160,175,192,348] 0x77760feed1ddd83bbb477768eefc5ddd93bbb477ff7ffee1dfd83bbb177761eeed3ddd83bbb077760eeec4,snapshot [0,160,175,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbb477ff5ffec5dfd83bbb077761eeed1ddd83bbb077760eeec4,snapshot [0,160,175,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb577ff5ffec1dfd83bbb077760eeed1ddd83bbb077760eeec4,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,103,134,135,137,156,160,173,179,192,210,213,348] 0x477760fefc1ddda7bbf5777f6eeec1dff9bfff277f7dffeefdffd3ffbe77f6beeed5dfdb7bff0777e0eeec0,snapshot [0,135,137,156,160,173,179,192,210,213,348] 0x477760fefc1ddda3bbf477772eeec1dfd8bbff277f7dffeefdffd7bfb677f6beeed5dddb3bbb077760eeec0,snapshot [0,135,156,160,173,179,192,210,213,348] 0x477760fefc1ddd83bbb477772eeec1ddd8bbff277f75ffee7dfff3bfb677f6beeed5ddd93bbb077760eeec0,snapshot [0,135,156,160,179,192,210,213,348] 0x77760fefc1ddd83bbb477772eeec1ddd83bff077f77ffee3dffc3bfb677f69eeed5ddd93bbb077760eeec0,snapshot [0,156,160,179,192,210,213,348] 0x77760fefc1ddd83bbb477770eeec1ddd83bff077f75ffec3dffcbbfb277f69eeed5ddd83bbb077760eeec0,snapshot [0,156,160,179,192,210,348] 0x77760fefc1ddd83bbb477770eeec1ddda3bff077f75ffec3ddfc3bfb077761eeed5ddd83bbb077760eeec0,snapshot [0,156,160,179,192,348] 0x77760fefc1ddd83bbb477770eeec1ddd87bff077f75ffec1ddfc3bfb077761eeed5ddd83bbb077760eeec0,snapshot [0,160,179,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbf077f75ffed1ddfc3bfb077761eeed5ddd83bbb077760eeec0,snapshot [0,160,179,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbf177f75ffec1ddf83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ff5ffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x63b325c36c91c1da71323e1bdadef6f8780a3430f331895e6b5122fbd217189bd391e243759bedde76f7db68a4514824343ca73d9a78eeebbadb41a29cf7856cc3c48312dc3e72e6619cf53dccb50ec1cf4be45da37f8b30dccb06ded3c48e7a72edf970e63b41d82fd0cc779c9c49a7b30e0be2c80c30c606281ba6da425a0cd5de1682650da81abdc36f6b774f578de1b50ce0331de770e77bd0960d921703b11c41829c137b41e439eefcf729bcde16c32d19add54378ddc6fa38f1189dbf87bc2b5d1a7208bf06be1af15f138ce7649b2293dc4914deac79c00dc42fd17ca0f89c45972c99bcc6ed2d906e836c84c20db13d60c5da7abd29446e9ee2ed1c95388c8811b976a0f81e03822c7b7b5bf3e09eeeb84dc1a6f306646301ba8e92d99389bf24c686ea11e46e15f0af02c63b422fabab752c66defb811b694771458ea1eaf1c45bb42587681ab1848b9abbd07ee356ee97183dc50c32c992ef33e3708fd7183a49ad6f3b7bdc2d8e90704bf45f24faa7b939e5f225d2cba3bc1c12fd70bb7e6a2d0e4a6c5eaece727791b9136b3550c36d133c1c1aef6eff775bbbdef13b07ac37f7abc311431bce59aa7e4f490c450c6fcb837bf1e156fd1e10b3f57e1c9d36a59078f118d36a75ee1eef318b446ba4bad98c746122ff088387c7250db277cf523320ec17c96a447b1d40e91ecdc50def52d0f6e76f8e93daf7e5c2629e08c44594bee1142da94ab663893cd06641d82f910f4de25a022aa730e2230a2339154de25a021e8cad353bba4d4ef3382fbda18a074cf5276f8e2ad9b7e50968332bc835a9b138938826b476f1d238838ddbce6f6b73ded7c227111d15bf4f6bdf91bc4b4043d1959155353bdadef70a9938e2010f08a2befc313af148446264231d2cfb856cd64f0a7d13c27a9df96272befc268fe13cc9c875e59f1c94bb463a13ea3513e84ed71970c77bcf5911027d5c1c3dedf9711216c25a315896146476fe15b87e452e0eafb93b78a0e35118d7dd67dc6486ba335c3637d1c788c4edfc3de15d7df8afc2ae246f1c91fba66d787a039a5b459f3769b7874518f06d8e4ab042da163035884841b2bc039a725ddd6ef1b51c2639396c83a631e5932c7a12d06631d0c1433fbf218c6f7a4271da794921779c70422b11405e41ad
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,134,149,154,156,160,179,193,194,212,213,225,240,348] 0x4777e5fffd1fddcfbbbdf77f8eeefdddfcfbff97ff7fffeebdffc3bfbcf7f7beeed7fdd87bbb977760eeec0,snapshot [0,134,156,160,179,193,194,212,348] 0x77760fefc1dddc3bbb977770eeeddddda3bff977f7fffec3dffc3bfbc77772eeed5ddd83bbb177760eeec0,snapshot [0,156,160,179,194,212,348] 0x77760fefc1ddd83bbb977770eeed5ddd83bff177f7dffec1ddf87bfb477772eeed5ddd83bbb177760eeec0,snapshot [0,156,160,179,194,348] 0x77760fefc1ddd83bbb877770eeed1ddd93bff177f7dffec1ddf83bfb477762eeed5ddd83bbb177760eeec0,snapshot [0,160,179,194,348] 0x77760feec1ddd83bbb877760eeec1ddd83bbf177f75ffed1ddf83bfb077762eeed1ddd83bbb177760eeec0,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ff5ffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x50c0d153e88d01a187943c95de6da2dd8e5d20f2798ed846e2337ab879946423fe1cb8396ecf571a291e992fc6eddd70ab85a73d8511804bda4b68513d2cb93c191a29d8096d0a2198efd77c457c18a07245811bf46857a17204b644da20c96d7398e3a1f7833498a3d2861413bf5e242c5c8e446343ea1c58da4724419b505a46d62be0bc9b681c16e7b69f79bbdadd3b73db6247259fefd447eb7664988cd3e91de79998444694a537c9b6c6301cd4edee677e5bbfe286fc77bdc2cdfa0d706647275782d916a9be0719079d89e1c538a1bb19149f939e9c8cb6c74a2db11fb84dc05df9abc88aaf16df4dce08aada86ed1c9e189bf284f312e0c45da0e6c83e69f0b983eb1998974765a206303ca332233d771b50dda393b12d63c73d4de8b918969f5862079b79dbe0b9f319932e723625cc7989eb1e2ed313c3745aadef26783646db794879f79db9dde670b785448f4ca90c0db219c57938815e0ddaaef3c215d431883e17f96a972f3c1b6a8bfcb64de66f81698aea2f716d8664b4c46a11c8759bdee131e906302436ed3228e4f0c4df9427989706271016b95d43323938ec2188b4c5a21d7943107caef22ea3e846e0e9312d3909bae1370acb5c1c92ed6fcf7c149719816c964cb1e4243691350da819907561886d92f7123b7c1bb4b97ef3ae5edaa7105ce4e244691d60ed384dbde645319b78fc2adf8a1c13902c80d58be05ec1e59ad0e916d4b522f917fabbc1b68ef0880c74b2e4fa935497575539c27108c61b27903e07121755b99b24d413bf1e133c8564c9c418a16d9bcdc2ee0d2c98c7437e30931b63a476f9b04d4a0e02c83970e2868a3434cd3c878591d28e29b88590c6d18c1ce3835bb0e130c60628de623b090cedfbce86270bb7e509e8491d3065e1e47a00d14e7b0c464dd7a1b69c05df0a409f251cb7996fb6bd0db439ef06914689763c6f7d926c4b64ff06e90b476afc1ce0e3e5f22ed1cbb7e4b2658f17c83b09c4de757785f06d9199b6d0e644390f2623a6c13526258bc934432faef31a77b5bbadef327c8dc43d0db11c8616b051a29765e665fa6da1c7d32e5fa22f97c8e09352def6eeb7da73d59c9cc8e46cb238fd7785ed0c4afc6ee83cacb5123961160c5f2198117f7b58904f7271075824e1d20b9a0fccb5
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,78,84,118,141,160,175,192,194,206,210,212,348] 0x477770feec5ddd83fbbc77772eeff5dddebbff277ff5ffed9dfddffff977ff7efef1dddabbfb5f77f0eefc4,snapshot [0,78,141,160,175,192,194,206,212,348] 0x477760feec5ddd83fbbc77772eefd5ddda3bfb277ff5ffed1dfddbbff977ff3effd1ddd83bbb1f7760eeec4,snapshot [0,78,141,160,175,192,194,206,348] 0x77760feec5ddd83fbbc77770eefc1dddb3bbb277ff5ffed1dfddbbff977fe3efed1ddd83bbb1f7760eeec4,snapshot [0,78,160,175,192,194,348] 0x77760feec5ddd83bbbc77760eeec1ddda3bbb277ff5ffed1dffdbbfb877763eeed1ddd83bbb1f7760eeec4,snapshot [0,160,175,192,194,348] 0x77760feec1ddd83bbbc77760eeec1ddda3bbb277ff5ffed1dfdc3bfb077763eeed5ddd83bbb177760eeec4,snapshot [0,160,175,194,348] 0x77760feec1ddd83bbb877760eeec1ddda3bbb177ff5ffed1dfdc3bfb077762eeed1ddd83bbb177760eeec4,snapshot [0,160,175,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb477ff5ffec1dfd83bbb077760eeed1ddd83bbb077760eeec4,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0xe991d8374181233b6a131a457a52eeeb7b423f1191dbc9f674c1da6f7a16dbac3380cc83a81d31da241b779c2c6ed11d837418137f86b58b4dbc6d47110e464690d906b50881d3b9f1324e70f02a3d42c637cc9763e164035a6e24c6a0e216cf452e3f07a37d480e18ef6936284b42e90e4e6472378686e8e55be1b9e0ccabb5bce57786e86649a93a66fd4db46d557826c48721ac62d2ba8665bbcde66f9774dc180e88734e8ae0c30c37696a8b4c99406503181d30e8919e0f90705a2073438a9db30c36f0e8a618234b6a0e6c9b122a06f88d2b060df6f693c230d4f1bc35b51bbcdf2f09839a1c523b0cac90a61818e1c20b924919940c70e966184f50dac458763e0c701779fbe04ca8c78e6c1e87a21caa189c35dda71318e231c42536f08e4727392b69989ef4439392cc94e9e10e29c9f831bf2ded0d0c3d04858e5ac193d4b2edf02cb2148e266eb1464e4edbce2a12cc94f1e5393b6f15e10649a9278c6d61e8300b2298f07270e9ee9b761c18659125090a72539b17149405b90f4073433e1e839b6e977c31e50e6ef977bdc1bdde2cb5e884b3253f067889be2e0d701d128888250ac993b6dda6de1d1520c4ff3252cb16085b46d47098e4eb3d59698618f0476e161d0490af0417b2c798ccb54392ef4b7c04b325221748f87361a2a20d14e85d23b1c4d65a6014f00c145fa7501bf88b3845c05e03a3149e6cb5389efa53ec37f4fa22fb7eb1d68e4c24d0b707d8329cd8b8a71362708c06661e80bb12e8c029fd1191d80e4bbf5de3bca4ede6f53b02c7b7c08be1160884a1c2cc86241c16a877325d7120c2223211622fb845bc3e0d874c39a4726ed36f0e8a72725992938a9be218f46fd1a15e89902c18b448d018c37991a04b639c0734392b2e0e8ef2f7e3bbadf02e411a04b62489768b6cb2e51911c93b69cd441a1f669a62b3970b20e3f20f3dba3428ec738ddd6f2ce968d025b2d9d67fbf5def71423884b64686f88ee6e086f518623925b66da418896cb2e5933799b6871f8e4c188374f3558316db760f3546a170560c87218e52e11a872527fef4b7c54a511f97698da7385c82c791a84baafb176847e4b6afb176847e8d0e16ae429309f44e2235096dc48e0ca7d496dc2bddd709989e2c4a42add9b6872ea3b12d94583dc
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xdd36eeb833bede1371104648bb397286d19250112b70d539e4af251cd685461c015107093751d28e2a73d3d437b26488ccee024544828c96a29ea7bc98177c2612e1eeefd436b764481dc0c25c35a4d224146460d3a618153f29cfe17705e13ccc34d893dde0687266ba32495e4a3de6bccd12072e24c6fcf859bf2e0c287c4646185bcad0499261850d88cb880732e209d3094e4a144a2220b184a10e896d864107c8382d11b78469250a1c063084a18f31d488a5ae18e0c62651be0184870037ce0c651318ce6c7278e5968837c1c55836f809428382d10b9838ab06631a20b7cbbda5a6220b779bb430c32f451ee205029d293b6dda1690b3030aaf0c4606e88e499ede19c9d3881b619936e15e1bc7e13312e3decbd992b6a94309ee62591bb7e7c2a85e6f81104a051ef1d28e6ce2079086f88e43321848c3437dbda4e6bc8460a7361996f2f84d0c8aee5cd9e3c57cdda47f23dfbe0651318ee78732638c7f23de5da1991caa41e4312c9acb5e8a9db4e6a868af898f37cd7723f91ef7816f837bc9c4199273779fbc7ddc1284b3e30d0df1c94664b2b39211fa3ba8c127d8edabb5bcedef276d39ac5622ad2958c67251996f2e65031c392b1590cd4b40e01835e02c5a399124560c5dab9e6f85609bba2d9868db866f92c00bc85ddbdedf018ed429bf565ea20b7cbc2ce0f576a190cb239e929c9428944417112bb47a93a61e55926c8a45d98e8440c66a3b1d315d45ae1993c846602d0af6319b854dda90785f560ca064e26f8383dc3f11808a16cc74ce0da86c992a1884f1d3386a1e758ca710c1a7386ed286ce98601df9123e668b4c98c0ccabb5485a3b4278e99be567393748dcf163766ef292ec8a625c27a0c46ea1880734392b263b7b768ce433214d0960c76f4f994278d60c1c13b7abc37b4b4c5a20dac46e2321b588ff872a1f1bb8daf87aa1b2648daf86bc2ce131dbcbb43321684c7b7b51c42d716a8edee2064993ff84d5dadef6f3385444c0dd47a640e46e1bbd25cf52c93645707b7e28700f00c9c8d7497393acf9c08dda6de1d163ca1e00d90c5036c1d81856f4abaeda8e133c08e541e0dfaef1c91f352832278d986b4457506e83a81d37b30ec139c6ff8f2ef79b51bb45aa1bfc3024760dd3169b505b457806e83641d4
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_29 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,78,98,149,154,160,175,192,193,206,236,348] 0x77760fefd5dfd97bbb47f778eeed5dfdffbbfcf7ff7ffef1dfdcbbfbdf77e1fffd3dddc7bbb4f7762eeedc,snapshot [0,98,149,154,160,175,192,193,206,236,348] 0x77760fefd1dfd97bbb47f778eeed5dfddfbbfcf7ff7ffee1dfdc3bfb5f77e1fefd7dddc3bbb477762eeedc,snapshot [0,149,154,160,175,192,193,206,236,348] 0x77760fefd1dfd83bbb47f778eeed5dfddbbbfcf7ff7ffee1dfdc3bbb5f77e5fefd3dddc3bbb077760eeec4,snapshot [0,149,154,160,175,192,206,236,348] 0x77760fefd1dfd83bbb47f778eeec5dfdd3bbfe77ff7ffee1dfdc3bbb5777e1fefd3dddc3bbb077760eeec4,snapshot [0,154,160,175,192,206,236,348] 0x77760fefd1dfd83bbb477778eeec5dfdd3bbfc77ff7ffee1ffd83bbb5777e1eefd3ddd83bbb077760eeec4,snapshot [0,154,160,175,192,236,348] 0x77760fefd1dfd83bbb477768eeec5dddd3fbfc77ff7ffee1dfd83bbb577761eefd3ddd83bbb077760eeec4,snapshot [0,154,160,175,192,348] 0x77760feed1ddd83bbb477768eefc5ddd93bbb477ff7ffee1dfd83bbb177761eeed3ddd83bbb077760eeec4,snapshot [0,160,175,192,348] 0x77760feec1ddd83bbb477760eeec1ddd83bbb477ff5ffec5dfd83bbb077761eeed1ddd83bbb077760eeec4,snapshot [0,160,175,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb577ff5ffec1dfd83bbb077760eeed1ddd83bbb077760eeec4,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,111,135,138,153,160,173,191,194,206,210,212,293,348] 0x477762feee5fdda7fbfcf7f7cfeee7dfdcbbffb77ffdffeddfff97bfbbf77f3eefd9dfdd7bbb177fe0ffed0,snapshot [0,138,153,160,173,191,194,212,293,348] 0x477760feec5ddd87bbb87776cfeee7ddd83bfbb77ffdffed9fdd8fbfb9f77e2eeed1dfd83bbb1777e0eeec0,snapshot [0,138,160,173,191,194,212,293,348] 0x477760feec1ddd87bbb87776cfeee5ddd83bfb977ffdffedbfdd87bfb9777e2eeed1dfd83bbb1777e0eeec0,snapshot [0,138,160,173,191,194,348] 0x477760feec1ddd83bbb877764feec1ddd93bbb177ffdffed9fdd83bfb1777e2eeed1dfd83bbb177760eeec0,snapshot [0,160,173,191,194,348] 0x477760feec1ddd83bbb877760eeec1ddd83bbb177ffdffed9dddc3bfb077762eeed1ddd83bbb177760eeec0,snapshot [0,160,173,194,348] 0x477760feec1ddd83bbb877760eeec1ddd83bbb1f7ffdffec1ddd83bfb077762eeed1ddd83bbb177760eeec0,snapshot [0,160,173,348] 0x477760feec1ddd83bbb077760eeec1ddd83bbb577ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,22,84,98,117,130,149,155,156,160,175,192,198,206,210,244,249,348] 0xff770fefc5dddd7ffbcff770effe3ffdd3bfbe7fff5ffee5dffffbbf57fff9ffeddddffbffb777772fffd4,snapshot [0,84,117,130,149,160,175,192,198,244,348] 0x7f770fefc1dddc3bbb4f7760eefe3dfdc3bfbc7fff5ffec5dffc7bbf17ff7deeed1ddfcbfbb477760fefc4,snapshot [0,84,130,149,160,175,192,198,244,348] 0x7f770fefc1dddc3bbb477760eefc3dfdc3bfbc7fff5ffec5dffc7bbf27ff79eeed1ddfc3fbb477760fefc4,snapshot [0,84,149,160,175,192,198,244,348] 0x7f770fefc1dddc3bbb477760eefc3dfdc3bfbc77ff5ffec5dffc7fbf077779eeed1ddd83fbb477760eefc4,snapshot [0,84,149,160,175,192,244,348] 0x7f770feec1ddd83bbb477760eefc3dddc3bff477ff5ffec5dfdc7bbf077761eeed1ddd83fbb477760eefc4,snapshot [0,160,175,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb577ff5ffec1dfd83bbb077760eeed1ddd83bbb077760eeec4,snapshot [0,160,348] 0x77760feec1ddd83bbb077760eeec1ddd83bbb077ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0x47d36914289c45a2225ae7c59b720dced637c2cddd167c99298d58def3379bbdae0f371216d0925b917fa92c310790bc5965646e235c76837436bde6efce376a07e0f2d48a263ce1da2935ea75da4fc8c409304af998286d49a50e1bb8dac96a2ee3aa706642eb76e2271cb855bde3b59d72bae4af4f01261388dc42f717d9bc4dc4595a7b93c0c9c257f0aee7689644810c43121855832711e05bcc2fd2c19e2d1bb4cf0c7de4246739c318b79b33062386d9e1ca1b4e2472dc01be16feb315e2c9c4de7f099e88f7f4e221cabb45fae1aeeb37b474d5b90ec095e4a34f50dac4487723b1931cc04b7a1d8709891236b313931ec150dee15701664a7cf12e8964c7c5fe5b92d4b82ee327021e5deb6b524f541f9192c8f63112bc9409ea1d20ddc6d62243b91d8dec4627627c1f843fc44263bc36c14a18110f0d5e0c2f8591267a426a2e513cd683ca2f85b22ca874921383f71138e560a1d22d4940d3309ad707b84dc05127091592f74a50a28196a335a39c2d05e9e6029ad1366e761bf1163d113d4f025916f3387dc1ee28f05f8d5bdee1ec85d9c690a1d60e8a13cb7a23b22410e506225acd326453242c76f8a0e1bde58d972466647e2f68be26b5bd2e282e316a89d339c928d39e89643941f20e09b118f36c16f509e39ca2591744c72ff485d1741e51da70aa452a071da574896bbe26de2de8761c26def6ed3898ddae2a22e91505fe4fc92d539ef0a64031dc8f633016a0b2030e83825aef6940fbed7a7a6c5e1b06223f12bc946b13defa81c94049139eefd779ab224252ba971823f12d28637a51d69984c8898e8ba4573810bec1dc2f94c89718b64b9e08dd6e4a1fe267099e0436b313c8a77e7c05de647bd6e4db039c86d9388c4b83136c379e5f69a6418a660a074e7ef78bfcda64e247bc664b5259520e0374f210d7a6d77e6c4f84d4179120f2162d6ee8e54c4f308a2403c04af313b22b79e24e5a8adc848a4af503ef7b7b5c1ee1670b915c4b58e2a7a939ecc524a2e316a8ce912b944ca029fd251b22712018c0eaad126608728386fb7899c2686231c567cb053b81cf512c30a5751cf5e1aa323b82dd86f90690e2a6c5e1ae463029dc0edfc22def12d49304a3582b2260c444c4f52cb14367384649cb98c48c9438074c39ab2c
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,160,173,192,348] 0x477760feec1ddd83bbb477760eeec1ddd8bbbb077ffdffec5ddd83bbb077761eeed1ddd83bbb077760eeec0,snapshot [0,160,173,348] 0x477760feec1ddd83bbb077760eeec1ddd83bbb177ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0xe0c07f91744c75c62738e6c4b5106ccf13b707c83809c04dacbd3b192d441b360517a73936a1c5247ac4c38bbf15a66f6a189c1786208357189e3dfa2d48f2af445aa1d8f833bb4df070f912c1cd251918c45847b13488344ca3b07a32d50eb874d862326e0f8c803a6ae3079c9e33a59ce1c00b063b59d2cbb5c195a26fb50e507058316d9912c805aa1d04e9a20d7b33d3d4b0cd85bd1d70e9a8c10e6b225901bf25aa278d718b065a66f6b826cbd0f39c7c946f4f3ae1d37833bb4e287098c30b2243946ed3c04a14e26ee8bdcb191c888dc41a1c039b9a0df1820d250ef853f28382d515d9120af01682bb8580f01ddd36e379bbda6e22d4940f1ef8ddc25a0fcb22526a81d4cc2901db0e544d839111ba7c8f4879550d945076c2374f939054365141db08df79a232b01b2724049f9e1cf14f8a5c2adef1d70e8220d5030ed0f7839524c287def31d2312b28841bc41df0a86d43e39111bb7c56b69db1ce9dcb8722324609dcb883c194e61c5036c1af63ab18d104498df9efc8ee019a17186616a2995627bc2c95e890250a7b83325b5257ef377e3be07003788e546f12370c8dbfb73c79912bc91c88222612637e7bcddf912bc940f7ddef083597a4a15c5b36dc427415a8ad8c4cb21e66d94089feb729ad70ff863bf4e0bb7f51764a1106ef3d428a0650292bd3984a3122b7d5b868c139c0ddf84cf5365e9284e109db50d97b9c0072a1750be10cc882649ae253894b465127bb758a1bdf91c48b8ea1b257928d654b227196fcf7bdbf1106b2f4943c17df0c8104888c1464928dea676365e9286bae9e05cfb3151924a359a8c74e548cf313aca909ec9c596bd4f7cbc53df99d8f7e25b50e2890c3368bb39517b894032b6f48c8f7dbbde657324dc36dfd3b94c9510a4ef2ecf05f85af53df29cdd91e4af25027b89de48e7be93bb7bd5db8ddb36f82fbcd6310b5c940741313b2b9927bc3dfa706787b33c990083540a754106928597a4af106a240e6fbf44edac4c942cbd44808377ebc50e1770b06b94760db13244672178e4a81c46623127443720f8a1b78188c836d73c4e793b836c8e1464bc38c73c53de6f0678a45fa2fb4d493890648e0a1c93886f123def36382b22de617b8e64237313a2a08dc9e037891bb7e773c4fca2410ccaf0
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,107,160,173,191,192,194,217,348] 0x477768feec1ddd83bbfc77f60efec1dddebbbba7fffdffecdfdd83bfb0f77e3eeed1ddd83fbb37776deeec0,snapshot [0,107,160,173,191,192,194,348] 0x477760feec1ddd83bbbc77760eeec1ddfebbbba7fffdffecdfdd83bfb0f7763eeed1ddd83fbb37776deeec0,snapshot [0,160,173,191,192,194,348] 0x477760feec1ddd83bbbc77760eeec1ddd8bbbba7fffdffecdddd83bfb0f7f63eeed1ddd83bbb177760eeec0,snapshot [0,160,173,192,348] 0x477760feec1ddd83bbb477760eeec1ddd8bbbb477ffdffec5ddd83bbb077761eeed1ddd83bbb077760eeec0,snapshot [0,160,173,348] 0x477760feec1ddd83bbb077760eeec1ddd83bbb177ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x2f3b24d106c8850fb148bc6c8a4f76fd77d3c5be18ef0e38ca094fa2314dfe1ba5a22850e64a0643813ed9b6c8a132890c47e25a50313ec6fc902a5a6f6943fc2de18bd1066447c393a8637eab6345da2a543064a132b768a26b447a223078dca1f39912e9683c6adf2f16f7963697b70e4446637b65a91b8e4f1c61993d3f7ca8cd8e3373e172c6d5bcf0fd43e1c10e03c583743325a25cf0761bdede5cd818da7725138ec03585dae2237f461a1c2719b1b50e2b79e1ff18f87aa18116708940c23311927d06eeb4142e9d8c6efbf1e1eb3118f84d55bca8277c08d44fa8b8c3827986feb3437e6c9c22a072446ea1fa3b86eb8c62445a6710213cc4fe226f956582653d42d3143e871e1ff0c77b4a1b3928cc83a81d36621c944604d54fa8ddce94cb2e1eef4abb4243119b8820cc9ea86f6f79b625e3a52b3118f9bda4fa4d803d0b5f6d3978de804ee319acfded83b512ecda47da29250ff17f82fbcb64427a98dada72f1aec8ce27720db13b8e4a1e023e2e338a6b5f59fbdb143ef44e0bef2f7b463827988fcec6cd05afacfd3d5bf3e18cc6912e6ffa42c32e11e72723ea25d10ae1f5b3b2d53c6a09199176ac14c6d84f708b799be5e31a7b99115e36d8ad9f78fbcf6f6b73d0e01e71120882434f4f7a21edce54b66e1670e59ac85f4f56fcd911be9e1ff146bb50c4907c1f53dc8bb0f3f0f50e048f83e06c83cac884f72cb8cc824a1d1582b7bd09e1d10e4383dbf46440c5036c1af83e2710b9219918c1ba8380c78625ac1863cb2e6de2ddc37419b5835cec4d49eee1332e44d33248626f83729bb4392c3137bdbe28621c9491fba6392b1b6c14e33460b87d96a9e399387260d305d5a60994eeca1f22a1ea0eedbcb66870c77b5b9250c9e0d65ca094fa708b7cbc35e0998e8442f66662267861a72a64fef8384c89b4fa2798466232393a7d53dc5e3658ad7d437c3d3c188c143eb41e1fc8a8f064d550fad0786a23026aa3bde3cc88df492e9c083b46462e31bb423b11a287f7988d126e090cf065ebe1ef0bb85446b39932d59108c5453895d412f405c62d9387a4ba5bb2351632a1931d2d99e80c88636bc7e0ba6ec4cf32c5910c6d658c1777b5bbae13704db544ba0c3e241c40dbc4387151b506d919832c90e0a09e116f3f837c1a
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0x5b31c9c96672adefefc5e1e19c2193831972cb0de7a8c8967c228f28e7490aa2c27828251a22323cc88edc6a24625d70fd4a84babaaf1138b7c1be166f891a04b670246fdbd55e85c81c7c8d25b659771438547734fa93b046246959712d937af4f50c2e4034fbde6f5704dc4c6185b1ad6c8dc1d239518dd3b6b0618e2e437c0b2ee09a3178369ee58317691a8a0964992d873a23f11dd2628f4a09e0df0ad3895e85c816d86386ec0d69ca9e434a5e156f6b8a109e2ed16d9465498e246f95e42daa64612d965cb26a3b11ca0c44b6792a130db61c12edd29563c472af41c7e8edbcbe15220c4684b646a13ff7c5c26dddf0b2eaa39250492db845bf4e0bf06a0f88722390771645bcc4f017d8bdcf6c4fa97e93dc89583e21c84ba89650fef2d9d64ba1b4984cbffc19a3b46f19aaf352fd12eb837bda6e24cc149b07e4f1c379644b521d822e93791d26758da4974b3f30997acc265ffa3b3c7d8f9c1bdeff0677b5bde3b59d71bc4dc44f017da0f88724f017d9c0038a454708b7985ee39917fd3dc46e4f022a0bf4f35391a6790e41b65b197bc72107caed52d12044e86719e90e47c2ce296eeb84d73c700708b7b5bac3a6a8246d238a1d12e316a9360994278d90045621a8724deb1bc62788b0f6e9ea263bc1abe9c352ffdd2912e78325d705f753bb02d00c288d6c97ded71113c646b1be22e9b51c5445d0e3992e5ff263887d0d44fb865a947844e046fd711192e38a2fff143798e32aef484d3d50c483e41fa1bcb225a94ca0eec5ff508706e145096909ef8a406ce37a012e8bffbda26c897443cb725b192e96a5c17e266f7b87a6132ff8da51368955821c9d3eac8a719b38debcdeddfaad4d6568ba4570994748a1039c89652123ac28513be97cccce28f16f84dbcba4c287d1528c15b1ad4f859c1767593ed7184c745d22ba16ea2e671a8253cc5f60d5ad5142087283e41c07585f69912429718b6467188d16e4b22e266f337ad0b7285229ce5466c12ca89c760ce35b26eeb84c8c52ff289ce944c745d22bb8a8b410bb0c34382db03761ce5b8f73c91497e8bed73a62b3c083d08a7ddd36c0e73be2e16706f85c89b441b73cbce5c111ba8610e07274fab22b7bfbf55a9acad964b5b3c1acb8450a094fa12e99149ea12e979e126b5b
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_30 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,99,111,135,138,153,160,173,191,194,206,210,212,293,348] 0x477762feee5fdda7fbfcf7f7cfeee7dfdcbbffb77ffdffeddfff97bfbbf77f3eefd9dfdd7bbb177fe0ffed0,snapshot [0,138,153,160,173,191,194,212,293,348] 0x477760feec5ddd87bbb87776cfeee7ddd83bfbb77ffdffed9fdd8fbfb9f77e2eeed1dfd83bbb1777e0eeec0,snapshot [0,138,160,173,191,194,212,293,348] 0x477760feec1ddd87bbb87776cfeee5ddd83bfb977ffdffedbfdd87bfb9777e2eeed1dfd83bbb1777e0eeec0,snapshot [0,138,160,173,191,194,348] 0x477760feec1ddd83bbb877764feec1ddd93bbb177ffdffed9fdd83bfb1777e2eeed1dfd83bbb177760eeec0,snapshot [0,160,173,191,194,348] 0x477760feec1ddd83bbb877760eeec1ddd83bbb177ffdffed9dddc3bfb077762eeed1ddd83bbb177760eeec0,snapshot [0,160,173,194,348] 0x477760feec1ddd83bbb877760eeec1ddd83bbb1f7ffdffec1ddd83bfb077762eeed1ddd83bbb177760eeec0,snapshot [0,160,173,348] 0x477760feec1ddd83bbb077760eeec1ddd83bbb577ffdffec1ddd83bbb077760eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,122,149,156,175,179,192,198,263,348] 0x877770eefc1ddd83bbf477770fffc1dff83ffbcf7f77fffeddfda7bbb877f79efec5dffe3bbf07f760eeee4,snapshot [0,92,149,156,175,179,192,198,263,348] 0x877770eefc1ddd83bbb477770effc1dff83ffbcf7f77fffcddfda7bbf877779eeec5ddd83bbf07f760eeee4,snapshot [0,92,149,156,175,179,192,263,348] 0x877760eefc1ddd83bbb477770eefc1dfd83fff4f7f77fffcdddda7bbb877761eeec5ddd83bbf07f760eeee4,snapshot [0,156,175,192,348] 0x77760eefc1ddd83bbb477770eeec1ddd83bbb477f77fffc9fdda7bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,348] 0x77760eefc1ddd83bbb077770eeec1ddd83bbb077f7dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,84,98,136,149,160,173,191,198,212,244,269,270,278,348] 0xd7f774fefe1dfddfbbf977769eefe5dfdc7ffb577ffdffecdddfcfbff777f78eeef3ddd93ffb477769eefec,snapshot [0,98,149,160,173,191,198,212,348] 0x477764feec1ddd83bbb077769fefe1dddc3bbb577ffdffecddddc7bbf177f78eeed1ddd83bbb077768eeee0,snapshot [0,98,160,173,191,198,212,348] 0x477764feec1ddd83bbb077769eefe1ddd83bbb577ffdffecdfdd87bbf177768eeed1ddd83bbb077768eeee0,snapshot [0,160,173,191,198,212,348] 0x477760feec1ddd83bbb077768eefe1ddd83bbb577ffdffec9ddd87bbf17776ceeed1ddd83bbb077760eeec0,snapshot [0,160,173,198,212,348] 0x477760feec1ddd83bbb077768eefc1ddd83bbb5f7ffdffec1ddd87bbf077768eeed1ddd83bbb077760eeec0,snapshot [0,160,173,198,348] 0x477760feec1ddd83bbb077760eefc1ddd93bbb577ffdffec1ddd83bbf077768eeed1ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffc1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xb9e4cf2194cb07c9a7809429c4e133713898db02f731d785dbed9903c59bb4cb0502a76e42a4850e4a13c8d121523e6f1f7961d1783369d96084022fef3f7c031e0ea875139af253a0c74a38bc26df96ee9ed85ee1d09cdd3b674d3952640942dc427728158dab222f72840466737589a76d3635da2341bb909e8494f71cc89426da391dcf37bfbcbded1cdd1044a1502a76f845bed7861c8cbbe5a339512851045eedf046fdea6c65585a76d3889950ea0749e0424311f9cdc3a973ce266f2d0e046bb9e07503a49c42376eb0e2844c4d8978d8c69c4deb6fcb799c17e160d71ed878327408c873223b27ba81786ab795a0929c9428944443d993dc37750d9d14e6cc4b3d49c4997a8705d937096a9be04f1ad337b4618a4b91b93e8b3f6fea6c46645e339b178ce54f255d957b1944c75df070fd89674a4f727814368823956f1f8584a15029edcec69db8621e903aa3321903d996a9c2630c470d3789cd3928ccb858cbd4416f9783cb54233c1f20e0b4432f1928768b4c234b8326485b225392913c7be09b04ca1699bdadda186237ef6c7a59290a1c7a9df89cd93625e34331ca8c941d40e9c85490a8724e6ef6996264a18f6f3f7cae0c0e48c503a24853953c3c36cf352da9c20b927b7a52eeeae77bcfdf070b37c41ad5971c7dbccdaa25b5cce0c95f8ddd37a9c4cf4f25b28251a1c2230c287d4128d025b327d412233e0da7d463c4692db13cc72a237119d7a13ea31edd86f2ebec24326da35163dbdae15287c96c9c0234918d9081cd0e00c78639bb063693b4382b1958323510e3bdae1facb8f6e1d31980c78720b902db0c7160c86662786d932a44c2d56f337b5c50e0f70b37e820b1c788c4ebe74b453929c94289444421ca0f90705a222096994a118488c03801be4ed977d39acbd441128460a1c00df1d2d3c6b5b25d33acbce5e350df0af7c3bf17a20cc863ccbd631a208943bcbe266ed0c30dfb0f0179cbc69e04e211b86648834eda735e3cc4b4352bb8bb4b0b3956ee37c01e00e006f866472adfaeed094360a2efb18ce4a33265ea20b7cbc2ce0f3831bb4b545a61861e886f92349c9ce8288363c27d4e227272f3efd49664a75060dfcc4a2313b9dd57837c44b9e0744c94dda392929c90a4a464436c53d4db1ded179cbc7477
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,130,134,149,155,156,175,192,210,244,348] 0x7f760eefc1dddc7bfbd77774eeec3dddc3bbfc7fff5fffe5dfdebbffc7f771efec5ddf87ffb077770feec4,snapshot [0,134,149,155,156,175,192,244,348] 0x7f760eefc1ddd83bbb577774eeec3dddc3bbbc77ff5fffe5dfdebfbfc77761eeec5ddd83fbb077770eeec4,snapshot [0,149,155,156,175,192,244,348] 0x7f760eefc1ddd83bbb477770eeec3dddc3bbbc77ff5fffe5dddafbbf477761eeec5ddd83fbb077760eeec4,snapshot [0,156,175,192,348] 0x77760eefc1ddd83bbb477770eeec1ddd83bbb477f75fffc9ddda3bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,348] 0x77760eefc1ddd83bbb077770eeec1ddd83bbb077f7dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c2 : ℕ := 0x84911b88d708f25aa75d3771f47c6324e11e309df8e24379bc1eded12377c5bde3b59d71c00de25800c43128c9784917f960046e19587916e43a8e0f6ef1719bde45b4278c561e44f98dbd39e36f39c0dec43c59f7876fc779b1e58e5a1e43c873299d9324e701e44eb8c2460b08f37106da8ea2f98dd1c308d41e08300c437bdba5de3efc779bc2d63b88789928a844b37137c4dc430121996111e58e5efa7898898baa9cf47dc3a433422f1bc4e32500a6e4e201d10e6acc4b92732391cd4839a5c9de1f1313ae1d10e6c1f8b6a1c5ded1cc8e46e006f122b97188bcde90c505e507c673980a12d06679a6f0df2889043321103a27237ca225b774e006f16f4b8a5bf1df0702db601e023b22410e51ba2d5472d31a7321b7966c3751ba22606db78e98dde6ac237989f3263c24992f34c18a4c8940fbde84f312d06071f22a8be8dfeaf8de9313d3ae71f83236a96105fa0f207153625a24184189b6106445d1e1540e57c1d12dc8bfdc487026f3372dbb05bd168a0bdbe2dde12351185f66d811d912087278326a90602ea0e9ac69118db039c97e88991c04d5275ce288a310f5cf14571cbddcee4f7b4b08de611545f46ff4371bfc8a1064dde2c237a4db04371ce58acde68382c23845be9e176fcc6b1c07dfa21ca0f907066c2e3098e20b45d5828eb8a0939b082e6409db862123c666a2f63b979c416670636a8b139cb8c65e9c4839a9ce5c6123db625e34e75d577e3c57e09ef8387c8968e9278e38b0c43a6ae316a81cd0e4e240b5c9e3293c718e3e1e60e06f6b79ec8963bbe4f74a75c3a6b7b5b9ef258623225901bf2e26709b7686186f137115e29ee25091ea45019b1bb8c3464684f0cd96d7797bf17001dacbdcb0f4f012853884630d906f962ef354396fcf7adbac3a6a8b06669ee4e232c0ee0a1aa55a2416be2564f7474a1a70a3242978d0e071278fa1c93dc77038921c3779bba6e78c783aa9c44396fa779ecd827027ba3a5bcb441123de8c872df9f0988e41d343827b88e48702359dc1ecdc2b4ed875536307f43811ac9121d40e9066cde2a1b5af91bb759bcb2f1b12d38848f4356f816ae5e34e23cd77adbccdf9082db9e7412428cce3a51c53a6a2410e41e80f3a7119b0cb03a69ca9e165ee4e21285bc476b0e291e88dc5da
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,134,138,156,175,179,192,244,263,348] 0x877760eefe1ddd83fbb577774eefc1ffdd3bfb4f7f77fffc9dfdb3fbf8f7763eefc5dfd83bff077770eeee4,snapshot [0,92,134,138,156,175,179,192,263,348] 0x877760eefc1ddd83bbb577774fefc1dfd93bfb4f7f77fffc9dfdb3fbb8f7763eefc5dfd83bff077760eeee4,snapshot [0,92,134,156,175,179,192,263,348] 0x877760eefc1ddd83bbb577774eefc1dfd83bfb4f7f77fffc9dfde3bbb877761eeec5ddd83bff077760eeee4,snapshot [0,134,156,175,192,348] 0x77760eefc1ddd83bbb577774eeec1ddd83bbb4f7ff7fffc9dfda3bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,175,192,348] 0x77760eefc1ddd83bbb477770eeec1ddd83bbb477f75fffc9ddda7bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,348] 0x77760eefc1ddd83bbb077770eeec1ddd83bbb077f7dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c3 : ℕ := 0x1da574b85dc4cdf132a991e9d70f3079068674c1849c8d6629c84dd1ce28ea1b663ba2a8c0bbe2df2a81c76863e264b2bf7e28ceb9d1814686f5b8326fc6380b008e06ec385c9cf18c47020e0c80662ae33881bcfc480bc98c507e5912d491302571d80df1c20dfcc4c0c626a52014f9eec3855bf24f98d0ce5ccc16579918c7cb721da70ab8b7bda4671918c7c799717384145c5feb97adcb83cb52e1f4d483cc1cd83f16b913045f16816885cc1e54379bff72cc62ae889e0a3af6d13f31dc3cdbcfded16a9912a2bdf970a9912e104e82c21131be2e20711381621e8e93d1ce7a6644670928ede3a81d22e3119d0cc1d62e3385c76f799a2f0cd03ace20f12213c34378b3cf07602375bb22a9c44a06503f0a990134c3d2388940f092df69d30e7b7340db3195efc1e57a3c749374738c4826ecb1c31818a4cc1e66f076579c5c9b334c22dccc379dbbfdf6bdae41eb5159ca81cc2bc5be0f1ea0f2cb3912bdcbd40e74c39ef0d56561e6644b1dce7a738e20c1b5644c80632bdf9e8ef625bb3810edef338e932bd40f34c3b7984446e1c55a923eabbc2573d48ec3854f6be16f04f7db72f5a9281c9b239130af16cb7a32b4fcb225901c415bb19b1edaa07e1aefc7899c175a922a9912c475b90799e42cc1657991844989a0f28ed38544c9e2def69178f0d3320e90bfcb6a5a922616e43b41d85cbe1245fe6da2c0240275c7a3add83cb5dadd870a971845f0e105a837e2f638f96131212138e91dc9edab762ff4768dfe6eb83e0725e8e4d91b78dacee44cde28707b77fc4ce3517f9c1cb8ce246f6b8801c926391b87222281d8285140c879193bd5cc4f1e54f18c9cc4e4c711471b84669ea118704f8a2cc1116131f8327cf528a38d4827bc3cca86120c4ef12cace49def6de2df0d4ed675ce113d986ee47e9a658221990905c62dc917478538f97fa1248bae114d307695d2df171320e0b089a64cc16e44cd263a2e8f0a5fe4850e8971858e59170aa0c48ba1d2708b8dc4560dd110589648d17520d0e641badca6ea77c5bb0e1770177bd06018826348dcb1e58317683b81c00dd1cc8bf42e4378968cb3e3058e0ef366a41dc0c66f0d8cdbd69916e59b893609a9278c8dc7323c2a2e933c1c94cf070b7acb52dd81234af02ea17307260c0db4
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c4 : ℕ := 0xde97078c9909044852ae8fc8aedf932a991f06c2d5169916c8984482712bbcb266d3313d8c48b644c2678e2e5f644b16f77c1bd6ddd711095e99e45517b8ed64d583027e4993c4c790ef68bf4b000e8a73de42a2b3096fc912c8903b597e9c00de29a92d9ae5fc1edf96f483326ff626b11d918b0844870b8ede5fa83036a90c4b086d826f4bdcf21dd8707a64905e5c62c2115cde2df16f3382f1ca6d2b1998c44416259d80e98c62464b24c71e39d18fb22abafc51e0bb914ede31423d91c8882c4b4e7b18b883bf12350770e468e7464b23d8c5c194e2471d1789e34649dac3a248d46487477e4b06647b188722b513b7a9154289cf7a9a1248ac31d598acad4109cfde3b7d60c01d238b8c7f7e3c51e0b96d0dd84540e0870139c723de791a4b404412f913ed1f5890909c74a394b515a0b23c8e41b639c6f3dbeb746500ac1991ec62e0cf16db885a645b1bb5610c4723f6f3379bbe5e136fb51505fa4551c9490a5f62f722a91181ba5a0a7b912dbe0df13c38bf49c4ded6f3ce9ade26e222aa634c6659127b93885f64cb877137a88444b6260ed674de1117b932e47c4faac793ebbd68e4c6f0bf4896264b7a59269ee0f3271383ce003a6bc851788b63b5b8011508962fd1c4163cb08831311d3ebc264482c2189ef214f7271383dc4cc4836920f887244b71037dbbdadd64700dd64554cb97e8bec76b3a6b801bc5bd24d106d906044c790ac896105fa454224145c8a93de1e649bb0c423b21c93ea9ee7842174e4a5f64e21c950bbbda5841ce48ed31e62591316009c44392c68bec5ee6d807943363180e0a6c5b61be2dda6f3e8eb4769922c21388872df6f0e669d32484f6f9784c6ff4e71ce58ac19937fdce115d090626a6e433448dde3f02e0e1090e162c237a5c2ee029d8091a9ea9b04d4a375bb0246f065192c8f63112bc940b8c45b484d37472e27df0b8748f214eba1008bf0925b92d4b8991d23c2a8237e462b1b79336188a5851733047603a4e151e90c56525500a7cce7bc48657a3389d822c315a96145d72fe209495719c40df8a81d3e61c537fadc88dc45f84f28b945645f1da0e92bb4aea22f8ed3899c2a6f422326603b4aef1bfe3b5bcd4dc920464e450c480e8b7adc139921639154b8c45d133591289863b9335155bce
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trace_69950_31 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let full : ℕ := (1 <<< 349) - 1
    let plant (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
      (v.1 ||| bit (348-i), v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let paint (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((plant s.1.1 x,s.1.2 ||| bit x),(s.2 ||| exclude s.1.1 x) &&& full)
    let forbid (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) := (s.1,s.2 ||| bit x)
    let initial (b : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      [((plant (plant (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
    let forceRow (s : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        let poss := row ^^^ (row &&& s.2)
        if poss=0 then tail
        else if poss=bit (Nat.log2 poss) then paint s (Nat.log2 poss) :: tail
        else s::tail
      else s::tail
    let step (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token : ℕ) : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) :=
      match stack with
      | [] => []
      | s::tail =>
        if token<7000 then forceRow s tail (token%349) (token/349)
        else paint s (token-7000) :: forbid s (token-7000) :: tail
    let run (n code : ℕ) (stack : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) :=
      Nat.rec (motive := fun _ => ℕ → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
        (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
    let snapshot (rs : List ℕ) (b : ℕ) : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) :=
      ((rs.foldl plant (0,0,0,0),rs.foldl (fun v i => v ||| bit i) 0),b)
    let entry : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,122,149,156,175,179,192,198,263,348] 0x877770eefc1ddd83bbf477770fffc1dff83ffbcf7f77fffeddfda7bbb877f79efec5dffe3bbf07f760eeee4,snapshot [0,92,149,156,175,179,192,198,263,348] 0x877770eefc1ddd83bbb477770effc1dff83ffbcf7f77fffcddfda7bbf877779eeec5ddd83bbf07f760eeee4,snapshot [0,92,149,156,175,179,192,263,348] 0x877760eefc1ddd83bbb477770eefc1dfd83fff4f7f77fffcdddda7bbb877761eeec5ddd83bbf07f760eeee4,snapshot [0,156,175,192,348] 0x77760eefc1ddd83bbb477770eeec1ddd83bbb477f77fffc9fdda7bbb077761eeec5ddd83bbb077760eeec4,snapshot [0,156,348] 0x77760eefc1ddd83bbb077770eeec1ddd83bbb077f7dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0]
    let finish : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := []
    ∀ P : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) → Prop, P entry → (∀ n c s, P s → P (run n c s)) → P finish := by
  intro bit full plant exclude paint forbid initial forceRow step run snapshot entry finish P root keep
  let s0 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := entry
  have h0 : P s0 := root
  let s1 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,92,97,118,122,130,136,156,173,187,192,214,348] 0x4777e0eefc5ddd8bfbb4777f3fefe1ddd8fbfb677f7dfffefdddefbfb17fffdefed5fdfeffbf077766eeec4,snapshot [0,118,122,130,136,156,173,187,192,214,348] 0x477760eefc5ddd83bbb4777f1fefe1ddd8fbfb677f7dfffedddde7bfb177ffdffed5fdfafbbf077764eeec0,snapshot [0,122,156,173,187,192,214,348] 0x477760eefc5ddd83bbb4777f0fefc1ddd8bbfb277f7dfffe5ddd97bbb177f65efed5ddda3bbb077760eeec0,snapshot [0,156,173,187,192,214,348] 0x477760eefc1ddd83bbb4777f0eefc1ddd8bbfb277f7dfffc5ddd87bbf177f65eeed5ddd83bbb077760eeec0,snapshot [0,156,173,187,192,348] 0x477760eefc1ddd83bbb477770eeec1dddcbbfb277f7dfffc5ddd83bbb077761eeec5ddd83bbb077760eeec0,snapshot [0,156,173,192,348] 0x477760eefc1ddd83bbb477770eeec1ddd8bbfb27ff7dfffc5ddd83bbb077761eeec5ddd83bbb077760eeec0,snapshot [0,156,173,348] 0x477760eefc1ddd83bbb077770eeec1ddd83bbb177f7dfffc1ddd83bbb077760eeec5ddd83bbb077760eeec0,snapshot [0,348] 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077f75fffd1ddd83bbb077760eeec1ddd83bbb077760eeec0]
  let c1 : ℕ := 0xdd6ed0e02c763ac11ad3bef31ddfef837a4b8c515a80511936298e3198e7270c4fab1b564423f0ce1ce5e811c0ded6f39ecc70c4fa97d9118cb5e262c237987084462824f6e50e3ca89a44c3c2a675b2d47482ee22b26f1644a0944612438a10923b9241ac150cc5c60e937b5bdee17704d9ce4a25a9d215926c8a0ea86e8e9a86e4e72c2379872a2516f946d237b39508a290ac9363c41c0b9247e4389d751743ac1d119a23888963360edb899c3ee16a8414128ef45d52fc92076b3ae27a8a1c490662131d6ce8a3460f0d787b07c1d80e919188bae173230ed68905846fa78554bf1d81f46eab1de5082827835c136ea1bf8df31c783246f03465390cd8b90761bb4dde1241e6a6461d60b910e5755ded128a3bc4853c1b2c93ea7393953db0f3278344b27d53dc6db0dd2db91511de44b70f937ac7c429acc4865476ddd97af873bedbaa8eb1c90e046259e0c761c4cdef6fd5420a0957c0c9c7601c99b022596ec76b3ae380048824a276286d6ce74d1d41270920a1b2f1931cf07bf5def70f5962b79579163a0f8c8c45d70bb855c1be115215926c8a84f277d1824cd50427cde80f3524e1240bf49bc59fa75ce73be9e156f9690a4eca3b26d59629e6c4852168ec73912528420fade9587914065e2df24e1ce4e191be248067dbc5bed246ef7b78ec4b220ef8b7adc1b99c1ce498e8ae45422608f61d21989241e6bbda843a75e3b4f0e392efa56e4b6a38def80e727260db17d9e96f40df6f099c0822165928b9402b8c45e3cd0bfe5c12de8c9ce088aa44c1241655be03ae8886c14f4079aef6b8983b01d64d323e0f3545d70bb7bdc3f7818cc493888c39c9c95bc4dc459fa6eced675c44c12377bd4763300e91402ce31d822e9150224263ad7d182c937a28f3879075de1ff099936dde24818ad927c2ce2622e8494613263f08b83dbbae0cf0603f6e006f122f116d1d25042e3115ce0e334193033309046770b37e52136d2b13520c9b92468d0cdfec47437ac646870644574242381bcf58470ba3e25c70e0a88ee5d2138e2a80515cb8ce201250922de26e2180920c21e3b91d8164d1de5c627d77adc2e45717e8ee44c91b7a2d91548a844b313d60c88c85328211208b6790a7b9154db0e266f3a3de3b66e22240c99be0e16424115ce00
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := [snapshot [0,69,92,136,154,157,175,192,194,233,240,244,320,348] 0x1777e4eeff3ddd97fbfc777f9eefcdddff3fbba77f77fffd9dffc3bbf7f7763eeef7ddd83bbf1f77e0eeec4,snapshot [0,92,136,154,157,175,192,194,244,320,348] 0x777e0eeed1ddd83fbbc77779eefeddddf3fbb277f77fffd1dfd83bbf5f7763eeed7ddd83bbf1777e0eeec4]
  let c2 : ℕ := 0x649b229e664917893e537cbc415aa22ea18907c4f5126112c9d739e9ce13a18921122258e7a73844b163086a4580e68cac90a9ea500bcd1682b190cdefb77c5bc738b8c9de66f47242b79839af123b7bd1f7c3bf1e22233890b31c26abd1d456a0124c11d8b6c89022c0737774f074eb9cf4e714ab119dcbde8fbf1e26128140e8ce2429dbce7bc1be1617703f61f91ab0d1a0f106c4372d0164c9c42d522310e4b505a44d8a638a2b86008d04167a95082824ee46374f7271096c39d32a882d1a2b1742e87496721dc28508c87329f55b3ef3f826a2c11a082cf53c5be0defc96dc26927ba7d7854c523de9c99119498e1ff133891bb063c12d04164451880c71e80a014ebb7f096c4b718e2339bbc44523388fc8b08ce6268b988ce5a223b11ab751c4cded6fc4ee23140d792dd9268fa46862438a50a550492893cd890e0dade16ee51331d27b9388dac6369c8c639bf39a928ac96ea2d5b7082f8444b699c13c2eaa9c0393234533cf4751619b1420e0ea5492dc90a4b410591f036c3050e8b1b53d4c4bde796e5381c13df138398da7bda4c70ff899c1be246f80c283584549ce49bb0c444821c93ea9ee8f28dbd3888728f28dbc6601dc38b8670b8e1e643c86eb7b5c2ddda0da4f488d17a03cd5bbc4456ea06e836d1bc787312c883476ddddcf13cdc1be1ca8b847e3a227fbc8571947d26cbd7a3e888c38bc7008dc1bf0dd3810f0658e1da418b777bda4f31d75e9688c79aef2f899bde25b92ac3aa1d424847020e0b084f197d83ca48544b08858a6b8c22f9bff7bd07063b6ec11548986da0878e929cee0f3d1d8eca099b04d48bdc5da6368c613be8726368747775be283f419a0c8dacdeb51f5bd10a245e2d4b7bdbb0df022ab79909e4f71dace9ae006f1284171866832670b09ab755e0d22f116d3228381dace9ae006e222b97189bb2daa85038276b3a697e9c00de250498f875022410f4249412771e13313cb6831448e582b85476b0e287053af8908eb4726be8e32e1eef7b889c40ded275cb6c89084f313437f3244efef8a1882e638fa6ed89a7d15912e31c448fae165829e8f1c9220b12ce2247662686fd897bcfdf132313ae890df6ef5911848d4ebb231610890e1521ca1210706269bfd8ec48ddeb6ed1610f3117d06c9e121bf
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : (List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) := finish
  let c3 : ℕ := 0x76f26e22ecb7a49124c4ca038bbf1
  have e3 : run 9 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 9 c3 s2 h2)
  exact h3

private theorem board_69950 {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → (69950 : ℕ).testBit (x%19)=true) : False := by
  apply certificate_sound no3 hit19 first last 69950 support 0x77760eeec1ddd83bbb077760eeec1ddd83bbb077764eeec1ddd83bbb077760eeec1ddd83bbb077760eeec0 (by decide +kernel)
  intro bit full plant exclude paint forbid initial forceRow step run snapshot P h0 keep
  have h1 := trace_69950_1 P h0 keep
  have h2 := trace_69950_2 P h1 keep
  have h3 := trace_69950_3 P h2 keep
  have h4 := trace_69950_4 P h3 keep
  have h5 := trace_69950_5 P h4 keep
  have h6 := trace_69950_6 P h5 keep
  have h7 := trace_69950_7 P h6 keep
  have h8 := trace_69950_8 P h7 keep
  have h9 := trace_69950_9 P h8 keep
  have h10 := trace_69950_10 P h9 keep
  have h11 := trace_69950_11 P h10 keep
  have h12 := trace_69950_12 P h11 keep
  have h13 := trace_69950_13 P h12 keep
  have h14 := trace_69950_14 P h13 keep
  have h15 := trace_69950_15 P h14 keep
  have h16 := trace_69950_16 P h15 keep
  have h17 := trace_69950_17 P h16 keep
  have h18 := trace_69950_18 P h17 keep
  have h19 := trace_69950_19 P h18 keep
  have h20 := trace_69950_20 P h19 keep
  have h21 := trace_69950_21 P h20 keep
  have h22 := trace_69950_22 P h21 keep
  have h23 := trace_69950_23 P h22 keep
  have h24 := trace_69950_24 P h23 keep
  have h25 := trace_69950_25 P h24 keep
  have h26 := trace_69950_26 P h25 keep
  have h27 := trace_69950_27 P h26 keep
  have h28 := trace_69950_28 P h27 keep
  have h29 := trace_69950_29 P h28 keep
  have h30 := trace_69950_30 P h29 keep
  have h31 := trace_69950_31 P h30 keep
  exact h31
private theorem remaining_boards (leftBoard : H3) (rightBoard : H4) :
  ∀ m ∈ ([1342,12350,25662,131390,52286] : List ℕ), ∀ w : ℕ → Bool,
    w 0=true → w 348=true →
    (∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true) →
    (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ t : Fin 19, w (a+t.val*d)=true) → False := by
  intro m hm w first last support no3 hit19
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact leftBoard 1342 (by decide) w first last support no3 hit19
  · exact leftBoard 12350 (by decide) w first last support no3 hit19
  · exact leftBoard 25662 (by decide) w first last support no3 hit19
  · exact leftBoard 131390 (by decide) w first last support no3 hit19
  · exact rightBoard w first last support no3 hit19

private theorem some_progression (one : H1) (two : H2) (three : H3) (four : H4)
    (certified : ∀ (w : ℕ → Bool),
      (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
      (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true) →
      w 0=true → w 348=true → ∀ m : ℕ,
      (∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true) →
      (m ∈ ([69950] : List ℕ)) → False)
    (r : Fin 349 → Bool) :
    ∃ (b : Bool) (a d : ℕ), 0<d ∧ a+(if b then 2 else 18)*d<349 ∧
      ∀ t ≤ (if b then 2 else 18), r (Fin.ofNat 349 (a+t*d))=b := by
  let w (x : ℕ) := r (Fin.ofNat 349 x)
  by_contra absent
  have no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true) := by
    intro a d hd bound ⟨ha,hb,hc⟩
    apply absent
    refine ⟨true,a,d,hd,bound,?_⟩
    intro i hi
    change i≤2 at hi
    interval_cases i
    · simpa [w] using ha
    · simpa [w] using hb
    · simpa [w] using hc
  have hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true := by
    intro a d hd bound
    by_contra noneRed
    apply absent
    refine ⟨false,a,d,hd,bound,?_⟩
    intro t ht
    change t≤18 at ht
    change w (a+t*d)=false
    cases eq : w (a+t*d) with
    | false => rfl
    | true => exact (noneRed ⟨⟨t,by omega⟩,eq⟩).elim
  obtain ⟨v,j,v3,v19,first,last,support⟩ := six_boards no3 hit19 (by
    intro u u3 u19
    exact ⟨one u u3 u19,two u u3 u19⟩)
  let m := ([69950,1342,12350,25662,52286,131390] : List ℕ).getD j.val 0
  have split : m ∈ ([69950] : List ℕ) ∨ m ∈ ([1342,12350,25662,131390,52286] : List ℕ) := by
    fin_cases j <;> decide
  rcases split with finished|remaining
  · exact certified v v3 v19 first last m support finished
  · exact remaining_boards three four m remaining v first last support v3 v19

theorem main : H1 → H2 → H3 → H4 → type_of% @Green14.W_3_19 := by
  intro h₁ h₂ h₃ h₄
  have upper : 349 ∈ mixedMonoAPGuaranteeSet 3 19 := by
    intro c
    let r (i : Fin 349) := decide (c ⟨i.val + 1, by constructor <;> omega⟩ = 0)
    obtain ⟨b, a, d, hd, he, hm⟩ := some_progression h₁ h₂ h₃ h₄ (by
      intro word no3 hit19 zero endRed mask covered choices
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
      rcases choices with rfl
      · exact board_69950 no3 hit19 zero endRed covered) r
    cases b
    · right
      apply progression_at (a := a) hd c 1
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 18 by omega)
        simp only [Bool.false_eq_true, if_false] at he
        omega
      · intro i hi
        have hh := hm i.val (by change i.val ≤ 18; omega)
        have hx : Fin.ofNat 349 (a + i.val * d) = ⟨a + i.val * d, hi⟩ := Fin.ext (idx_val _ hi)
        rw [hx] at hh
        dsimp only [r] at hh
        have hv : c ⟨a + i.val * d + 1, by constructor <;> omega⟩ ≠ 0 := of_decide_eq_false hh
        exact (show ∀ x : Fin 2, x ≠ 0 → x = 1 by decide) _ hv
    · left
      apply progression_at (a := a) hd c 0
      · intro i
        have := Nat.mul_le_mul_right d (show i.val ≤ 2 by omega)
        simp only [if_true] at he
        omega
      · intro i hi
        have hh := hm i.val (by change i.val ≤ 2; omega)
        have hx : Fin.ofNat 349 (a + i.val * d) = ⟨a + i.val * d, hi⟩ := Fin.ext (idx_val _ hi)
        rw [hx] at hh
        dsimp only [r] at hh
        exact of_decide_eq_true hh
  exact le_antisymm (Nat.sInf_le upper)
    (W_ge_succ_of_not_mem 3 19 348 ⟨349, upper⟩ lower_witness)

end OMA.R_Green14_W_3_19_R3
