import FormalConjectures.GreensOpenProblems.«14»
import Mathlib

/-!
# Four oriented length-348 windows for the mixed van der Waerden number W(3,19)

Desk note 362732 identified three candidate restrictions on the occupied residues
of an avoiding 348-word. They are H1–H3 below. Applied to both end windows and
their reversals, these hypotheses restrict the red interior of a 349-word to
nine supports, of which six are distinct up to reflection.

The physical boards for masks 574, 1342, 12350 and 131390 are refuted here.
The only other boards are 25662 and 52286 (H4). The general replay theorem
branches on the first red site of a specified 19-term progression and excludes
sites completing a red triple. Available sites are enumerated by their lowest set bits. Four integer masks store reflected, doubled and halved red coordinates, so the forbidden sites created by a new red site are computed with shifts. Each certificate supplies just the progressions
and periodic intermediate stacks. There are 52,973 progression choices across
the four boards. Each independently checked fragment has at most 2,048 choices.
Lean checks every transition on the original
coordinates. Desk note 446143 had previously verified the 574 board with a
larger encoding. The lower witness and the order and progression lemmas below
are from the merged Green14.W_3_19.R1 (PR 2262), including its explicit
Ahmed–Kullmann–Snevily 348-site colouring.
-/

-- uses note #446143
open Set Green14
open scoped Classical

namespace OMA.R_Green14_W_3_19_R2

/-- Residue 6 is absent in each length-348 word that avoids both progressions. -/
def H1 : Prop :=
  ∀ w : ℕ → Bool,
    (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=6

/-- Occupied residue 8 is incompatible with each of the seven listed residues. -/
def H2 : Prop :=
  ∀ w : ℕ → Bool,
    (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    (∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=8) →
    ∀ k ∈ ([9,11,12,13,14,15,16] : List ℕ), ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=k

/-- Occupied residue 11 is incompatible with residues 9 and 13. -/
def H3 : Prop :=
  ∀ w : ℕ → Bool,
    (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    (∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=11) →
    ∀ k ∈ ([9,13] : List ℕ), ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=k

/-- The remaining two physical supports, with red endpoints and free interior sites. -/
def H4 : Prop :=
  ∀ m ∈ ([25662,52286] : List ℕ), ∀ w : ℕ → Bool,
    w 0=true → w 348=true →
    (∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true) →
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
    let bad (x y : ℕ) := (x=8 ∧ y ∈ ([9,11,12,13,14,15,16] : List ℕ)) ∨
      (x=11 ∧ y ∈ ([9,13] : List ℕ))
    let masks : List ℕ := [574,1342,12350,25662,38974,52286,65598,131390,163902]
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
      (([574,1342,12350,25662,38974,52286,65598,131390,163902] : List ℕ).getD k.val 0).testBit i.val = true := by
  decide +kernel

/-- The nine masks form six orbits under reversal of 0,…,348. -/
theorem mask_reflection :
    let all : List ℕ := [574,1342,12350,25662,38974,52286,65598,131390,163902]
    let reps : List ℕ := [574,1342,12350,25662,52286,131390]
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
        ¬ ((x=8 ∧ y∈([9,11,12,13,14,15,16] : List ℕ)) ∨
           (x=11 ∧ y∈([9,13] : List ℕ)))) :
    r 0=true ∧ r 348=true ∧
    (∀ k : Fin 6, 0<k.val → ∃ a : ℕ, 0<a ∧ a<348 ∧ r a=true ∧ a%19=k.val) ∧
    ∃ k : Fin 9, ∀ a : ℕ, 0<a → a<348 → r a=true →
      (([574,1342,12350,25662,38974,52286,65598,131390,163902] : List ℕ).getD k.val 0).testBit (a%19)=true := by
  let H (w : ℕ → Bool) (k : ℕ) := ∃ a : ℕ, a<348 ∧ w a=true ∧ a%19=k
  let bad (x y : ℕ) := (x=8 ∧ y ∈ ([9,11,12,13,14,15,16] : List ℕ)) ∨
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
        ¬ ((x=8 ∧ y∈([9,11,12,13,14,15,16] : List ℕ)) ∨
           (x=11 ∧ y∈([9,13] : List ℕ)))) :
    ∃ (w : ℕ → Bool) (j : Fin 6),
      (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) ∧
      (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true) ∧
      w 0=true ∧ w 348=true ∧ ∀ a : ℕ, 0<a → a<348 → w a=true →
        (([574,1342,12350,25662,52286,131390] : List ℕ).getD j.val 0).testBit (a%19)=true := by
  obtain ⟨first,last,_,k,cover⟩ := interior_mask_cover no3 hit19 rules
  obtain ⟨j,direct|reflected⟩ := mask_reflection k
  · exact ⟨r,j,no3,hit19,first,last,fun a ap al h => direct ▸ cover a ap al h⟩
  · have rev := reverse_window (M:=348) no3 hit19
    refine ⟨fun a => r (348-a),j,rev.1,rev.2,by simpa using last,by simpa using first,?_⟩
    intro a ap al h
    have red := cover (348-a) (by omega) (by omega) h
    let i : Fin 19 := ⟨(348-a)%19,Nat.mod_lt _ (by decide)⟩
    have eqn := reflected i
    change _ = (List.getD ([574,1342,12350,25662,52286,131390] : List ℕ) j.val 0).testBit ((25-((348-a)%19))%19) at eqn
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

/-- Soundness of replay for every sequence of suggested progressions. A red hit must occur in every selected 19-AP. Splitting by its first red site accounts for every possible colouring. -/
theorem certificate_sound {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true) (m : ℕ)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true)
    (initial : ℕ) (shape : ∀ k : Fin 349, initial.testBit k.val=true →
      k.val=174 ∨ (0<k.val ∧ k.val<348 ∧ m.testBit (k.val%19)=false))
    (certificate :
      let bit (x : ℕ) := Nat.shiftLeft 1 x
      let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
        (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
         if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
         if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
      let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
        let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
          ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
        raw ^^^ (raw &&& bit i)
      let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
        Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
          (fun poss z => if poss=0 then [] else [(v,z)])
          (fun _ rest poss z => if poss=0 then [] else
            let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
            let pt := bit i
            (plant v i,(z ||| exclude v i) &&& ((1 <<< 349)-1)) ::
              rest (poss ^^^ (poss &&& pt)) (z ||| pt))
          fuel choices b
      let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
        match stack with
        | [] => []
        | (v,b)::tail =>
          let a := code%349
          let d := code/349
          if 0<d ∧ a+18*d<349 then
            let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
            children v 19 (row ^^^ (row &&& b)) b ++ tail
          else (v,b)::tail
      let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
        Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
          (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
      ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop, P [(plant (plant (0,0,0,0) 0) 348,initial)] →
        (∀ n c s, P s → P (run n c s)) → P []) : False := by
  let red (x : ℕ) := x<349 ∧ w x=true
  have red3 : ∀ x d : ℕ, 0<d → ¬(red x ∧ red (x+d) ∧ red (x+2*d)) := by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  let bit (x : ℕ) := Nat.shiftLeft 1 x
  let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
    (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
     if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
     if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
  let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
    let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
      ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
    raw ^^^ (raw &&& bit i)
  let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
      (fun poss z => if poss=0 then [] else [(v,z)])
      (fun _ rest poss z => if poss=0 then [] else
        let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
        let pt := bit i
        (plant v i,(z ||| exclude v i) &&& ((1 <<< 349)-1)) ::
          rest (poss ^^^ (poss &&& pt)) (z ||| pt))
      fuel choices b
  let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    match stack with
    | [] => []
    | (v,b)::tail =>
      let a := code%349
      let d := code/349
      if 0<d ∧ a+18*d<349 then
        let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
        children v 19 (row ^^^ (row &&& b)) b ++ tail
      else (v,b)::tail
  let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
    Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
      (fun _ s => s) (fun _ next c s => next (c >>> 13) (step s (c%8192))) n code stack
  let blueOK (b : ℕ) := ∀ j : ℕ, b.testBit j=true → ¬red j
  let planes (v : ℕ × ℕ × ℕ × ℕ) :=
    (∀ t : ℕ, v.1.testBit t=true → t≤348 ∧ red (348-t)) ∧
    (∀ t : ℕ, v.2.1.testBit t=true → ∃ k, t=2*k ∧ red k) ∧
    (∀ t : ℕ, v.2.2.1.testBit t=true → red (2*t)) ∧
    (∀ t : ℕ, v.2.2.2.testBit t=true → red (2*t+1))
  let good (s : (ℕ × ℕ × ℕ × ℕ) × ℕ) := planes s.1 ∧ blueOK s.2
  let alive (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) := ∃ s ∈ stack, good s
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
  have branches (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) (h : good (v,b))
      (existsRed : ∃ j : ℕ, choices.testBit j=true ∧ red j) : alive (children v fuel choices b) := by
    induction fuel generalizing choices b with
    | zero =>
      have ne : choices≠0 := by rintro rfl; simp at existsRed
      exact ⟨(v,b),by simp [children,ne],h⟩
    | succ fuel ih =>
      obtain ⟨j,has,hj⟩ := existsRed
      have nz : choices≠0 := by rintro rfl; simp at has
      let i := Nat.log2 (choices &&& (choices ^^^ (choices-1)))
      by_cases take : red i
      · refine ⟨(plant v i,(b ||| exclude v i) &&& ((1 <<< 349)-1)),by simp [children,nz,i],planted v h.1 i take,?_⟩
        intro k hk
        rw [Nat.testBit_and,Bool.and_eq_true] at hk
        exact mergeOK h.2 (excluded v h.1 i take) k hk.1
      · have diff : i≠j := by rintro rfl; exact take hj
        have later : (choices ^^^ (choices &&& bit i)).testBit j=true := by
          change (choices ^^^ (choices &&& ((1:ℕ) <<< i))).testBit j=true
          simp only [Nat.testBit_xor,Nat.testBit_and,single_bit,decide_eq_false diff,has]; decide
        have hb' : blueOK (b ||| bit i) := mergeOK h.2 (by
          intro k hk
          change ((1:ℕ) <<< i).testBit k=true at hk
          rw [single_bit,decide_eq_true_eq] at hk
          exact hk ▸ take)
        obtain ⟨s,mem,ok⟩ := ih (choices ^^^ (choices &&& bit i)) (b ||| bit i) ⟨h.1,hb'⟩ ⟨j,later,hj⟩
        refine ⟨s,?_,ok⟩
        simpa only [children,Nat.rec_add_one,if_neg nz] using List.mem_cons_of_mem
          (plant v i,(b ||| exclude v i) &&& ((1 <<< 349)-1)) mem
  have hit (a d : ℕ) (hd : 0<d) (bound : a+18*d<349) : ∃ t : Fin 19, red (a+t.val*d) := by
    obtain ⟨t,ht⟩ := hit19 a d hd bound
    have le := Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have nextAlive (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) (h : alive stack) : alive (step stack code) := by
    cases stack with
    | nil => simp [alive] at h
    | cons s tail =>
      obtain ⟨rs,b⟩ := s
      by_cases valid : 0<code/349 ∧ code%349+18*(code/349)<349
      · obtain ⟨old,mem,ok⟩ := h
        rcases List.mem_cons.mp mem with rfl|mem
        · obtain ⟨new,mem,goodNew⟩ := branches rs 19 _ b ok
            (packed_row_hit hit ok.2 valid.1 valid.2)
          exact ⟨new,by simpa only [step,if_pos valid] using List.mem_append_left tail mem,goodNew⟩
        · exact ⟨old,by simpa only [step,if_pos valid] using List.mem_append_right _ mem,ok⟩
      · simpa only [step,if_neg valid] using h
  have keep (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (h : alive stack) : alive (run n code stack) := by
    induction n generalizing code stack with
    | zero => exact h
    | succ n ih => exact ih _ _ (nextAlive _ _ h)
  have start (initial : ℕ) (shape : ∀ k : Fin 349, initial.testBit k.val=true →
      k.val=174 ∨ (0<k.val ∧ k.val<348 ∧ m.testBit (k.val%19)=false)) :
      alive [(plant (plant (0,0,0,0) 0) 348,initial)] := by
    refine ⟨(plant (plant (0,0,0,0) 0) 348,initial),by simp,?_,?_⟩
    · apply planted _ _ 348 ⟨by decide,last⟩
      apply planted _ _ 0 ⟨by decide,first⟩
      simp [planes]
    · intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have empty := certificate alive (start initial shape) keep
  simp [alive] at empty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_574_1 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffb83ff707fee4ffdc1ffb83ff707fee0ffdc1ffb83ff707fee0ffdc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := []
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [232,199,119,99,194,24,142,66,0,348],0x27ffe0ffdc1ffbe3ff7e7ffe0ffdc1fffe3ff707fee5ffdd5ffb97ff717fff3fffc9ffb83ff75ffee1ffdd0),(pack [119,194,24,142,66,0,348],0x7fee0ffdc1ffb83ff7a7fee0ffdc1fffc3ff707fee5ffdc5ffb87ff707ffebffdc1ffb83ff717fee0ffdd0),(pack [214,24,142,66,0,348],0x7fee0ffdc1ffb87ff707fee0ffdc1fff83ff747fee4ffdc5ffb87ff787ffe0ffdd1ffb83ff707fee0ffdd0),(pack [154,142,66,0,348],0x7fee0ffdd1ffb83ff707fee8ffdc1fff83ff707fee4ffdc1ffb87ff707ffe0ffdc3ffb83ff707fef0ffdd0),(pack [214,66,0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffb83ff707fee4ffdc1fff87ff707fee0ffdd1ffb83ff707fee0ffdc0),(pack [230,66,0,348],0x7fee0ffdc1ffba3ff707fee0ffdc1ffbc3ff707fee4ffdc1fff87ff70ffee0ffdc1ffb83ff707fee0ffdc0),(pack [270,66,0,348],0x7fee0ffde1ffb83ff707fee0ffdc5ffbc3ff717fee4ffdc1fff8fff707fee0ffdc1ffb83ff707fee0ffdc0),(pack [78,0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffba3ff707fee4ffdd1ffb83ff707fee0ffdc1fff83ff70ffee0ffdc0),(pack [138,0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffb83ff707fee4ffdc1ffb83ff707fee0ffdc5fff83ff707fee0ffdc0),(pack [210,0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffb83ff707fee4ffdc1ffbc3ff707fee0ffdc5fff83ff707fee0ffdc0),(pack [270,0,348],0x7fee0ffde1ffb83ff707fee0ffdc1ffb87ff717fee4ffdc1ffbcbff707fee0ffdc5fff83ff707fee0ffdc0)]
  let c1 : ℕ := 0x4c886b210859417f26ed9885dc18f4dc83ef1bd1905cc5322c493e8906e6389d05820c302ec41b7899c94bb89d04ddad013eb31e44b16d0bb84553091772674f6b99c575921136263322a09944a485322a088773550413713e645c0d018490621a06328bac5a90602c7910c5ce4b40d9967d35172f17c8bf834057b221912463843022c0c28db24494178b9c358f1317387482be32098e11245cac494193c085fd31e6e4115438483022aa7d6e74dc820dcc703f25cd4e80c7838372f17b8dc16573620e98748afa9e77898c70dfaf816e23cd13cf31e4181162e741aeb97b139e105eb10507483f69f32d9bc0492a1d31900d593cef6b37e87ec92248f6e22c62c141f71a536a4b929a618f2c61b606060d9dcbdbf4af098f16520bc4c70fdc1f0416468787ac61e029e31ab4c78c24dc42ee21c93cedc45844c798ee7395a0417a0c24b544b124463cb500fd8c795e0f1339c8d611087256d337b93f548722b96d10a0af017f06cd60875d0fdabb10e3060222dcf89201ff1a117210b83459a01c9c91e8be2480d114661e523e92843d10901da328d436495247b7b877034617f16d290046f4282c3092a85c0fca6a593a5fe6fe2340db01ad0d78bf88de85083010c238035817f217215534083f07fc3cc73742e36b8c0436c1b43c7912e46ba3b312d3c548525b3708bfc1e639587fc38c1c123d9cddb5cdc28e597f88f657c0d59bf8b203925764700dda1ad23d8794c045fe173b6a834173a18636a90a02feaef1e5dc1c8e01d13c2c9b838e85c51ec724e3a17f13709b2225b0551ed1ec38e26c976037e4dca4c9e0e93c6382e4089693c7512d026ec3f234a2ec3240b913662da5760bb131c30926ec382b502da24695d890a85c52b5e8e7836fd2bb10e283684820d837e9d40d992ec37e6124d3861e3daf1317f52143f5731aea070469487666288289468760fcbc4eba88ab25dcc720d82d40ba964083c83841907dc3d8882aed1720c0c1ec842176167a4362d9bc083f24b3247bd155e8dc871146edb48aec2ff164035a5a057a16303565b45a028608f6b400e0cce06181b30e0a1d88d69bb186270438c46918587983ca1e599206b90dc3462e2a65ce31060657ac1107a46822e36b8c2532283010606161ae17c9684c045c81854c996cd092
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [118,157,231,249,60,135,180,81,138,78,0,348],0x17fee9ffdc3ffb83ff74ffee0ffde1ffba7ff7d7fef4ffddbffb87fffb7feedffdc9fff8bff74ffef2ffde4),(pack [191,231,249,60,135,180,81,138,78,0,348],0x7fee9ffdc9ffb83ff7cffee0ffdc1ffbafff797fee4ffdf3ffb93fff27fee9fffc9fff83ff74ffef2ffdc0),(pack [237,249,60,135,180,81,138,78,0,348],0x7fee0ffdc1fff83ff747fee0ffdc9ffba7ff797fee4ffdd3ffb83fff27fee9ffdc1fff83ff74ffef2ffdc0),(pack [294,60,135,180,81,138,78,0,348],0x7fee0ffdc1ffb83ff747fee2fffc1ffba7ff797fee4ffdd3ffb83fff27fee9ffdc1fff83ff74ffef2ffdc0),(pack [192,81,138,78,0,348],0x7fee0ffdc5ffb83ff747fee0ffdc1ffba3ff787ffe4ffdd3ffb8bff707fee1ffdc1fff83ff70ffef0ffdc0),(pack [96,138,78,0,348],0x7fee0ffdc1ffb83ff707fee0ffdc1ffba3ff717ffe4ffdd1ffb83ff727fee0ffde1fff93ff70ffee0ffdc0),(pack [231,138,78,0,348],0x7fee1ffdc1ffb83ff707fee0ffdc1ffba3ff707fee4ffdd1ffb83ff707fee1ffde1fff83ff70ffee0ffdc0),(pack [306,138,78,0,348],0x7fee8ffdc1ffb83ff707fee0ffdc9ffba3ff717fee4ffdd3ffb83ff707fee1ffde1fff83ff70ffee0ffdc0),(pack [192,78,0,348],0x7fee0ffdc5ffb83ff747fee0ffdc1ffba3ff707fee4ffdd1ffbcbff707fee1ffdc1fff83ff70ffee0ffdc0)] ++ s1.drop 8
  let c2 : ℕ := 0x39f0c443a3742267522cb2817420fa63a0cc58c4dd8634b401677861722630f09b9e47755ea172786074468c739780dd099384231b587a141073e50407a13983464fd369ebaa1c20e0b8348fcb454fd46f883437b3c512ed6802d00bac85141147f66c133a0cc58c7102d991764ce90211a468cb456d427404241ec50426393f588d211a2bc8f647b0f40d19b4c482300b89c7466254fd437517747c4fd263891ab042e427cc68cf1f8e287a1b6046f0f40d193a0da8a45a25c57a4571888af5e186daa3e106abab731710058058283536a8b06e622bd8dd46e931cce78e5b852388b7e44e057de105787808f20a2c513865b2729051ba98cb31068d1ba36abc066beb3db9b46f896706820d417c94949763192548f447a1b611ac71c75f8e2a7d83b2dee0ea2d615e621d2343ce46e036c30117b967c5ee8ef0cca154da62339c96e6af1e1a34d786650de64ea7d917a78670637b9432cb0332997547c7370d01162e750aa2479285918f0f1b40750e6e87624aa7c86d09a97910765e1e1d94429290e6ec8b8e298099881e883f119c8f834664e9808c045ee1992cb9714dee0fd8d19e3cdae44e3840bdc87646821205fc4911a32c21c2062c1d123431250aa98f3759b5cc904fb07644aea2f8e5ac605fd5e01b417babbd05e0fc0b50e6eb2d8e2d7720bcc4d57a4c706493665841ce5bdc46982f3134af02eb2f007190bf1bb6f723d989aaf46d20d59bdd31c1a30d18bdc2d4382b134886344b9c9ce4e725ee1990d188925da259a1da1543322ed1d7d9189a979ca7d8f7b5db16821dae725dc22c526638ac8c0ecbc3491e9e164842aa1548944d4a1d8e924950ff97ad5e81c041e9c9216c48f85b32411284dc15e1160bb845898c37b99183242dd17b960d33a5a0279d1086124540df04684d945452053e6f343768c320fe9d0168061c8862eb1728681e11481789a742bb7481b05bc3212e6d544207448b06244e80da162e1d26e411f06d0af00e93c4c8d46fd9b10681892495247cc68b182fe4391155bcc59443b12cd1a04911ac2211e0c37098f22115f2af16edb6a4b6a61243917713504694ddb12d0ed31c1900681e169bb4c89125e1a76444b38d93a09bb58c2bc1ed67394180b513761ae1900c79610cb20fb91710ecb082ca26ec3665c8
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [62,134,156,96,210,0,348],0x7fee1ffdc1ffb87ff717fef4ffdc1ffb83ff717fee5ffdc3ffbd3ff74ffee4ffdcdfff87ff707ffe0ffdc0),(pack [180,96,210,0,348],0x7fee1ffdc1ffb83ff707fee0ffdc1ffb83ff797fee4ffdd3ffbc3ff707fee0ffdc5fff83ff707fee0ffdc0),(pack [156,210,0,348],0x7fee0ffdc1ffb83ff707fef0ffdc1ffb83ff707fee4ffdc1ffbc3ff707fee1ffdc5fff83ff707fee0ffdc0)] ++ s2.drop 11
  let c3 : ℕ := 0x2d13c12e6c9aa36c86726402e68e291608924430ce3231634dc41734c688de9bb4e687946b074d64597683fe7388df97143a25da173471e640c4f4ddb8c8b6c4a14382c199641d14c89cf831a1990cd32c8e7c7110cd8b985cc57a5bf184a64074d160264d3268383a6915d31c8347850744b406ff2221105068af018691118d473e0ce27409664a42178c448ae31c376871838084a39f06715e8aec18e2c3061844121b0c321086d7220915932683817d16c9b503468330b98af49cd1ac0be90a044122b21b8e262fa1b832bc6fcda817c0c30b442f81ac0d290e43581a51d90c2932064636b05cc6d90c4167c5cc19c4caa64c68c6da2c7915906871320f106c8ac2d078f163de267130df8d595e91dd62b92908644a441a1b7c8ac57a17d2cb83d81e78e49bade8ef7e3a8b8393a05da5791c4c92a48f41836a15d482f36b0d08664f080af074838c4578e397208aac9c7a3abc8dfc31f417acf6e6d1be23597b9b505fe0f3c2d866461911c2dd8f2cda75c6a82165a4951a21724950f0d57907dc46223079c9c9c3d82d82e43c213984b53765cf092a1f92f710602ec5fe1993c996ca4955968d123971be247d25d8a28a925222bcb6631d2e3c2009497537a292905b098f2341d2c3d07373930ccd3c55f78e5d1e60ca1624fd3691e6447c1a3432869420b0ffc1f53ea1c01abb22046089c57a163c862c4d59605d4dbe8364cb1bae0cc8501a50d18e721ac18f8c4535234639cc1c6e851be7911b495f31be574bc3835cdac2c8165115417657c85e95d21ad16c46e8e266281ee2d907b8628baa14e98aea1b106a63c724e461ab108d07b065658c1f61908be45f12cc94905f44b989c6d6b3d105389c6fa7972510d29eb41e858607b2e6d1be28b33263806fe2248cdc88a1e84e81b68a2c41d661d1f1962e274fd27dabb90dd211d22e39747c661b2c515e8a96d4057aba51beae98df4f0a749425a63a0d23464e81b68a2ccc3a5f51f083430d8df574a3887853a4b27ec121730bacc661bac9fa45c72e8f8cc3a5f22be37c2203c2d74abc64db1a51e14e92b2d224bc2132a4450f42740db4516664a2be97cc9f442c17e9044450d7bc307463116ebdd0a8fecd826751f1108da80d9b70a640dae657acac58af0c98c3c26e791dd0f42cb5e18f01
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x83131d49225768dd263ae6aaf9830a6b8b3e19c37f866d32658f82fbc28af46d7799a6e8ddc337991bc98ddc3374fd1dc8416358234d261e1134ca3fbc214a23b42db37e43801b31da0be033773c277d1fd9cf47c289b27d1124a01ac8790cc35d336f8cdd3f588d82f90688d64566e436a8e02aea0ecac22bb4af20ec8750356b07584066e63c32418f16c85f0dc81861bad5d45b217c1638af51cb6d30c80bb416021b0665b585902ca106cb6c2fa17b36942c4a08990066d31c2f84283c28b1e1ab82fa639b6a58f82fc6e83386d72bc8af6bbc85c1981108582f2036d3ccd37498e7930be131c9fa23d8af8640daa17c05c93f588d902327d15f47c82f915888884c51f286c748b66aef5cf2e781fb64f369a6bcf018f6969d354f228ee91503d91dd1a21c416cc1e62f748108f8b19b0507e4e723444fd1dcc74a2561d1cc8dc405dc0fdade46888bb99d1d78c4ee0c12351f593c5b67a3a2bd6f11f0504123d8c6daa
  have e4 : run 220 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 220 c4 s3 h3)
  exact h4

/-- The physical board with interior residue mask 574 has no avoiding colouring. -/
theorem board_574 {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → (574 : ℕ).testBit (x%19)=true) : False := by
  apply certificate_sound no3 hit19 first last 574 support 0x7fee0ffdc1ffb83ff707fee0ffdc1ffb83ff707fee4ffdc1ffb83ff707fee0ffdc1ffb83ff707fee0ffdc0 (by decide +kernel)
  intro bit plant exclude children step run P firstState keep
  have stage1 := trace_574_1 P firstState keep
  exact stage1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_1 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb07fd64ffac1ff583feb07fd60ffac1ff583feb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [62,80,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff5c3fff07fd64ffbc1ff5d3ffb6ffd64fffe1ffdb7fef1ffd70ffbd0),(pack [78,80,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff5e3fff07fd64ffbd5ff583fef6ffd66fffe9ffdf7fef1ffd64ffad0),(pack [96,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff583fff17fd65ffac1ff593feb2ffd64ffff1ffd97fff0ffd60ffad0),(pack [97,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff583fff47fd64ffae1ff58bfeb2ffde5ffff5ffd97fef0ffd60ffad0),(pack [138,217,100,162,134,0,348],0x7fd61ffac1ff583ffb17fde0ffac1ff583ffb07fd74ffac1ff593febaffd6cffee1ffddbfeb07fd60ffac0),(pack [229,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583ffb07fd64ffac1ff5c3feb2ffd6cffee1ffd93feb0ffd60ffac0),(pack [251,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff783ffb07fd64ffac5ff583feb2ffd64ffee1ffd83feb07fd60ffac0),(pack [156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac1ff583feb07fd64ffac1ff583feb07fd70ffee5ffd83feb07fd60ffac0),(pack [198,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583feb07fd64ffad1ff583feb07fd78ffee1ffd83ffb07fd60ffac0),(pack [212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff583fef07fd66ffad1ff583feb07fd70ffee1ffd83feb07fd60ffac0),(pack [172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb07fd64ffec3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb07fd65ffec9ff583feb07fd60ffac1ffd83feb07fd60ffad0),(pack [192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffec1ff583feb07fd61ffac1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [156,179,46,86,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffec1ff783feb07fd65ffac1ff5a3ffb17fd60ffae5ffd93feb87fd68ffec0),(pack [236,179,46,86,162,134,0,348],0x7fd61ffbc1ff783feb17fde0ffec1ff783feb07fd65ffad1ff7a3fff57fd60ffae1ffd93feb87fd68ffec0),(pack [252,179,46,86,162,134,0,348],0x7fd63ffbc1ff583feb17fde0fffc1ff783feb27fd65ffad1ff5a3ffb17fd60ffae1ffd93feb87fd68ffec0),(pack [60,86,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffec1ff783feb07fd65ffac1ff583ffb07fd62ffae1ffd83fef87fd60ffec0),(pack [116,86,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffed1ff783feb07fd65ffac1ff583ffb07fd64ffae1ffd97fef87fd60ffec0),(pack [137,86,162,134,0,348],0x7fd61ffac1ff583fef17fde0ffec1ff783feb07fd65ffac1ff583ffb17fd60ffae1ffd93fef87fd60ffec0),(pack [100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583ffb07fd64ffac1ff583feb27fd60ffee1ffd83feb07fd60ffac0),(pack [156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac1ff583feb07fd64ffac1ff583feb07fd70ffee5ffd83feb07fd60ffac0),(pack [198,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583feb07fd64ffad1ff583feb07fd78ffee1ffd83ffb07fd60ffac0),(pack [212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff583fef07fd66ffad1ff583feb07fd70ffee1ffd83feb07fd60ffac0),(pack [172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb07fd64ffec3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb07fd65ffec9ff583feb07fd60ffac1ffd83feb07fd60ffad0),(pack [192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffec1ff583feb07fd61ffac1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
  let c1 : ℕ := 0xaee47b8486ca237f4c80578163990176058134c785b28a4262bc0b18638624f58485091448676f36da35160824510041f1e1c9973962654b261c736f380994484f631c1c0c009f99a6383a0c835e2ee2d11eae9fb6d787a213058c39611fa13058070723526a4e3244c3cc42c4c4c0e107166a43a863a91f491a1c531f071d94447d65132888faaf20e39bf86248980e298f838eca223e9234bb0b0430a123470437e3e7cc907e0ba046a14a11f44570e09b7a6718904850ed94124810e3bc2c86a9bba403c9c5d4db48f1b2d4dbc42f36ccd49c64f270b3058c7508d41751128889890793a6ecdbc6d96da0ba886af0b25112de9006d47b6071d8f91cb78f91f891b352785bc2d4126d99a938c9e4edb436c9b785d444422099c2bb906042f22a919c2ea36ccc89e1c7832bdb6b1178c8b4dd9e0e9015dca3d226091b0904673e4cc3038e2f63888f068d4625d7702c6213108bc9c33f5dc22562405801633c195ecb26dac45e37e91788983c1d202bb947a6ee1b79bf42e30b18bdcdb0db41890598db22e317bacb1bb8312596059833e5a13789b7883459517ba6485ef1c26263c095d4b2c2e416d05c64482bbacb091a2e30af3798aeef000cf85995e02c036a16545c685d2e646f82c419ba3d857cda83122170be45ee6d3a3c46f9e4e99063e4cf2bb4cb24c652028f01622da11f82c6b2c57905cdbb81661600af0af6c498321b78db23126fd16d0578b8c7013c0f11ce328382d1092048d6e3a6466484565753130dbc6d92bdabacaf698e2bb8b0109245657595ed3221668f19760af619f2ee3131b686d916011583684560cfb7703689922ca8598dbd0606261b78db23126f3067c2cc835aefad90db2aea20f9bc589816220fad1212086262606d15d26d94c64190bb05938fa0be5c642bc1602188b988518df066ce002f736c8c49bf42f90b19b6085c17420fc240b68b2043152026404565a22656376c8b7012cc5e168d44dd22a9c04e20a3dae31c651f05bb46ec6bcb6421705d083eddc62616d033e99184822aa0c019f71916d06bd47d9912cb0bb88ce6da4c88b68c75276867de169912110b46120ddc4c9067dbcd060aea06d05c62d9574acb15d298e2bb867de4eaea18916d062419f21105d1bb845636f1b668f49c04dccd786b85f2
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [84,115,138,103,48,22,61,60,86,162,134,0,348],0x7fd61ffac1ff583ffb17fde0ffec5ff783fef17fd67ffac3ff593fff07ff7fffaf5fffcffefe7fd70ffee0),(pack [116,115,138,103,48,22,61,60,86,162,134,0,348],0x7fd61ffac1ff583ffb17fde0ffed5ff787fef07fd67ffbc3ff593fff27ff7fffbf5ffdcffefe7fd70ffef0),(pack [154,103,48,22,61,60,86,162,134,0,348],0x7fd61ffad1ff587ffb17fde9ffec1ff783fef07fd65ffac1ff5c3fff07ff7fffae7ffdcffefe7fd70ffec0),(pack [42,61,60,86,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffec1ff783feb87fd65ffac1ff583fff07fd62ffbf5ffdcffef87fd7effec0),(pack [78,61,60,86,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffec1ff7a3feb07fd65ffad1ff583fff07fd63ffae1ffdcffefcffd64ffec0),(pack [79,60,86,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffec1ff783feb07fd65ffac1ff583ffb07fd66ffae1ffda7fefa7fd70ffec0)] ++ s1.drop 4
  let c2 : ℕ := 0x2da26555e4ddc57506d132a5b442e0c49e169952da3c2d0b88d48e0067c30c57a6232d123b48752503d693763a831d0c4a3803a2a3d526189e4ed1d451e9412de65a231198a173a1122654f32de65048c491ac5cc2e64cf0a4ae02a4bbd1d66248d0cf9b6906a82f36c05e4588ca216b866a0c01e436abc2c2f2af116b8668748a0511352290ba3122c792f05fa6d865147696627008e01234400a096514c703d68e4a3d23e8db419f2e431d66c061a28997313184184c610611ad3207a3897ebd025f65951e9412ca27192825658e322da22aa8f547a36d5ce9413486790a90664ee327011772e7532798cb359988a2f1ee0ea1724e329b02350c7c9ce2e40d78daac510cf915989e16024851e85a68494c8963e3785777012d113222c4645216e8f23120da1731b565938ddc6f08faf0b38bc6f0646b31427bc861981b417e8f3a8f52071af47148625cc417c700b7283517e866c589743a4ba642e6a6001892d10de217936c2cb19d46707192e49e171c0502a350624e32790c70119c17998e3132bc022658c26ec91a2c4627963c5a70676ea889939d34c1d128263b4cdd7a2089a9302310bca1b919d7392701bb09786d50bcd1e88314bc1c251e91790cc9920d783689ba83ec6f145f3174c620beba93240da3132392670675472d9b09952da17305882bc8dd96d0de248d2ee1732380c4f1c21bc4b986d371951e82f35de2212e81720a2f1361e2cc9624379289119b68cd11c89151a8b045bc22f0c008d42ee2e406bc24466da334472245afc41f20e13525a211f88fa85e628a654bb835e84c31d58a285e66c4cf18eb3524e797168f21c70e298f838eca223eb28994447d579071cdfc31244c07166a4ca223e9234bb0b049a90a4c9ea3a846a2824488614504c3326a43b68661850dbd8902209de311c18c2bc1b66396aec46a1eed9ad88e27fa8258f8e321f82e8120c6f10cd95f1b8e4812bc0ba8da8db436f26ee3c66de17510bcdb2f0f0ccabb26a48bc0cf8598dbc2ea2251113120f0f36ca6ed898166576067db686d936f0ba886ae32632063189618c67517b4864f0fa403c2ebb46d42468670e2857836d9bc462419838a46f0b266db0ce31f08651cb2bc058e0c819c9a93c2cdb2aec0c61b65e1edb436cabcde1e6de1751110882670
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [98,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583ffb07fd64ffac1ff583feb37fd69ffee1ffdc3feb07fd60ffac0),(pack [115,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac5ff583ffb07fd64ffac3ff583feb27fd65ffee1ffd83feb07fd60ffac0),(pack [217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583ffb07fd64ffac1ff583feb2ffd64ffee1ffd83feb07fd60ffac0),(pack [251,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff783ffb07fd64ffac5ff583feb2ffd64ffee1ffd83feb07fd60ffac0)] ++ s2.drop 9
  let c3 : ℕ := 0xb9d51e830ecb50c70715378ddc22506213f21666da1b50dbc5807939205bb844a17311285cd73a0cf867030a1872189b6c8fc35e98e2630578578707418cb3e995b9d11f9c0472c83215e062531c78186706bc2c44c81b5858835e6d65771897890172061637c4307070d79c04ddc21821285cc4185763c8568841bc484c8830e4ed16a061c624578aee1b6d2384ed72338c85890608e2866d89e4313960c49384469627bc0c750e327b0312ebbd1c50cd9b626a84f08f19732bb989017215e9b587b12783c004943a821857710944185764c689c0b901dc1dbc74435e3ccd76033e35e3c19e64edf07c2ee2359b5441eaef5760751064afa36a85cc5a858b8bf532e63e1a28ea0e586d3aef0c48e203a81891cb0da65764251b6c8ae63eaee3dcd4123a80bc8b01c648d42bb3c2c8ae63e169235876857c1d420e05a6f212e638c8e58576aee2d1189eb04994263de044ed579233934e19f8e0112a3c657746a1860f564cf3c1b12cf062c4c48107883621136f062042644a173106cb3e5938e0067c30e2451af4d3086a187598910a8f485c8e00e089da3909911b506bcb0b2782bac83c41b8e023520fcddc4e6906c5cc9aa5c9388132a18842e312c83c9950c3a129c8c26d0c41e72698763799063a380783468a26db54ddc7194240f1662b1218e3a4022136628e091a83907c81e64472763651299dc266053b28914486af23d59e0dbb885e8484d329304cfb9d52028f48982f651e9bb86ed6d52260bd947a6ee5201b542e638a2d44b3e44a579106d89644a0c43c84c802e61d14701bb8ddc30a265499addc455112883658086618a0c30ddc6d5433115532283f0e88ef1090aee217091adaa5a2377290085ca3d5ce88d2daa15e177057831299037ea9010665751159c04f270c2ad91c04f270c2ad91e0498e8ddb71c5c71c036c8615c041858e02ba8b688aaa4c4182380ddc832380964107070137708acdaa6ee0c963811f06ee1e160fd48065927343d14794e738096a86708e05cea148ba00afb2cae7b0ccaef3c9c30adaa3768c4a6405dc4d68d7a0e085c6ee212883c4182bb20e08369ad22b1c00624da54e11088624ddc42e387c8ac35e4e7bc2e8f45b47991b5433e6de6ee3cca0cc7000cfa6382cc41b0b1b7715d44565789d950b9320
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x2d106b4e2644341e265c8fc1ab17b10d507845b2fa0ba98c70646ed05cd32ac4b2bc116033845541b265c6bc47e6ee31e64264d9a3dbc96c151c710fd1ede4a323b9a120431cdb463cb6d06bc9970c70c96e70f737928c8c6462d92408638e0cdb463cb8c8aee2d95296279c187717b69e14cc08ba240b7e835a9bb1be4ce26382ea0c4969906c44317206b433e9950d6867cb00578169136499a19c0ce0c7caf01872c02ba46465b5781a9464529f91751c105ce19998d0b190786ff0ce066c33071342f11050784431761b489030672d09c1838a99caf506b5e0932ea3c267132addc1738670b4cc4b191be4064621e39d31e189818eb988b9e8f21ad84c2701738da76ed1bfc6bd0981761c4c3578906da0b485c84414e0110637cdaa5754724f329c0191b1ad34f3287192dd86f8c53418177132e47e4e78bd835b1e31be4258a04e324d3940664989022094951e8a513cc887c6d035e4c79bb0b1c83c378a0d93225a621bbc38dbc8362c716088846146da17d1b6835e36c9bb433e83537616388b0b206d3b28a8f0458af52bc8db243042f90c033899741e06b63b70644c7a73ce2645b41e06ad38458e3881bfe42ab19997328abc03683c2cc88eed1be57905d1e106d722c51e083816823ec76d3814788df15f164045b8eda63c5809975829bb0dfe58e3759bacb1c5dc22a9e66bb13284cb263c338af222da0f089444462891108d04966650e0a9348e46323c19e4e9cf2c9abc8c34e324e04ca194443279aa63d94446e424cd4835cda8389b768888dc9234112835cb401b40800e488e44c85cc43d6ddc4c90b48daf0672d0b12db68ddc44c1bfd3209c21af4c6a38037e212061cb1c1ebaefcc863810677841b5d32e5a22181e6444237c4fcb768e0909866c0dfa6a933839eb76a6a93381c737e91306ff4f9c76c35a1ac0c71c108accd88eda63ceec5930c641a113b0838df1c103191cb0d61110b042fd37fb1dc83a43241bc1f06bc1876d4263d40a1e4577964c3c89c057791b83321984cb273c6bd8903820da23b71be4c8963c8641c2579a64438b0642c12bccb3f1db424c6e9323202575abce0c8af32bd8af42c441f6d58638dff89378715ec8648378320d7830eda84c7907c31c3250c72bbd32c9cf2d99bfc9524c78edbc20de2468
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_2 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [62,80,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff5c3fff07fd64ffbc1ff5d3ffb6ffd64fffe1ffdb7fef1ffd70ffbd0),(pack [78,80,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff5e3fff07fd64ffbd5ff583fef6ffd66fffe9ffdf7fef1ffd64ffad0),(pack [96,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff583fff17fd65ffac1ff593feb2ffd64ffff1ffd97fff0ffd60ffad0),(pack [97,116,99,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffad1ff583fff47fd64ffae1ff58bfeb2ffde5ffff5ffd97fef0ffd60ffad0),(pack [138,217,100,162,134,0,348],0x7fd61ffac1ff583ffb17fde0ffac1ff583ffb07fd74ffac1ff593febaffd6cffee1ffddbfeb07fd60ffac0),(pack [229,217,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583ffb07fd64ffac1ff5c3feb2ffd6cffee1ffd93feb0ffd60ffac0),(pack [251,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff783ffb07fd64ffac5ff583feb2ffd64ffee1ffd83feb07fd60ffac0),(pack [156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac1ff583feb07fd64ffac1ff583feb07fd70ffee5ffd83feb07fd60ffac0),(pack [198,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff583feb07fd64ffad1ff583feb07fd78ffee1ffd83ffb07fd60ffac0),(pack [212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff583fef07fd66ffad1ff583feb07fd70ffee1ffd83feb07fd60ffac0),(pack [172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb07fd64ffec3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb07fd65ffec9ff583feb07fd60ffac1ffd83feb07fd60ffad0),(pack [192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffec1ff583feb07fd61ffac1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [8,116,231,288,219,117,27,84,229,198,162,134,0,348],0xe7fd71ffbc1ff583ffb17fdf0ffaf5ff58ffeb17fd66ffbf1ff7c3feb4ffffdffee1ffdd7fff4ffd60ffafa),(pack [78,116,231,288,219,117,27,84,229,198,162,134,0,348],0xe7fd71ffbc1ff583ffb17fdf0ffaf5ff5affeb17fd66ffaf5ff7c3feb4fff7fffee1ffd97ffb5ffd64ffbea),(pack [136,231,288,219,117,27,84,229,198,162,134,0,348],0xa7fd75ffbc1ff583ffb17fdf0ffae5ff59ffeb17fd66ffad9ff7cbfeb17ff7dffee1ffd93ffbeffd60ffae8),(pack [306,288,219,117,27,84,229,198,162,134,0,348],0x87fd69ffbc1ff583ffb57fdf0ffac9ff58ffeb97fd66ffad3ff7c3feb07ff79ffee1ffd93ffb4ffd60ffae0),(pack [135,27,84,229,198,162,134,0,348],0x7fd61ffbc1ff583feb57fde0ffac1ff583feb07fd64ffad1ff7d3feb27ff78ffee1ffd93ffb6ffd60ffac0),(pack [78,84,229,198,162,134,0,348],0x7fd61ffbc1ff583feb17fde0ffac1ff5a3feb07fd64ffad1ff7c3feb07fd78ffee1ffd93ffb4ffde4ffac0),(pack [192,229,198,162,134,0,348],0x7fd61ffac1ff583feb57fde4ffac1ff583feb87fd64ffad9ff5c3feb07fd79fffe1ffd93ffb0ffd60ffac0),(pack [212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff583fef07fd66ffad1ff583feb07fd70ffee1ffd83feb07fd60ffac0),(pack [172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb07fd64ffec3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb07fd65ffec9ff583feb07fd60ffac1ffd83feb07fd60ffad0),(pack [192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffec1ff583feb07fd61ffac1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [267,198,155,212,119,62,84,77,103,274,251,100,162,134,0,348],0x87fd61ffbc3ff7c3feb37fde1fffe1ff7cfffb6ffdf7ffaf5ff7ebfff7ffd6effef1fff8bffbd7fd73ffbe6),(pack [96,77,103,274,251,100,162,134,0,348],0x7fd61ffac1ff583feb17fde0ffac1ff7c3ffb5ffd65ffac5ff5a3feb2ffd66ffff1ffd87ffb07fd61ffac0),(pack [157,103,274,251,100,162,134,0,348],0x27fd61ffec1ff583feb17fde0ffac1ff7cbffb47fd64ffac5ff5a3feb2ffd66ffee3ffd83feb97fd60ffac0),(pack [290,274,251,100,162,134,0,348],0x7fd61ffac5ff583feb17fde0ffad1ff7d3ffbc7fd64ffac5ff5a3feb2ffde4ffee1ffd83feb07fd60ffac0),(pack [307,274,251,100,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff7c3ffbc7fd64ffac5ff5a3feb2ffde4ffee1ffd83feb07fd60ffac0),(pack [314,251,100,162,134,0,348],0x7fde1ffac1ff583fef17fde0ffec1ff7c3ffb47fd64ffae5ff583feb2ffd64ffee1ffd83feb07fd60ffec0)] ++ s0.drop 7
  let c1 : ℕ := 0x8fa37e89523681af41909531ef4e041c265d4784caa67038e83c16b8639b82496792b7e93be9bb7939698af0441191b771b6973424086398f2c8b7938c95e1f3524dcbc951608aa4e01c11bb48490e2abc48647131b88891e3edf94cb37696361c55789d713801ae0d6b71ee7e71322da0f089444423f265e0c8c654c786ad39e2f6631d1f0ce0614263867d8c71db36c9109e066ed418371c5d4db46d511f8de64356da1bb5b54dc71752d905d4db4a42b6a8e02db48edb18c6bc6ff2c71c0458899737f9c4ce08995786883841732e786a73939a70116326423dedda240cc8abd4af23758b48dfe58e22c3888f2edfa83e27007504811d22ec08b683c0d68791380325626066433e9bc0d7264435a19936c968906ada80ce071db547995ce328876c224b9fd1e463e30b2dc9bb59168751361eec9eb1f45ce16d47bd08311916d4f0aca2389a2763885b95330fba6c01ae5289e656623ee1498f787b42913381c016af47a4e73192ba2c474f3226d9f62c68fa28b93cccc48df10c96331db0d7226d5d242f624863ae5edf96238b01e08af39939638b46797a4cb3a61706001121e647050703bb1854f0a9fb993bc963de42291533a61711c04cb976e1265a3380b1908fc6d98e05760e02f0e2d1bc0c63ec6b2c741c0bb84f0598ae71412799662a866380a0939fcc86bd4af241786ad0797418e5c2916624cf1bf28259449966ee0b505a44358ef3288b8ac634cb2641060593376b28858c2c60c29b64f7e830185c76dc4442498e36d0db25a2376a0f0be8c511751601b547016da32c8e7e4b72512708ee2c8f6fd424ebbe5f49a732c937731c0d7168973885e6ed42610bc70437fb6d0b4c5a24ddcc7035cc790d6bc21b8ee32a412c6c86ac632342124b6a61421a97d0be8dda0e286b95e25932ee11f939ef4741e319537418e2d1a0dc5b230b7840672650daa38990ca1067858df111244d08357506720c935231c066c8fc59341b18e08fc9ad41815e05f26d9b9db79838f07c832263c8645a62d136d2ba7352528d1f0f0a2ea22210d594484f30a0ba8be8c6b1b41698be8dab0c720f1e102f90d706b863a6142fa11288886d822d8bb0312b571059699616f0841e1bc431c5a323f265c5d81ab21a97d05ccc6383941998f242484c2d018c6caf
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [77,118,58,200,103,119,84,307,60,276,156,162,134,0,348],0x7fd61ffbc1ff583fef17fdf0fffe3ffda7feb7fff74ffac5ff5ebfff37fd7fffef5fffcbffbcfff61ffee6),(pack [141,84,307,60,276,156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac3ffd83fef07fd64ffac1ff5c3feb87fd7affee5ffd83ffb47fde0ffae0),(pack [96,307,60,276,156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac3ffd83feb17fd65ffac1ff5c3feb0ffd7afffe5ffd87ffb07fd70ffae0),(pack [98,307,60,276,156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac3ffdc3feb07fd64ffac1ff5d3feb17fd7bfffedffdc3ffb17fd64ffae0),(pack [99,276,156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac1ffda3fef07fd64ffac1ff5c3feb07fd70ffee5ffd93ffb47fd60ffac0),(pack [229,276,156,162,134,0,348],0x7fd61ffbc1ff583feb17fdf0ffac1ffd83feb07fd64ffac1ff5c3feb07fd78ffee5ffd93ffb0ffd60ffac0),(pack [288,156,162,134,0,348],0x7fd61ffbc1ff583ffb17fdf0ffac1ff58bfeb07fd64ffac1ff583feb07fd70ffee5ffd83feb07fd70ffac0),(pack [308,156,162,134,0,348],0x7fd71ffbc1ff593ffb17fdf0ffad1ff583feb07fd64ffac5ff583feb07fd70ffee5ffd83feb07fd60ffad0)] ++ s1.drop 7
  let c2 : ℕ := 0x2218c41e6ada736c960abd483c0ce2ba55e51be17e8be4b1c445168066d5e53275b2abcceb8cb584b273931a8308e01e0cdb0db48e206c9e3c1aeaf4322d3761ab224164c33ef272c9867e3761be36c910833eb1b22db6a486e19f4183c9c33eb1b585bd186bcdb46d557a1916f080f291213395e84d691208486f30cf9c0435d32263286710788305781639b543105780bf45f29bb57c0b4088a6d921b969abd55da7802634b1c1b23698668dfe9bb0d59b648853175750792106f14784163c5f22d70cd2634dfe1b20d751f0f3c61a1ed4c91e115dd2ba8aecda445479092f09baf032244c6669835e8e006ac2d106036a1609b68582240915db68e0e3cb89648ae4454c727383567173890961bda35e1003c7939d3247842bd5e3cf0e4e71151e421ad0d5dce48ae1ab5289c48e4c71767512f19e11bb0cfcc906bc6d722291603386d42c706b46bc1ab98ca6468eef0836c1b50b04db48de3dc47e0237a55bdc541934c4fcbd2d4a22377a5a7e4f062111af3c38890f0836c2650b04db43158e90c742209911c503386d92c706b48901ab4ca0b41b691c9c4f936913a22010f425a3bc4699a65768750785c4fc32d9e14be519192c4ae6370e28614382db46f6c32d9e0c8a276136a90a4bca3b480a3b66706f30e894a2caf10fa35044222126d8db04431cb5754d3a648a091b4070847235e7af5261bda8d49b014091a8b761690b9086a4816ed3144e0947a46a4d48e2732479923526a4444628aba9e4e2ea2d306305c883022d97d0e267042222bc18f299557536a935a1c752c18f98c8ca28ddd1e907885f185a0c23b661a6358c2c42685d4f3484c4265b518587084265b56f6c18d0e31db30d41f5e1c70138991f4be899663c0c2ceec4ca3098dc4f0ab2b66c184ceed083990b3a8eec5f463a8e089c075d10e936c99ea0999214e5b8e7000cc9c0035a85e53331466c05392938f707e0cd89a71e14eb831f5a00890e7e6144553d187046281b61860448f485048c2443a1ac4e712d48869f258c8c7d32c1ab4e78d7835a9f29009d7132e1ab2be067c5ccc630d69860ddac6483220d835a996276a2e8c70caf2dab1d443e36830d071d0bcdaa991067c7041ad64e88919447002dcb1e4bd91c0628b6a9060b31598bc95338daa1b631d46bc9ce
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [46,210,250,60,288,156,162,134,0,348],0x17fd65ffbc1ff5c7ffb37fdf2ffac5ff59bfef17fd65ffac9ff58bfeb07ff72ffee5ffdc7feb47fd78ffac0),(pack [98,210,250,60,288,156,162,134,0,348],0x17fd65ffbc1ff5c7ffb37fdf2ffac5ff5dbfef37fd65ffacdff59bfeb17ff72ffeedffdc7fef57fd74ffac0),(pack [270,250,60,288,156,162,134,0,348],0x17fd65ffbe5ff5c3ffb37fdf0ffac5ff5bffef17fd65ffac9ff58bfeb07fd72ffee5ffdc3feb47fd70ffac0),(pack [96,288,156,162,134,0,348],0x7fd61ffbc1ff583ffb17fdf0ffac1ff58bfeb17fd65ffac1ff583feb0ffd70ffee5ffd97ffb47fd70ffac0)] ++ s2.drop 7
  let c3 : ℕ := 0x2c7235abd10600d58b4088a3090df26ece4c717780576838e83c378920665c9e2af53c2cb1c71417ca738580f002c7111436483c1881638da4f00163163836442e0bc96355d458e0d90bf45f2f080d70c3107819a0d58c408a8445375a8c8db0a0878585e6e7c9c241e1bc6396f213bb31dd48e99c1634d51078f08378d7798ca83c188160a6447140ce20c035b5eaaed107c2e6c534ca5ccc6201ad22a1120e0830c7859bfe3c73384f9a1895d95e88304d4995ecaf3690af15d8163ae9960033e2eaaf421b93761ab8f837b5e69202418abc531cdb4184a16c617476af1acad0b630bae9a6550c5320afa26ece2e7263690b6486e5a2222bc84903327b9d3d1abe95e3ae9d1e96568d60d757a10c48d622b06ac35c44a22262405f217b0c38b48dfe1b217e866e10617936babc062098f4cb4ce09031c43752635e0057841b15f28f4163b9fa700e283103788be5e10a1a6448be663e6d90d9314e6426d9188314de104e05748630db299436a33a8e284436d55cede162e4219623a1068ce83057e0c510609a932bd6361619a70e90de6aec6d5067c5d444421ad824dfc9bb17536d112e8c125e52168ec43536a0b51b68a2e1cacd30f2ee0e64e88dcc744bc3bb3198eb87af12ca838f2ee0e914c7709d825841e1bacb4c41f7858b90f322595d032bcc2906c31c0f414a24d98549e5dc1cf082190b4830ef0b3751b505c86d416a36d23785b50ce1bf885f60983ea3066446ea36c8b90864c66a42a65131a5783701bc45a8db478a0d244415e544e8df619663a1d408809e73228e591545c82d28e4a275182f713d7a9444aeb8d32598dd3282e470738544b2cf086593b290af1e1695cf83caf0b382627ca744da454a27444021e9a63c205a8db41d41e15e3c37b780375713e53a8e4c32d9e04daa42b1988644bca3b110667131c4dd86ad3f235e4ddc7108aef27522867dbcedb46321c048907012241d726971c4460b6a9376de7b9e915c72b1bb389111531cc790cfb1313766051a59e2548adfb277d1da8f8c640cfbc38dbc1be36c867c88a9ce22db6a486e19f4182c2c416f464fca8b86bcdb46d557a1916af3575967e6389ad2241091ba619f380d2a4b1c4450d92bc458c9ce8ddb74d5d46d40cd3c2d32858241e110c62058f36c06c9b6883c
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x6d51c4cbb0b0b39306fcbd81be0c4dcfebb55e35b6525e9046ebb982886bd4af20d90b90364daa389a0f830e2d236cd7611545784c69ba932c5a62218b91e102d4a4bc320af86d96252bc8af098d3750b90b4c71322aa659e102d24c7a0d93526ea0d91c4e904c666512cac364713529c20c3645cc595c20e1064ef1c91e78c7c785651213c864c6378587ae6345f41751688312f210f597d2120b0436c8be531a5f42f615f131a5787841b645c82d2425061d31a2e441f061d31a2e4389c32312044490110905eeb0b389915e6389bb6ed172035933f4fcc7b55e29a983e180165847a6d52670be81e459611e93523090df48098c71bb36916398a65a636f168830c6de17e967c890cd82d3168aba932e2fa57d0b4c5a22fa42416585ec2ec17610b89cd24b3cc89028b024b17d0920e0c5b60c2d8ea310786879ebd42c078032899448b0389aba55e0ca223720c0e263104d49c4cdb2714af50b01e004452d3314cdb258e16306c9e3caf20d916359441850bdb128de25952c706c85fa2f978406ba3b78902223c86ea71dd46b1931740e327195d4d3e62392799e644be8d627a8eaabf0e0e1222e80524cc146b3c86e775d411a2d461204f0108a7cd1acb9f11ca7cca596091b41234b695d4a3b2bb1182f929013304c2948758cd2606bc5a61883316ea6f2130c23589eabb0b9f8ed84422204312708e2036830a2d0132e4485a006c96805b48384190dfe6ebaea3c2099b5d4375a1896801ab848624140c2132668b185a91c0781bc0c8f685c4180b905a45786da1850c30aec848472d060f211d1470074470657542407e13245ce9e09f0988e7c92868f9e4f346a4ce071ce0e3e794a1c6522928a336cfa26d367ebdc6978a2bb9e9931442f921f862393c5890790dcf8bbef213e7b8c9eb4cfd517be489c147766d8e1238679c504cc70f2e243517a9954ca90fb9ea7ccc98cea30d0fc0a5026d4852e8120c6d92be4c705d4a2f36c9baa6702ea46b0b903189ad2d31ba9e166d436c8be4af098d36c8b905a442f21a9600af95e88304cb8db22e44e0071dc6449021a867c5d42d28edc78cc34221ba0186844039766d9f087e035e1100fc07b82217c93c8545e5823c5d1dde00f0d418169aba90905c65792ba8f007842e31bb8b7630a09a46bca2f
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_3 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [8,116,231,288,219,117,27,84,229,198,162,134,0,348],0xe7fd71ffbc1ff583ffb17fdf0ffaf5ff58ffeb17fd66ffbf1ff7c3feb4ffffdffee1ffdd7fff4ffd60ffafa),(pack [78,116,231,288,219,117,27,84,229,198,162,134,0,348],0xe7fd71ffbc1ff583ffb17fdf0ffaf5ff5affeb17fd66ffaf5ff7c3feb4fff7fffee1ffd97ffb5ffd64ffbea),(pack [136,231,288,219,117,27,84,229,198,162,134,0,348],0xa7fd75ffbc1ff583ffb17fdf0ffae5ff59ffeb17fd66ffad9ff7cbfeb17ff7dffee1ffd93ffbeffd60ffae8),(pack [306,288,219,117,27,84,229,198,162,134,0,348],0x87fd69ffbc1ff583ffb57fdf0ffac9ff58ffeb97fd66ffad3ff7c3feb07ff79ffee1ffd93ffb4ffd60ffae0),(pack [135,27,84,229,198,162,134,0,348],0x7fd61ffbc1ff583feb57fde0ffac1ff583feb07fd64ffad1ff7d3feb27ff78ffee1ffd93ffb6ffd60ffac0),(pack [78,84,229,198,162,134,0,348],0x7fd61ffbc1ff583feb17fde0ffac1ff5a3feb07fd64ffad1ff7c3feb07fd78ffee1ffd93ffb4ffde4ffac0),(pack [192,229,198,162,134,0,348],0x7fd61ffac1ff583feb57fde4ffac1ff583feb87fd64ffad9ff5c3feb07fd79fffe1ffd93ffb0ffd60ffac0),(pack [212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde0ffac1ff583fef07fd66ffad1ff583feb07fd70ffee1ffd83feb07fd60ffac0),(pack [172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb07fd64ffec3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb07fd65ffec9ff583feb07fd60ffac1ffd83feb07fd60ffad0),(pack [192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffec1ff583feb07fd61ffac1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [46,248,118,122,274,210,156,192,134,0,348],0x7fd60ffbc1ff587feb57fd74fffe3ff583fff4ffd75fffedff5f3ffb87ff65ffbd5ffdafffb47fd69ffac0),(pack [276,210,156,192,134,0,348],0x7fd60ffbc1ff587fef57fd74ffac1ff583fef07fd75ffec5ff5c3feb07ff61ffac5ffd87feb07fd60ffac0),(pack [160,192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffed5ff583feb07fd61ffad1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [200,312,84,270,219,79,212,162,134,0,348],0x27fd71ffae1ff5d3fff17fdf0ffec1ff587fef57ff76ffad5ff5cbffb07ff70ffee1ffd83ffb47fd70ffac0),(pack [135,212,162,134,0,348],0x7fd61ffac1ff5e3feb57fde0ffac1ff583fef07fd66ffad1ff593feb07fd70ffee9ffd87feb07fd60ffac0),(pack [191,212,162,134,0,348],0x7fd61ffac1ff5c3feb17fde1ffae1ff583fef07fd66ffad1ff58bfeb07fd70ffeebffd83feb07fd60ffac0)] ++ s0.drop 8
  let c1 : ℕ := 0xb983d6132e4691635d04dd42d02f64c707945cc0d90c41b689bbaf01930bb021d7193838bb021d7191981c4464c1b4173265c6ff790ae48b98ddaaf52bc9b682d2389c78e1901b24cb263d656f0bb9fa1248b031036b8b65e177304181b4c6211c02e647bccc064c4dd5d04dd89e68ede28062061a9905d04dff8a06db3c16396c4bb9f86c96568491098844eca61aaf52670dfe31039eb752e7d1dbc486280b995ea160376a65cdd4625c78e1786eb186376862188e8e5bc86e6064c45542923c6670389c2618eb32e2fa4d89442f215d008746bc76f85a9e549dc21d7c83889c1ca32ba9b8edc686017071d3290a211106dd055e05ec1af28be3c6e0e2e60844ecb1e32f69cf68f34825d0270043aaf4375dd054643ca3a6478ce26245122379840076f5989c5e8f573f2f6273c41af5841e5d0665d32e2fa17b26c43a54408e5e3c621d7ac1bfa640e3279098686bd49763aa35847220065ad2c2640763106a1729602009901d29bb89f9b9788459fa5ec71957a09fe3904cb8626e82aec8eda0f8bd98a06ee38395d85d86fd0e41c443903b7b8386bc84a23488dd9aef717a59639b69352af437690944692da31f0e4947aa43bc21c197410e296985d864c1e81d31e4af0a7c857726a85f45988799e4adb41862c12932213519242139c21351927e6932cd77190d79c4424a1d42351e623dc3ae26558a272638bbd1cb4d5da2ff977d656b53990332a39235e8f82dda6a898f3330bb26a830c18528c96ed1c95039d31bb50901854724c7464e3cc9680614f062e4420ebd4af20d706ca3b67bc8e4c7c0f50c4f50ddd066c11e33331dd8c9d1f01da1dd843a84a70617d0b8a71378428198ec35e8f82dd8b691f046712d1bb51e33ccc2411acf58517bc86e608362ec2bd0b9847b2e40c8cdfe18937fa77e6c4e3230d3304db18908f199d13cce0cba0bc9cb68e0c24838c98ec4ba24828306bc85b2d12bd0b903490f407acb90ded706478d9b03b8651274c35a6ee0d7576a37c98f6ed06b8b905a021ab14531a17616a0be42f6ca241bbc213989917871b4cb1eaf32c79b4d376f084cb06fc37c1b236c22a513b05f651212483af0857906c8de22f978451ecbb098f0e2863037e30b389d209897479375ac2c37eb6c18826a4dc0f0857906c85c81b2
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [100,60,156,198,192,172,134,0,348],0x17fd61ffbc1ff583feb57fd74ffac1ff597ffb87fd64ffec3ff5d3feb37fd6ffffd5ffd83ffb47fd61ffbc4),(pack [198,172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff587feb17fd64ffec3ff583feb07fd69ffec1ffd83ffb07fd60ffac0),(pack [252,172,134,0,348],0x17fd60ffac1ff583feb17fd60ffac1ff597fef37fd64ffed3ff583feb07fd61ffec1ffd83feb07fd60ffac0),(pack [270,172,134,0,348],0x17fd60ffae1ff583feb17fd70ffac1ff587fef17fd64ffec3ff58bfeb07fd61ffec1ffd83feb07fd60ffac0)] ++ s1.drop 4
  let c2 : ℕ := 0x58d915c356af04ddabe035e1c20c60c3137630c17d06bc5f04565b52d483329bb2120c305f42f617c06b60e0638baaad49376af80d791108d684c16a47045fa2f91680b18dfe1b2aef2d4960aa0858432256d4f1e7080e099ae8e41da0e08c7cf33247ac6c91ef3320ea6ee8fa1ed63b9c9cb46f335b52cae3b672722c0c416366d82d186c9e1058e57d2642bbcf1e63321c08ae9950cd963d6365b30d58bb0e006120f6b768b9064018621883da5a62d133046fc3826d426ec448b2b301437195ee107909720b908620f6bc84c7cdfc6578be85f06f10d626ecb465a058dc76c35cc51247b8ececa7603c2888196335e4f0871dbb45c899342da1248d04248700dd8c4b1721608b271db222cce58c89b94e7b12836445b375c7031204456258b4909458e2ec0d7919d1f070720e1e16b2b45832894ce79751588e46bccb539319796ed1e130d5265160dda836270137389e517ae82bb8b044dccc88e081610b31b4de0148a0f58875e431db38020c8f2ee361d21e5d19c8758303288bda1e86321d251ac3681af3c7a11e5b92e42c10bd81ae78536a58ea73d9b12999b531c78400c320c0c4ba3cc71e63973722291205fae463b015dd32cb2d3bb087589091a39fd22888ac790d64c65608f3478f16ce932f1e5822c1d5de5b3583bdacc2ae3b3cb8f409d88a91be92f121090848429056ed4bf596a83196e3da7c85cca9324bc0e0a73d07cb2d4841e5d45e76f0cfb6a194533c71b0e90f2f1cb3b7bc8474479730d177c330dab17c910d0de7001884714b98dda57a0874da62f90d91bb1c643683cbb19a130f318f726588aa6f179886b23b74823cc98ea3921ac6511c4d352da8785a6e63b698f18831d848a7971d24716e6830a8ed8c3198a5c846b3cc50bc44865110758a28d6782b1466e8f004c69bfdbb44455c82171bf43da42e5770bd91ef99e1116bd4af23b1b315338f0b66c5cc08ae24a3b7bd16e7e4480d93c22e7135446b22c2bd15d898e627ae7c8aa66b8be5e101b243106b212c65e2c008ddb68c51af50f7046edb4631b3299dd1c99a93288a0d33c45832898eaa2f46b4d487a0e325bb32889ea3da4e6b312e744452fa2170bb05e1a42b311418f906628d78770ca2993bc3994427046b47c0e26caf1d13888e2f5e07071e5ee8261a
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [80,212,198,156,176,134,0,348],0x17fd60ffbc1ff5c3feb17fd71ffad1ff5c3feb57fd67fffcdff5d3feb47fd78ffac5ffd83ffb17fd60ffad0),(pack [122,212,198,156,176,134,0,348],0x7fd60ffbc1ff5c3fef17fd71ffac5ff583feb57fd67fffcdff5d3feb07fd78ffad5ffda3fff07fd60ffad0),(pack [276,212,198,156,176,134,0,348],0x7fd60ffbc1ff5c3feb17fd71ffac1ff583feb57fd67ffecdff5d3fef07fd78ffad5ffd83ffb07fd60ffad0),(pack [232,198,156,176,134,0,348],0x7fd60ffbd1ff5d3feb17fd70ffac1ff593feb57fd65ffecdff5d3feb17fd68ffad5ffd83ffb07fd60ffad0),(pack [210,156,176,134,0,348],0x7fd60ffbc1ff587feb17fd70ffac1ff583fef67fd65ffecdff5d3feb07ff60ffac5ffd87feb07fd60ffad0),(pack [160,176,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb17fd65ffeddff5c3feb07fd60ffad1ffd83feb07fd60ffad0)] ++ s2.drop 5
  let c3 : ℕ := 0x99e281d130f4758d4ce08893220c49234768b6a5a9389875463844c1236bb086e71317fa0c48945aa1731e8f322578110cdb22e423596808882ea4262c6cea0cc35288f409b2b54a42b89961674b63b1284ebe4a79932e3111131a0fc1731e8e8970f211545f0f0da59330dc4c3d01e70ed875549d109d265ed6b0d38b8715e8ee2639e9c1a38a2ec378cc8a64419b575063a38a57a99116390ba45b22c0bea38ae26658d275380992c480bb08d731d0c711acb502fa225312dbb88886da2d50b98f470fc42d9b4898f631a25111172f8493759688b2c259912088b5d486441f49482ea4f18c28b40b048dfa2fa6788aa320389aba86647131234c0e75c25d4c6a37ec763014cf03f4b8c99e07ea0c0b8c0fc07ea64c75f1e51ea494e1f8259acb0cc95d48304cf03f4b8c3a587dc688b08a3b9931740f6eaf10da0c047d17c23c0ca5067033243460ca4dd219110693b890634c18896c8be444129c3841b23761b4cb1e2f70d93194bb25b938241948648faa4ec76d89646e0d911559d64cf37886c8db057c276933d5e06ff0c3b194330c650cc273cdfe187632866293af1e0c3abe931a2e42c7a1c45f2aeb0bb2698b3f73b6d5624264470117e8664de21b24ddd2748f63b699c3329680b1878f0b923825780d906642f2b0b57826ec3646f1b9d9bc42f2aed2be26315e098f2be15e0620c53aec2bc1e00f0036a5cecdfe2e45953c205a58909b157809023b65d019308b61763769bb0da658f58c06c9376f000bdb194da41991722ca96162f90d91bc4864664217abc0620457783a63c332af80bc91516311bb7894c5d656f0b4cb15f036419b99c2c60864f0b17252763b6c660d906bd6309bb99136a9e10997378915c356af01881b4c3365a378f46ede109bba4e98a15d616058da65d1f54ac98e06653764241860be85ec2f80d6964c8a85b357806ad376af80d791110982f80d6964c8a85b357806ad376af80d7c774f04513b9f52b26381994ddb2bc5f42f62220be035a59322a16cd5e01ab4ddabe035f1ce42622095f06703322de83642e457c1bfde422fa0f6e241e10670389abc1e165b499e41f20e0dda790b768e4eda86ed1730b661990c491145a01b2c480c30dfe83e2d107b5b50f2198e168907c48199c3c843dab4058c12845f01ad
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x8e041f26a55e831c2738338c8f8384c8874907c832265c91b5d89a9624198632318f96385f134c6ee582664addc7ab86bde10992b04b22888a4c7254aba4b2aaf19a591223c71bc0da32c59cec4b6da46fc99a19aaed278e6a536083e41c1b682e699120fabbd3527ab91288d6afa1da0c48c0e5ff8380da43fc8985842da9654a079a64c8ae6e444235d76a644b1a0fdb6a8e02898838287c7683121d518e03fca0e0c4a2aa65134c45d38c87697550fd1234944b6a5a90ea8750771660b2756d4f3344c0e910dc5b49b023e945a67083216d21997554ef897d6f43aa8384330c710642da4ca26c0898647a6f05f0c4f1d116d03f6b8c1da4248bb8e022ee3dcde8ee109b04d4940e3926ee4d81e8f3521da2cae6709e312f8e92956daa783a73a932a2b1c94192120b08799c249e66c895c65cbc3f290a27f9928c9c19fb97bccc9b91bf9940ed2bb106418936a830edaa625916d5d48709b046fc754e027011c01e662f837896d0e24ded6d8aba891ef33393b80a16d09222da73c35a2f86ed18fae5e3b44c7866cb671c183136908b630a0d64d49bb463e1da0c29e0edc7662cca20c464e11cadd9bb95e42d03691c04e025039ea47694996da37ea16cb8cb97916c48af219a61bfc5f02fa84931de0c8b448fa13c03302e3a4c417638a72c3250ed28f4c8f2d41641372dc77010b95bb4f330ff07ec68c9ce1752cac94eafa63a92858c6e325d052766795ea39bb709b5cf21a4e9cdd654b4439bd771b844a14442be910485d22b2c6c3ca9a742e12046471bf0f23c210c485caf40be091a213625a6f0e0cdb42654241380c4b2bd5cdae6c2be585ad048942ea4cb86d137257a0c396385d89b90c4335690a42f1682c6cdd4a0771327e4de74769a6389899aaec0cfcc8831cddc7a3b8987543a87b8b8c909447b240b8c9e4b0962812dd8eb89ce6e1330c7a0b193891b6e90e74b9901b6e6402ea2241b6e6a81fa3933d1e640f31627a81d130f47713278d634b5259512351c84903a5c7bd1c89e39131d2dc64daa380c18137285c266bc15e6331c16a2cac3c82bc5780f4263874b8df8ba9b84b1a5b521b891a8985c66238b69360a4e9cdc5d4daea4e9cdde0cb2a58d2be031331cae907eabc4e3298e0b99154f315b53d1c96eb1a785b13d16086e
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_4 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [46,248,118,122,274,210,156,192,134,0,348],0x7fd60ffbc1ff587feb57fd74fffe3ff583fff4ffd75fffedff5f3ffb87ff65ffbd5ffdafffb47fd69ffac0),(pack [276,210,156,192,134,0,348],0x7fd60ffbc1ff587fef57fd74ffac1ff583fef07fd75ffec5ff5c3feb07ff61ffac5ffd87feb07fd60ffac0),(pack [160,192,134,0,348],0x7fd60ffac1ff583feb57fd64ffac1ff583feb07fd75ffed5ff583feb07fd61ffad1ffd83feb07fd60ffac0),(pack [194,134,0,348],0x7fd60ffac1ff583feb97fd60ffac1ff583feb17fd75ffec1ff583feb07fd62ffac1ffd83feb17fd60ffac0),(pack [198,134,0,348],0x7fd60ffac1ff583feb17fd60ffac1ff583feb57fd75ffec1ff583feb07fd68ffac1ffd83ffb07fd60ffac0),(pack [138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb07fd60ffac1ff583feb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [257,191,122,10,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffec1ffd83ffb07fde0ffecbff5a3fef97ffe5ffbd7ff58ffeb07fff1ffee9ffde3feb8fff7bffae0),(pack [200,10,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffec1ff583fff07fde0ffec9ff5a3fef97ffe4ffad3ff58ffff07ff71ffee1ff5c3feb0fff73ffae0),(pack [23,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5abfef97fd64ffad3ff58ffeb07ff61ffae1ff5c3fef0ffd72ffec0),(pack [179,48,141,117,219,252,162,210,78,138,0,348],0x7fd63ffac1ff583ffb07fde0ffac9ff7a3fef97fd64ffbd3ff58ffeb07ffe3ffae1ff5c3feb0ffd7affec0),(pack [60,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb07ff69ffae1ff5c3ffb4ffd72ffac8),(pack [84,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb07ff61ffae1ff5d3ffb4ffdf2ffac0),(pack [135,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb47fde0ffac9ff5a3fef97fd64ffad3ff787feb27ff60ffae1ff5d3feb0ffd72ffac0),(pack [141,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb27ff60ffae1ff5c3feb0ffd70ffac0),(pack [249,252,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fde0ffac9ffda3fef97fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffdf0ffac0),(pack [288,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fdf2ffac1ff5a3fef17fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffd60ffac0),(pack [312,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fdf0ffac1ff5a3fef97fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffd60ffac0),(pack [195,210,78,138,0,348],0x7fd60ffbc1ff583ffb07fd70ffac1ff5a3fef17fd64ffed3ff587feb07ff60ffae1ff5c3feb4ffd60ffac0),(pack [252,78,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff5a7fef97fd64ffad1ff587feb07fd60ffac1ff5c3feb0ffd70ffac0),(pack [270,78,138,0,348],0x7fd60ffae1ff583ffb07fd70ffac1ff5a7fef17fd64ffad1ff58ffeb07fd60ffac1ff5c3feb0ffd60ffac0),(pack [86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff783feb07fd65ffac1ff587feb07fd60ffac5ff5c3feb87fd60ffac0),(pack [118,138,0,348],0x7fd60ffac1ff583ffb07fd60ffbe1ff583feb07fd64ffac1ff587feb07fd64ffec5ff5cbfeb07fd60ffac0),(pack [198,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb47fd68ffec5ff5c3ffb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [59,97,98,81,157,24,276,191,175,160,198,134,0,348],0x7fd64fffc1ff5c3feb37fdf1ffbe1ff783feb77fff7ffec5ff5fbfeffffde9ffadfffff7ffb0ffd63ffeec),(pack [290,191,175,160,198,134,0,348],0x7fd60ffac1ff583ffb17fd61ffbd1ff593feb57fff7ffec1ff593fef07fd68ffad3ffd93ffb07fd60ffac4),(pack [193,175,160,198,134,0,348],0x7fd60ffac1ff583feb17fd70ffbc1ff58bfeb5ffff7ffee1ff583fef07fd68ffad1ffd83ffb07fd60ffac4)] ++ s0.drop 5
  let c1 : ℕ := 0xc61c02376b1a4e71cb0942b5230a984639c19f631acb63765932c7ac2c5cab525951cdd39c875a4eb691b84c517193162376f215a92ca96343430f2b1f05f419f39bcc88e00875441128539b320631867c5f29f95955754472b1b628b69110448f4e70bf66791ef1892738e026deae947015d48825952c6c3561af99716d0b415e36d21cdc96b1ef5a91364eb85082812de9688a076eb326c94175222db225b928758ddb7edc649e34e7380aba42ea4e6adb1c18daa58227e58ca19f510a670eb8b1a1751286ba42ea4e6adb1c18c75631ac2eba549d6d23c355f49f925aad116c8dc25a237089428823a58835e1ab1a5a21861bacf0d99116815f4b2a2c85828b6874b6e12e31718c7599e37096895e347e091c748f0d1d20c418ee91a5c62e316d933c5a241f20e0dea0ff0d609481c785216d1c051e3250a2f91284b32522221b50727799c290b68e02259929265cb6c2598715b490640e3c1c05d4b2c71018163b64a163ad7716094856d21b796164a70e286148b6da43af9d2ce243093768c25b544a757d067c91eb6c2524cba0c81c78382cb18ea2ea631a22290e44816a15f2bb857c7b89cb2376af0237120d110afa378b6908ae4480d91d7e0f90645a21d2e3deb0b3918c495e04a157d22216c8dc244132c4ee71e35962db094283517b419038e4697012db0b008be259b8318c6aea4389d7e0f82c05a21ef4e969cd5b23709104afa4412d106248887868c29e1a47e44137a8ebedd66e11d2c9481fe8f1c18896c5a81760ba9430c5241c576993e26c5793c0188c6f12e4d275b5d1bf46807f83f6e261ab4d8237f0649a916d1c043a4aee36916a43a46ed2d120c81feaf55769e66727595ac6de0eaf083e38087553601d23809688a1b8e42bc091eb528312be8cbc1ac0e2acf5430f3399328603fc666237112088a9a73961c4d5f432318510903831be212111438a46b191d25d964c49b0546f83585a80e2ac688d6c5142e388077066632f3146bd53268df576891e2c68ddaca95f4c486d207faba644516831243fc5906d21640ddc9ce5952be98a248f8df071e6a45b470142d90e134c991281d40f0966ee28b66a51bf23f478548ae32a3d314891b070991312d098f0d66098e0ccc5a02c80baa6a4db47ab91288d75ea1d422a892134c
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [141,48,252,81,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffd60ffac9ff5a3fef97fd64ffed1ff58ffeb27ff61ffbc1ff5c3feb0ffd72ffac8),(pack [249,48,252,81,153,210,78,138,0,348],0x27fd60ffac5ff593ffb0ffde0ffac9ff5a3fef97fd64ffed1ff787feb27ff61ffbc1ff5c3feb0ffdf0ffac8),(pack [60,252,81,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffd60ffac9ff5a3fef97fd64ffed1ff58ffeb27ff69ffbc1ff5c3ffb4ffd70ffac8),(pack [288,81,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffd72ffac1ff5a3fef97fd64ffed1ff587feb27ff61ffbc1ff5c3feb0ffd70ffac8),(pack [141,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffd60ffac1ff5a3fef17fd64ffad1ff58ffeb07ff61ffae1ff5c3feb0ffd60ffac8),(pack [231,153,210,78,138,0,348],0x7fd61ffae5ff583ffb0ffd70ffac1ff5a3fef17fd64ffad1ff787feb07ff61ffae1ff5c3feb0ffd60ffac8),(pack [162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac1ff5a3fef17fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffd60ffac0),(pack [195,210,78,138,0,348],0x7fd60ffbc1ff583ffb07fd70ffac1ff5a3fef17fd64ffed3ff587feb07ff60ffae1ff5c3feb4ffd60ffac0),(pack [252,78,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff5a7fef97fd64ffad1ff587feb07fd60ffac1ff5c3feb0ffd70ffac0),(pack [270,78,138,0,348],0x7fd60ffae1ff583ffb07fd70ffac1ff5a7fef17fd64ffad1ff58ffeb07fd60ffac1ff5c3feb0ffd60ffac0),(pack [86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff783feb07fd65ffac1ff587feb07fd60ffac5ff5c3feb87fd60ffac0),(pack [118,138,0,348],0x7fd60ffac1ff583ffb07fd60ffbe1ff583feb07fd64ffac1ff587feb07fd64ffec5ff5cbfeb07fd60ffac0),(pack [198,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb47fd68ffec5ff5c3ffb07fd60ffac0)] ++ s1.drop 4
  let c2 : ℕ := 0x64e41a2149497253d760e4a1ae6ed13703121d48df919c35a1af99307dc35a7522e438a1bb41af18541a8b903120fca2289742313b18dbcec636f45427a0ec64ba26c87e5114e28119371292e4dd3b00df9e662260e88d19c051be8e5a7a1e662209b01ea43a61d49b057a237c72c0fbb1f03ee5c88e58df84625c80e9a78c4601f70fcb80a37e61259f3274e4a1d40e997220e0e2032618e2396f221d238a13ed3727010d1a3e15d86d41e2c4d62691dc4c9a42e6741dc19304426021d53710ccc30aaea41c17603ce47a222a0e03c8aea3135c68e1011057623973266db27088d0e204dd86b219906caee1c95b601ad1a338096cc8d643116d15d838e0c3a18835c8bc2e41111bd0862189425a37a1be9922d188375d46e0218a12d07e6e00c710c507e2be06855e90965b321c91788723cbd791658c791c80b482f684a57a17b165cb04246acb168ce0c58247013265a883f1d7cb695f446a2cb11781af6d31b6430e86222e90d5e066de0c2ac120c086e1862188b20aec6d31c946b0737afa2cb2bc95e42ec1720b689e10e9075165c83eb9f322c71cb2e42d91283a81d222511043429e10ea074a6793745a84c7835a1a199742420d97314f426408884561ab0749e04c8b8e018683a50908363d36be87190e896a0b6a18538a0e12394c6564587483a61d2786bd3463c31c3a6c2f11ac45d234ad106245cc0e3d1f5c68b442338c7838e31c5a337f05fe4a7627274c364785259a359e107732599dcd6881f93af8c790c41b425392d83a29af0da129c638cc13b992ce3c6b3e45e3d347047716f407e59827731a337f0c7cf0899d1d411543460fc98f8bb08bc78f2d9993ab4646b38319191c0a3e920568887283f0c7193a9d02514d48bb098d16921c917898d1631636bbb8907060c7891a5ec3bb09a56c90c83cf0e1264ee3483f5ccd350e020f4383193a390248218863d07e1c831e53208bc7a6a8854423465c82869efa31e391a2f137ab6699e31e4b98e2098c0751e3cb664313275c18872233ad1063d0603954cb968935244538303a8b442380f2a14d32644211a8bb045b7841c5d8ee9e10e90751e9af4d0e941b063c1d30e90744638e006e22c796d84a95aa37aa384b7d5b2bdf63767723a59cdcec6b2d510967d912dd63a59d7e65c199
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [97,122,219,270,288,195,21,117,84,141,153,210,78,138,0,348],0x27fd60ffbe5ff783ffb1ffdf2ffac9ff5a3fef57fde6ffbd5ff5affeb97fff9ffae3ff5fbfef6ffdf0ffac8),(pack [98,122,219,270,288,195,21,117,84,141,153,210,78,138,0,348],0x27fd60ffbe5ff583ffb1ffdf2ffac9ff5a3fef37fd6cffbd5ff59ffeb47fffbffae9ff5f7fefcffdf0ffaca),(pack [200,219,270,288,195,21,117,84,141,153,210,78,138,0,348],0x27fd60ffbe5ff583fff0ffdf2ffec9ff5a3fef17ff64ffad1ff58ffef07ff79ffae1ff5d3feb4ffdf0ffac8),(pack [219,21,117,84,141,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffde0ffac1ff5a3fef97fd64ffad1ff58ffeb07ff69ffae1ff5d3feb4ffdf0ffac8),(pack [252,141,153,210,78,138,0,348],0x7fd60ffac5ff583ffb0ffd60ffac9ff5a3fef97fd64ffad1ff58ffeb07ff61ffbe1ff5d3feb0ffd70ffac8)] ++ s2.drop 5
  let c3 : ℕ := 0xda472c9d83090da274dc0431eb9c36bae6030917f8b4c30c72a37586d23964f585e417d062da74c7119cdd41725a20d782eadda6d4168463e6ff36b8af53a68320e99b6c2c70604ca4c6131adda82f15ddc401630e9973031c6db4cb3808aec98f8de218863ce203b7a7856c81d236b85d8dae2d30c48b5239747f4cb0b5238e637276577217835e9aa0b494567951e418dca26e342e615d896935416a577145f1bc2ee1ce46211ca5a20d706bce0271a1f4567ca214e9b769b509e18f1906909305f18f11c08d4e020da315861573836d0bfc6129a717f86d0e4b1cb1098845b611bc99727863c6481392b809bda992510884c422db08de4cb93c31e32409c951f89a770137b54428316d8084de1879565a8f21eb2481392b8818a12285109234368f5a3e11e551c626c7ac9204e4af463d4b8810dea2128b20c59b70a4a3e171c91d319221abac902e028f1b80968cc7c23811c08b69d32ca8b4c2ea72a375c6f9bdb06970028bee717301848bfc85c2d139506d23964ec18486d13a6e0218f5ce1b5d7301848bfc5a21863951bac3691cb27ac2f20be83142491a213030a4e986d18ac30a6d7269c8626da18ead19c045c8392c72e93b47fa3e4261b8475f79906bd324ded24687dce4aded3799b6863a992510b36d19ac9c992c85d3c175424687dce4ae0218ea781442e201361e56ea848d0fb9c95c0431d4f02884a2d05f64e106aea879512f89ae6e49f550d28beea875059f28bcc492287ac8f21eb2795baa116c2be6f30da07e4e4ab400da380863a9e0510bd6545a9f54f0c85d4422310fc0c8db629f631bbd64f2b7541890744e6e35c6d30c8d3526241a338094430cb82f94586181f750341803f26273038dc53ec1c52d407503a24671ab417e42e1af5033c1a0c01f96ed36a16809e1a5f9cdde881c5c490d5919b2173e1097c4d737250fa86945f0641ae376915c3567808f206e2db06d33d646f7372517989245063790b9f084be26b9b9287d434a2f8320d71bb48ae1ab3c047910cb82f98443a27258360dbcb90f5926e3c80edea219afa868a10b3eb9ebc8063aa0c4450ed5eaef59af2b75868c3714fb485e6e48ae31248a0c6e6114f0c1b06deb047acad5d0de76f510cd7d43450859f5cf476e3b76640d71eb35e5865c17ca2ccdb
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x39306fcdfe6d78e81b5c35a7174e9c6fa38706819897b5c0074d6d82210666f1e1099ce9eb29c23c188e499ea2f5a32d123871e3389d25d68cb3e39c8839410f59517a0da3945cc6ed074c8cf1c33003769b50b4099727863c6c9ca3ca25d1830c88f1dcc0e269d36e1478cebe1f737f9bad3a63468e591ec3a7374aee38819167134f15cc06122ff3951730dd61b47001d3545e6fe23dc7293c29d33759c993c31e3427c72ca26ce7375dcc2e6445d438dcc0902e209933c22e7075f1ae1d7c6acb465b228be37835c123b8d0b991ca0fc97b16d91e3389c2f13c45bb38206fc612e204d48c24e269e2b9826492342915b61c1035d1bc36d478ce4c725a3e0c245fe1bf58c05e430c5930da0c24daf0a48e58c2436898e46a0f29b5cdedb980c245fe1bfaf005ecb266eb0da472e14851318486d1c40b3e4191c4d3c57304d3d7d16d87040d746f0db424a4581c98e4a30917f86fd6301790c3164cdd61b4a3e472e178831427c26238e1ad50341803f26273038dc53ec5a8233874d3801ac8df0d590631be37996a08b630a59f06b1bdb31d36d0c493522ff0d71204e4a35e2d436c2378b042d40d79c046003799b6a65c9e18f1a0c53c373858227846bcdb679286b18f84544e99b553c235e6d836983a65c81b78dadc04b044718c30c00f44c491ce8422b206fc86b168ca1c109a816e610854c74d515df1e136ab699e037388df11a119a6071b8c7c14422319008d78c96db14fb18de3e07c212f89ad74038e12fa8be3e035e59f28bcc492287ac8f221966f323805d4db4b3e392bc31c50da6517c191eb23c85b3417cc0e3718f1874cb90a2f31248a0c6e41f1688d783a849122b95de6301748de36c23c6da8109a69cdb01d40e995dd5e89e16f6c32c8d08311b8a7da3e0b575a3192cc9635e37f36c53ec6372d40c2857a98e38b972264ca216d80dbc6d6f452242bd0b502d34e9dcc1bdb0cbb9eacf8f2a8e31363d643a635e582478dc40c5091428860be9e1303c78c3a65c845718924506372d40c2a37c98e38b9b616091bc1b78dade8a9a74f08b015e91bcb9b1656e60ded86591a106251666dc1a091c2f76d5c6e8612c477012c80dd683c4e9c6f10c41b442e074e4025cc0da1204e54f020ba86d2ea4a2f0da5cc2e7030917f90c45a672a
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_5 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [257,191,122,10,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffec1ffd83ffb07fde0ffecbff5a3fef97ffe5ffbd7ff58ffeb07fff1ffee9ffde3feb8fff7bffae0),(pack [200,10,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffec1ff583fff07fde0ffec9ff5a3fef97ffe4ffad3ff58ffff07ff71ffee1ff5c3feb0fff73ffae0),(pack [23,48,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5abfef97fd64ffad3ff58ffeb07ff61ffae1ff5c3fef0ffd72ffec0),(pack [179,48,141,117,219,252,162,210,78,138,0,348],0x7fd63ffac1ff583ffb07fde0ffac9ff7a3fef97fd64ffbd3ff58ffeb07ffe3ffae1ff5c3feb0ffd7affec0),(pack [60,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb07ff69ffae1ff5c3ffb4ffd72ffac8),(pack [84,141,117,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb07ff61ffae1ff5d3ffb4ffdf2ffac0),(pack [135,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb47fde0ffac9ff5a3fef97fd64ffad3ff787feb27ff60ffae1ff5d3feb0ffd72ffac0),(pack [141,219,252,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fde0ffac9ff5a3fef97fd64ffad3ff58ffeb27ff60ffae1ff5c3feb0ffd70ffac0),(pack [249,252,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fde0ffac9ffda3fef97fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffdf0ffac0),(pack [288,162,210,78,138,0,348],0x7fd61ffac1ff583ffb07fdf2ffac1ff5a3fef17fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffd60ffac0),(pack [312,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fdf0ffac1ff5a3fef97fd64ffad3ff587feb07ff60ffae1ff5c3feb0ffd60ffac0),(pack [195,210,78,138,0,348],0x7fd60ffbc1ff583ffb07fd70ffac1ff5a3fef17fd64ffed3ff587feb07ff60ffae1ff5c3feb4ffd60ffac0),(pack [252,78,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff5a7fef97fd64ffad1ff587feb07fd60ffac1ff5c3feb0ffd70ffac0),(pack [270,78,138,0,348],0x7fd60ffae1ff583ffb07fd70ffac1ff5a7fef17fd64ffad1ff58ffeb07fd60ffac1ff5c3feb0ffd60ffac0),(pack [86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff783feb07fd65ffac1ff587feb07fd60ffac5ff5c3feb87fd60ffac0),(pack [118,138,0,348],0x7fd60ffac1ff583ffb07fd60ffbe1ff583feb07fd64ffac1ff587feb07fd64ffec5ff5cbfeb07fd60ffac0),(pack [198,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb47fd68ffec5ff5c3ffb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [20,118,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587ffb07fd60ffbe5ff783ffb07fd65ffae1ff587feb17fd65ffaddff5cbffb9fff68fffc0),(pack [41,118,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587ffb07fd60ffbe5ff783ffb87fd65ffae1ff587feb17fd64ffad5ff5cbffb87ff79ffbc0),(pack [160,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587fff07fd60ffac5ff783ffb07fd65ffae1ff587feb57fde4ffad5ff5c3ffb87ff68ffbc0),(pack [98,46,86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac5ff783feb07fd65ffac1ff587feb47fd60ffac5ff5c7ffb87fd68ffac0),(pack [103,46,86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac5ff783feb07fd67ffbc1ff587feb07fd64ffac5ff5c7ffb87fd68ffac0),(pack [238,86,138,0,348],0x7fd60ffac1ff783ffb07fd60ffac1ff783feb07fd65ffec1ff587feb87fd60ffac5ff5c3fef87fd60ffac0),(pack [270,86,138,0,348],0x7fd60ffae1ff583ffb07fd60ffec1ff783feb17fd65ffac1ff58ffeb07fd60ffac5ff5c3fef87fd60ffac0),(pack [286,86,138,0,348],0x7fd60ffac1ff583ffb47fd60ffec1ff793feb07fd65ffac1ffd87feb07fd60ffac5ff5c3fef87fd60ffac0),(pack [118,138,0,348],0x7fd60ffac1ff583ffb07fd60ffbe1ff583feb07fd64ffac1ff587feb07fd64ffec5ff5cbfeb07fd60ffac0),(pack [198,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb47fd68ffec5ff5c3ffb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [181,175,115,99,141,84,312,162,210,78,138,0,348],0x7fd61ffac3ff593ffb07fdf8ffac5ff5b3fff97fd64ffbdbffdaffeb27ff60ffae1ff5d3feb6ffde9ffac4),(pack [295,115,99,141,84,312,162,210,78,138,0,348],0x7fd61ffac3ff593ffb07fdf0ffac5ff5a3fef97fd6cffadbff58ffeb27ff60ffae1ff5d3feb6fffe1ffac0),(pack [155,99,141,84,312,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fdf0ffad1ff5abfef97fd65ffad3ff58ffeb2fff70ffae1ff5d3febcffde0ffac2),(pack [175,99,141,84,312,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fdf8ffac1ff5b3fef97fd64ffadbff5affeb2fff60ffae1ff5d3feb4ffde8ffac4),(pack [96,312,162,210,78,138,0,348],0x7fd61ffac1ff593ffb07fdf0ffac1ff5a3fef97fd64ffad3ff587feb27ff60ffbe1ff5d3ffb0ffd60ffac0)] ++ s0.drop 11
  let c1 : ℕ := 0x99187508f8a087005d047949f3aee20f9442b6c0bb0d7a3c6e1f6f6a1260ca6600da0750eca9c2240874c6247132352cfa389732189222a65cb6610988449e6b668f1d8259137421848d783d11ca4c74dd0e271e3b986234612b3e41c13b56cc713b9862361bacf0280a0c68f2e0051091756631c037f87ade026eb5bc193107c5cc8e5a25e148f7d3b0527d34ca215a30914e4d5f47992d9937706a4c88714b0062822d8749e1c9d3aec90dc63f3384f0c89849448d0e92c12bb8a2f9af0d7968d3545b228be3e21d170017b20f8b54300391848ae2059f22113c31e384c38316a07bb1229891442b46122a2c2be8f325b327d93c2213523a30663046a82f26ec38ab3e4de0931376f0e31438a2e5cb3e52aa78644c24a24687496095dc51791a2130849710291cc483905109e0cecb1e38350d7ae84831a3c8d7842735e41f20e0dff1cb12517306bc6051af46f66bc5ecaee28bc8e046a7010c786247657011c5c6257384d3acc435c6da4e99205b604810f59c954182ff42e1ca8dd66ff2e606fc36947c8e5c2620faded11827da3e0b4659f52f5c8cb7d6d8abc4c9635e4fb18dd4423714e610de3e036b4f99bf9eb2b4659f1ce46bcb196d8a7d86fb0cb835d1e60ca8a96f79c01c8ea087823db66e33395108c483d6a0c0b32bbd3769c25989079e1887718f90783826fe4c790c0dae9910ba9b4857c6eb0c4a0c02ea2d3991bc3083c797121bd6545ee478f1abd05a6e1f6f6ac64eca57b4e1270838b07e59f119d5e2f04442270a65c765aeba6a53a73714e9cce4dfc6d73691bac312c560bac774bde35e136a8be3c66d270fb7b63a11c30ea07454103a11af36da37cb5762b06b5e021eb59f06b0daaf32442437042635e6d8369a0bce281af2c65464b57578b6c63e048e0e931de65c9e1799336e0d09e12f61c95b4c5800e8bc06be8e0c517989265c5f44f08d79418db082f38a06bc5800e2bc394185f42f638323c69bb2da92a4886f0e4f0bcc99b6468424c19483a9924c926502f331d36d26ece4a9924c926502f331d36d26ece4acdb20d4c75442f450b187ad5dea0c234d75d662c56233874d0705cc8f1a7cd6589d35a25ce0330f591af06d0b8f5f70da4c74b2a34b1891c483691be36bbc308ce1d40e9a708e7271741e274c8a95d7
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [212,191,309,48,27,231,117,135,219,162,252,78,138,0,348],0x67fd69ffac9ff5a7ffbc7fde6ffaf1ff5affffb7fd6dffaf7ff787feb0fff69ffae9ff5d7feb8ffd76ffac8),(pack [293,309,48,27,231,117,135,219,162,252,78,138,0,348],0x27fd6bffac1ff583ffb47fde2ffec1ff5effef9ffd64ffbf3ff787feb07ff69ffae1ff5d3feb0ffd72ffac8),(pack [333,48,27,231,117,135,219,162,252,78,138,0,348],0x27fd69ffae1ff583ffb47fde2ffac1ff5a7fef97fd64ffad3ff787feb07ff69ffae1ff5d3feb0ffd72ffac8),(pack [84,27,231,117,135,219,162,252,78,138,0,348],0x27fd69ffac1ff583ffb47fde2ffac1ff5a7fef97fd64ffad3ff787feb07ff69ffae1ff5d3ffb4ffd72ffac8),(pack [153,135,219,162,252,78,138,0,348],0x7fd61ffac5ff583ffb47fde0ffac1ff5a7fef97fd64ffad1ff787feb27ff60ffae1ff5d3feb0ffd72ffac8),(pack [270,219,162,252,78,138,0,348],0x7fd61ffae1ff593ffb07fde0ffac1ff5a7fef97fd64ffad1ff58ffeb07ff60ffae1ff5d3feb0ffd70ffac0)] ++ s1.drop 7
  let c2 : ℕ := 0x32707a2e702205041ca86d174286ec1a1063479832a1248d030b2ca8c2d93c21d7841c10b9872a7105d08e271e3b98246df08cb55b328863c7216ba10c263c64945179868f3d1c8596dce2428309517bc20e0885c0da1240e5535e7105d08e271e3b9814e8a4a51664e419506ea2f7000d7a41272a1af2bc6e62af10d94c60e271e3517884c422a2f66b0f1c4fa6613422784e271e3517bd14426a329141caae6349f17fc8254429e1389c78ca510dd7c2337544220d1000d7ae84af10d94c626bc7138f193cd1601e87002d9ae7079e0f4478de3cc65b04dd0a1bb4be240ccb8b90db01088875418db02409c94bd81ac70126494429924c706d16373198f19c444225c80d6a74ce4b1be6f6b36db60211392874d41821d6d81204e4af0a388c8254434be64e574d8ac3684e11cb16cc7131b42cf989f1e37004d796cd1dd64e06d0b8e48e98cac6c3a65dc701478d67c3683c29e0c42264e3c28874b981b439528bd6ccdeda4bc6f931cb2c18506fce2e22038919c485d5d178097d14cb1e3238119cc341d31891730b90b443952830db41ae6ed1c94dd71be6f6d2f906284fa4112f09666ebb9807e47b932659f26ed384dc21ab478cee671337591a8e26dc21ab478cee6b3e1da0d1a6bcc77784116c6b8e021ab2d9a1bb07d8f1ccb93a6b3e4f0b709c409e11a3478dc4c1ed8e5d25d0789d36e12121b5c9a71ae06ba37eb3136d13c03f21ed392a74cdd63468f1b8983db47c8e5b1a613035c8f1acf88b61ed8352785c4c35c8f1acf88b61ed8352785c4c53aa4eb1a596307d86442f134c7177821244dfc1c558c8c7d45e64c31428306bc8aa58226448b61d13300750e72c5659890debb331c6f6bd65c5035e5b626ee3e0af4240cc7042621132628bde6549a7acb8a06bd33c23387453765804e9acf9bda1d23265d053c2f322762730c0e3711859c99bf71e38f828143a4a2f109a64a44c9e867851f0c981d2109c89945e37b78fb6c58d69e857a13fc3d6dc45823d66934f597140d7a6784670e8dcd4a727655b6478d3765eb0f5b87dbda5b5254910de1c9e17992304a02849832a25c8ba1eb38bc898b6a1eb2473c3cdfc31f5a32cf848676518f9d3483017516a1b603826fe8f1acf90602d420c85d45a331859f20c05a617659892508e01eb
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [286,157,99,96,288,219,162,270,78,138,0,348],0x7fd61ffee5ff5cbffb07fdf0ffbc1ff5b7fef1ffd74ffad1ffd9ffeba7ff60ffbe1ff5d3ffb2ffde0ffac0),(pack [248,99,96,288,219,162,270,78,138,0,348],0x7fd71ffae5ff583ffb17fdf0ffac1ff5a7fef37fd65ffaf1ff58fffb27ff60ffbe1ff5d3ffb0ffde0ffac0),(pack [269,99,96,288,219,162,270,78,138,0,348],0x7fd61ffaedff583ffb97fdf5ffac1ff5a7fef17fd64ffaf1ff58ffeb27ff60ffbe1ff5d3ffb0ffde0ffac0),(pack [312,219,162,270,78,138,0,348],0x7fd61ffae1ff593ffb07fdf0ffac1ff5a7fef97fd64ffad1ff58ffeb07ff60ffae1ff5c3feb0ffd60ffac0)] ++ s2.drop 7
  let c3 : ℕ := 0x57a0da1c40a2112609298ecb3d596abd06d0a0c24687496095dc1b42d50bd89e1191b88144284f67709148ce1d16608930494af41b4283091a1d258257706d0b542f627855e836871028860fa8491af4d506bc61a9af2d9145ee0c5a239186bd5dc30d074ebb906c2ec472c8ce5cc0bcb1353526e01af39186bcb3e2ec1869c8c35e5a32cf8c3435e3931bf90c44813de8da26bc84a240b8803a735ea4ba8bd3525a139cc84dc5061a1b441a967d1e317f874c3684810e9b802e60831af2218863d324125186837e1b4b985ce109f4972342125c4062459f0da14184819921c9568036850621723805cc59f18686d01b4234472e1310c866c22f9c0089738bbe12426cfd2f612d26bcb921e51bf8eca61a1089dc4e9332e2fa17b1384dc01bf19c6bb02207c9a7856085ec3bb2c110dd35e43117320d8a210e9bc946d0e02510ccb96a036844bbd6642c78b523b8d8f2ea2f10ea884f7aa2fa4fdd096cc213106d2f6e851e348dbe1196ab66510c78e42d74299c4c71c68e20517acf45a4783517ad9a42864e110478ee8478531d478ee8626a12318686d0a2129d1494a2c41a7af186ae70211b98cd7a3e0cdd51088763e0368ba113cdc0065e517ad9844083132708823e0b2d78785cae8773039c8da144236c1b408744404f312fc8a0e58b663c294e906291b7c232d56ccf38782117567a22090b5d09f08cb55b33ce0f071f059e888242d742418a1d50ea21d3c2cc8545e61a3cf20d8aef73890a28acf0a36851928bcc3479e39c874565b73890a20c63e064e27f8881ed6172ba1dcc0e72368510c7c0c9c4ff1105d089e663a1105d0ee607391b4288506253a292945a0d03680e8d7d057af0c0b91b56be8db01b4369906276faea89aa3c6f32108c28d418a0c28113fc4417321349ea4e54309110267091c78513506323e05b9baa088165a7955178875c0061a7af0844f0a64e1104d7a3e025f5178875236f8465aad99e7050259e888242d7427001869ebc21127f9dd89da78331d4d7945e21d7001869ebc21127f9dd89da78331d4d7945e21d29d1494a2ccae20d51e6e6106a36ba6eeea8a21ba1478ec1271336b86fc8d49bbbaa2886e851e3b049c4e1ba4f345807a1c00b6679c09a4c9c1e8b9c088141072a1b45d089e68b00f438016ccf38
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x20fcce31244351a336b9e0c6124ddcce2638b464c9acb0b9031c51587ecb723aa1ab4cb134f5d436c05a2ba842262711582e858c0ba16002e6b6c16085d9322da62da0c483689a76d24cb13348340b416302e95d483e05cdb483124d3867eba91bc21105da100444220b698aee5b41893698daa42f2113690da67391ac57502d0f06626bc2d66275059616d0b5147a5821721659498392b698b905b438bad183a4dac0cfc1b312109822b0c49e00b041891bf43a4f278e19bc433e5c87858c783a61d43a6ad9968c9c0c48312d38189063e42f8336e001af0af02c631278592450c41d10cdb80239474da3d8750dd459f30d3c2c92219b83631356ccb46160264d89a4193893c00b2adc27900d78e9a199378cc80e9a9c0253b809e00b448e195ec31c6fe45f12cd8970641892d999643121af6249e16c4dc48066db5cdb036f5779154b041089b6c9029e24c89f44eec6183e7b7b46471c74c8c7c1eb27975178875b88f2757a084534c1c50e897b0c305ec71007143851c74c8c7c1376af40e8c71ccc0a2f10ea25deb224c1251e5d1552265822d18e9273a904a885e64211246874abb8a212842830c991f0517887595c84f7c232be6391e130d0745b89215330193115421d0e92c1044020a583dcc063ee2090b48254428974248bfc3a61b470018690c431eb9828305fe85c37586fce541bf2e61bfc3691cb50499806242ff0e986d0ecb47964e074c368b444f0a82138472aa4bcc610b86ff2e606d0dfe47b0dfa7d239683178787508f835e0ea119ce2ef5959f380a3801c12e61ba86bc61a8f1acc55e24d939ca79a0bc9a644b9d248ce9d30ba8b4c5a374190998686d01d40e992d094461a10e97b145e5d81af0b10580dac98e17b26386eb4c89bacb981d30e8cc610c4f1e98c387d0907390c71bac31306a59f57702ecded125186a38af586f6a25ee617385060bfd0b847b0df9ca8b9821d37586d0b2a31f39c9bfcdd6b07577dce0b983683265d5160e1e84e158260d82208e51bace2e6ff23db700dfe85c4f3437512e84f8e5bd6449824a3cbcce1e04b3d10eb8305a8b463a4c825442cfd1e5478c4222d40e92885e10a218f1a8bc43acae427a25d9388498521bb15e81d28e389304945087102bd06d0a0c24687496095dc1b42d50bd89e1
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_6 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [20,118,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587ffb07fd60ffbe5ff783ffb07fd65ffae1ff587feb17fd65ffaddff5cbffb9fff68fffc0),(pack [41,118,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587ffb07fd60ffbe5ff783ffb87fd65ffae1ff587feb17fd64ffad5ff5cbffb87ff79ffbc0),(pack [160,314,143,58,46,86,138,0,348],0x7fde0ffac1ff587fff07fd60ffac5ff783ffb07fd65ffae1ff587feb57fde4ffad5ff5c3ffb87ff68ffbc0),(pack [98,46,86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac5ff783feb07fd65ffac1ff587feb47fd60ffac5ff5c7ffb87fd68ffac0),(pack [103,46,86,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac5ff783feb07fd67ffbc1ff587feb07fd64ffac5ff5c7ffb87fd68ffac0),(pack [238,86,138,0,348],0x7fd60ffac1ff783ffb07fd60ffac1ff783feb07fd65ffec1ff587feb87fd60ffac5ff5c3fef87fd60ffac0),(pack [270,86,138,0,348],0x7fd60ffae1ff583ffb07fd60ffec1ff783feb17fd65ffac1ff58ffeb07fd60ffac5ff5c3fef87fd60ffac0),(pack [286,86,138,0,348],0x7fd60ffac1ff583ffb47fd60ffec1ff793feb07fd65ffac1ffd87feb07fd60ffac5ff5c3fef87fd60ffac0),(pack [118,138,0,348],0x7fd60ffac1ff583ffb07fd60ffbe1ff583feb07fd64ffac1ff587feb07fd64ffec5ff5cbfeb07fd60ffac0),(pack [198,138,0,348],0x7fd60ffac1ff583ffb07fd60ffac1ff583feb07fd64ffac1ff587feb47fd68ffec5ff5c3ffb07fd60ffac0),(pack [154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb07fd60ffac3ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [274,153,67,20,229,27,162,84,154,0,348],0x7fd61ffad7ff597feb07ffe8ffac1ff5c3ffb0ffde5ffac9ff7e7feb87fd60ffaefff783ffb57fd60ffec4),(pack [198,67,20,229,27,162,84,154,0,348],0x7fd61ffbd1ff593feb07ffe8ffac1ff583feb07fd74ffac3ff7c7feb87fd68ffaefff783ffb57fd60ffec0),(pack [213,67,20,229,27,162,84,154,0,348],0x7fd61ffad1ff593feb07ffe8ffac1ff583fef07fd64ffac3ff7c7feb87fd60ffaefff783ffb57fd60ffec0),(pack [80,20,229,27,162,84,154,0,348],0x7fd61ffad1ff593feb07fde8ffac1ff5c3feb07fd64ffbc1ff7c7feba7fd60ffaeffff83feb57fd60ffec0),(pack [86,229,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffec1ff783feb07fd65ffac1ff7c7ffb87fd60ffaefff583febc7fd61ffec0),(pack [97,229,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff58bfeb47fd64ffac1ff7c7feb87fd60ffeefff5c3feb57fd61ffac0),(pack [295,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffac3ff583feb07fd64ffac1ff7c7feb87fd60ffae7ff583feb47ff60ffac0),(pack [306,27,162,84,154,0,348],0x7fd69ffad1ffd83feb07fde8ffac7ff583feb87fd64ffac3ff7c7feb87fd60ffae7ff583feb47fd60ffac4),(pack [39,162,84,154,0,348],0x7fd61ffad1ff583feb27fde8ffac1ff583feb07fd64ffac1ff5c7feb87fd60ffae7ff583feb47fde0ffac0),(pack [48,162,84,154,0,348],0x7fd61ffad1ff583ffb07fde8ffac1ff583fef07fd64ffac1ff5c7feb87ff61ffae7ff583feb4ffdf0ffac0),(pack [60,162,84,154,0,348],0x7fd61ffad1ff583feb07fde9ffac1ff583feb07fd64ffac1ff5c7feb87fd60ffae7ff583ffb4ffde0ffac0),(pack [198,84,154,0,348],0x7fd60ffbd1ff583feb07fd68ffac1ff583feb07fd74ffec1ff7c7feb87fd68ffac7ff583ffb47fd60ffac0),(pack [210,84,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583fef07fd64ffec1ff5c7feb87ff64ffac7ff583feb47fd60ffac0),(pack [96,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff593feb17fd64ffac1ff5c7feb07fd60ffbc7ff583ffb07fd60ffac0),(pack [156,154,0,348],0x7fd60ffbd1ff583feb07fd78ffac1ff583feb07fd64ffac9ff5c7feb07fd61ffbc7ff583feb07fd60ffac0),(pack [162,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff583feb07fd64ffad1ff5c7feb07fd61ffbe7ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [118,248,160,137,212,84,65,314,143,58,22,155,238,86,138,0,348],0x7ffe0ffac5ff79ffff27fdf0ffbe5ff7ebffb37fd7fffef3ff79ffffb7fdecffaf5ff5cbfffd7ff70ffbc0),(pack [117,65,314,143,58,22,155,238,86,138,0,348],0x7ffe0ffac1ff797ffb07fd70ffac1ff79bffb27fd75ffee1ff797feb97fd6dffbddff5c3fff97ff60ffbc0),(pack [194,65,314,143,58,22,155,238,86,138,0,348],0x7ffe0ffac1ff797ffb87fd74ffae1ff78bffb07fd65ffee1ff787febb7fd6effbd5ff5c3fff97ff60ffbc0),(pack [269,314,143,58,22,155,238,86,138,0,348],0x7ffe0ffac1ff797ffb07fd70ffac1ff793ffb07fd65ffee1ff787feb97fd6cffad5ff7c3fffb7ff60ffbc0),(pack [60,22,155,238,86,138,0,348],0x7fd60ffac1ff793ffb07fd64ffac1ff783feb07fd65ffec1ff787feb87fd6cffad5ff5c7fffa7fd60ffac0),(pack [29,155,238,86,138,0,348],0x7fd60ffac1ff783ffb07fd60ffac1ff783feb07fd65ffec1fff87feb87fd68ffac5ff5c7fef87fd64ffac0)] ++ s0.drop 6
  let c1 : ℕ := 0xe889b14421fa39b8d616f0f22a419d48e54dc27835cef124b6c6e11dcd89f33a0fd87e9e0d73b0e99930948dc21db5cecb686403afdced718b6c2381630888b082110b5cdaa1790e8adb0ee67233e20d19eb333ab9c9c6588c8850e2874511443198d315989b0a40e9866863c1d12520d707901d199d07e66741fa1a33709c00dc266a9290e547251732669e427178e01bf46241d24c91bc60c035662b07e5e0d7310ea1bf43a641b16a4c806b15d43a84c808ad0669964c803fcf126231258dda2bcaea22586b13209965cc507016336c906eba8dc20c29158ddb5d20fda22a91507c2384c81e246d91c10c360e0dd61ac06d1c504d98dfc6f85af4990ff41f08e13207891bb4dbc1862bd32c8c50e0c6591e5475531a1a34ce061a72383e3c1989b8929960ea88ac1fea4087f836937125d277d37931a7064c6a0e06ee62786d08886eeaea264c5cc8be0ff3831b84f5726edd5496c8d064fd1fe67506099c4c78ee635646812d83f533c6e136b8e541f90fbb708ea04ba3094cb9b5d737a41c181b857318f18d70e4a1d30e8b69a6350982d45ce430f1da799b80894e5a116a4261b848be8f192ce42ecb1baa87f91d30a525b36b888349d99c62405a87731ab38085cd32862696a0b40441c48110712133a47b380a6a84702d416803f73281a3313cb20c4c20d90608e15d462b313cea148398ec7bae6231c2bd0b908e0e2841f106e8f4da620d95e85cd31a1ae26bc3f4e021752c12be83561a319020c07735c626bd7186403928ba83f21fb0fd1938770b666d307ee6711bd36c91106b09bb99c4c72658da499726bdb4c5b44d78c7a0e0e02388d75134c9af577b724ddd1c783031263746fd98e0ba9c507523952734e6ef254ea8630af8b4639bcc803181c20e8b6b9b854803a947863c21d118f264d68c2ff6d711583844560e131f0e221d1a400ba898e20d1ac26ee6401c28f0abc03a218c63e164e3c22ff0e01bf58f84488e10c785d533898e1b520f81fe4f1b8306b93524de180aba8dae2d04c795e05781da4c78a048341db38086bcb4620fc288e58f078321b6c2ec2c120f9064e967235a36240b261b42c62bc0af89934c9a0d0578163a3c4d486bc42f4c995f189642faee278f120f0916bc1f13266da2c636916a84d97848b5c5a2af0
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [100,214,29,60,98,160,286,86,138,0,348],0x7fd70ffac1ff5c3ffb57fd64ffec1ff793ffb37fd77ffaf5ffdb7febd7fd69ffaddff5c7fff97fd65ffbd0),(pack [124,214,29,60,98,160,286,86,138,0,348],0x7fd60ffac1ff5c3ffb57fd65fffc1fff93feb17fd77ffed5ffdb7feb57ff78ffaddff5c7fff87fd64ffbd0),(pack [173,286,86,138,0,348],0x47fd60ffac1ff583ffb47fd60ffec1ff793feb07fd65ffbc1ffd87feb07fde0ffac5ff5d3fef87fd60ffad0)] ++ s1.drop 8
  let c2 : ℕ := 0x42e36b8af50724c995ea6408d64dcb708af4da61735cc458c19f62b2359b4c1d11af41c1b4c98f84005e4b2058c20c26698ace022522e30c80b6c1733159b4c41baea313589b1e36d80b984004c931f29044be3a870017b1b6044a1731770aecc4d300058c861890173226083c35883f313468c2d41ab0d18bb89936268d5868c9b95b317703d648d2d41c95bacc4d0cfb6c31202e62bb62806b95e46d21dcc3fcc4f41c4191326838392b6c109435e39290c03a2b442d441f8aec2e6626c72a37a88a99736c1b5c2e662b0d620c8f011a33758c3133a27812cce5431c1c80b99c18b46af42e41e6749d27813fc68c77347e2391c00dc23a81cdc3107260dfcce2634e283a91d35c5107262b3160ea474d627cc683f475f18e074d96531a98d0d7989a6141af51f568d8922c7a1b9630f0a1af3698c00b445c63800c2826d44511f83a6c4f46a38002ec58f21952a4da6cea66c1d368fac560dfdce8830674240b13ee744181af313c639060162391a38131c38bb6b06255dc2e662402f2aec4dccc6933499341c1c95326da6793a0e1e9b0a40e8874d114600596106e69c9bc5aa07455e82e684036c10707254c9b69a12106c8e542903a21d3445180165841b83226f0afab540e8abd05cd0806d83361e1a85c3951ca891b5d42da0c4a37a99137686168ea19f9901b65b4c1866593802381080396311883217920f95f2638b4618e4c6b120179780abc20c8c4d18e074610044121110886381d14c8b6989e10802c61104dfa6d5aea1110638e0046722b8bb931a57c4c7189906078312346bccb26278c703a6b2c36ab69a3804ff18e222886217998d315b1244ed18f074c336c4f1893c04b689964c785e433707e8f8313ca047bb8f82e48400442627c329c045dc4dc874cb2aaf1574e241b4c7250e9b808b68f0b2182cb21485ec8f18d7968838485f2655c008ce30d26e6bb98902250d7968c2e62bd0d7094906678931586b83587b511c1c044a4b9887449487251731290ea0c4d98f106db5c1fe0e98c783a24a439515e98ac88a1ae0d60dbc1864c8b13d0b90bc0fd07f9e241856eb07f86b035c2522214bb23aa3a819813be4a48dd9c95e2418637690c42f331aaea1b68b181798321e543a2f2247b0f38c994833919e55e44725b9cc1915e0e0c
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [124,193,122,210,3,250,84,257,214,162,48,78,154,0,348],0x57fd61ffadfff5c7fff07fde9ffbd5ff5bbfff07fd75ffbdbffdd7febdffff5ffef3ffde7fef6ffd70ffec4),(pack [236,3,250,84,257,214,162,48,78,154,0,348],0x57fd61ffad3ff587fff07fde8ffad5ff5affef97fd65ffbfbff5c7ffbd7ff61ffaf3ffd87feb6ffd70ffac4),(pack [29,250,84,257,214,162,48,78,154,0,348],0x57fd61ffad1ffd87fff07fde8ffad5ff5abfef07fd65ffad9ffdc7febd7ff61ffaf3ffd87feb4ffd70ffecc),(pack [100,257,214,162,48,78,154,0,348],0x7fd71ffad1ff583fff07fde8ffac5ff5a3fff07fd65ffaf9ff5c7fef57ff61ffbf3ffd83fef0ffd70ffac4),(pack [212,257,214,162,48,78,154,0,348],0x47fd61ffad1ff583fff47fde8ffac5ff5a7fef07fd65ffad9ff5c7feb57ff71ffbf3ffd83feb0ffd70ffac4),(pack [238,162,48,78,154,0,348],0x7fd61ffed1ff783ffb07fde8ffac5ff5e3fff07fd64ffad1ffdc7febd7ff61ffee3ff583feb0ffd70ffac4),(pack [192,48,78,154,0,348],0x7fd60ffad5ff583feb47fd68ffac5ff5a3fef07fd66ffed1ff5cffeb17fd61ffac3ff583feb0ffd70ffac4),(pack [84,78,154,0,348],0x7fd60ffad1ff583feb07fd68ffac5ff5a3feb07fd64ffad1ff5c7feb97fd60ffae3ff583ffb4ffd60ffac4),(pack [192,78,154,0,348],0x7fd60ffad5ff583feb47fd68ffac5ff5a3feb07fd66ffad1ff5cffeb17fd61ffbc3ff583ffb0ffd60ffac4),(pack [84,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583feb07fd64ffac1ff5c7feb87fd60ffac7ff583feb47fd60ffac0),(pack [96,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff593feb17fd64ffac1ff5c7feb07fd60ffbc7ff583ffb07fd60ffac0),(pack [156,154,0,348],0x7fd60ffbd1ff583feb07fd78ffac1ff583feb07fd64ffac9ff5c7feb07fd61ffbc7ff583feb07fd60ffac0),(pack [162,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff583feb07fd64ffad1ff5c7feb07fd61ffbe7ff583feb07fd60ffac0)] ++ s2.drop 6
  let c3 : ℕ := 0x2e63c14dd645b575070531a2bc4c787163771bc575116c3a2dda22dbc20de26ff2349151e0a3208f1d7d23964dc9973c146407138e5ad106bce023c108813e6b9cafa1730b683204f987043a2dfa5a216a06bce0246b0c40382f0518957d290478539ea7cde029d339ea7e5c04ca2b9786b4b98f0122d9c4cdfe45b2218c29e705cc8e49bc55d45c8389a63dc04b46444318d0e0c917af1b5086418c4c6c258af874d0e3b69131b1cb3820633120f08aea4cb03567040d5ccba0e0dda18f0ba993672a63ba6ef1209940c62650e089950d5cc81bb431e1754ce26385b25835ce5398b1937f2c1d5df1c6625a65b1206eb0d92c80dd44a762592cd6401b20b905d535189037f8be189642faef1d4932c6eb0d92c80e2e31f62592cf1201b237fe2485f0c4d41b110d8964b338990bde026d52351070dd6b1b98d0b1857d35e4f09c4c8838902e63c0596a6eb0bac1b48d41b20d792509230617874d7a190f039ba19016d95d4706107058cda86d406c9b5705e0ea1ca931edab1622c2e6345cc83091a8364da81624d793c35d47062db058c17971b1980f065cc3b290888d41b20d7b6a05885cc2e64d7a190f03375cdd0c815d47062db16cc46a82f1c4db561b27809c4c86b35e5b636a0daa2c64cd264d0906ea37031283421ad4181c5c5d85f40d68bb1e9a1ed9ba090ce468ce11cad11c688f61c83d2d40a38e31f1929bf8f7d5b32ba435cf1e2dcc719c40b195989b7835c9942e2ad40be81ae7a691a9090f082521900c4947c41ba1245b2f1f2112634db26de6e49b543426d9418110c6b03464de910c34283036cb69906c443175388099a1ed0f591593a61ed0d7269de4e61a6e238a0ea4f0478507adf271ed46b06b9e3d1c357787acb8ec9e26c858c35f1c2b9b90d437e1f90fbb1a537a4a7108d1f66bd73771047083da3464d3d228e4ab6617c41a8c28c4d1af0d706b0f27783221535e35c1b41b485b28850df5748c4873a16bd74935e4183693c248846de221a0c1b6105e41b110d0782ea17c163a0e46ed16a4cf1376b0883831358ac9065a20d61b58b6c1ab1dce0c02c662b57818ac58c71431308ba7506278704b20b085b306fe0c147d20c57526354822599c01e4f32046b41829044b346b17b117c4b3625e241b4c2e64d79245c05064
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x22c26a038a9952db1c1030a2d41692634e261da0ec4ce663b7402c6ac798c573336a419d8a66d90e987498eedaa99c0b50e24e1f0c2a6a2e5ec773301c103b41d84d49c4cb1ab1e625d21594471343a87683645bbb97b2893502fd2ec0744e701c123e87683b0c4b0c3b79ae7c1d85a32cb960c9b9378a65d6cc71365116e46d088a83fa74c30e736781b798dda1d28e5577960cde6376ac19e1cb064cb87683b0b2e20d87508611e3711274cb72c4ba42c725334aee37f91f0e26aee99151f4bb0a2b8f198683b10c86512d103b41d8376a65c3a41878f19bb43b0b0678607609b23d07862c1abbc57a17f8671e10f6b21941886404dc66ba2282ecf0157536a26511be8e5b7693a6f067b9dcf2650da878097223964a938b916e3dcda8b9f2cb04006011a28e403a81d37a207f891e9080c3323c5a31da4259c48edf4996461bba67230a7a3dcbc3b07274452cb1e1072c4f008903f0dda0ff17221070b85960c29bb45c83c2923cb90f0d59627a0e9222085c2cb0b907854e98c28b689e88df5cf21070b623596818a2b5416322286381d12efa6a88f91ee0e2c28d322b3e50292ccaf818c16a3768af818c16a1c4d67cf088322cb692e48f6e12220b1a41f0bca221115892626dcd9b4845b190116d3546f12ee07e509f1bc427a0dc5fe59382f2ba961019858397615de85da4c99283124430fc8c7cbb01bf7829bfc5ce47026e116cbb84e27a397715e088a83217d1bb484f17f96e66bc4e226e1bfde971c982f3c145fe8300c3dce8b461bf221a63488641f4c7b83193c84b21120de0bc46a4248b9c83b47d6d5a6548637364c68b51b56dc9221b83193caea7871bade101751690b18bb148c5158c718985cc78095e058cc4722c1b810941871692d10dfe83e163263c2f65cc36905ec5a45762ec376a170dda6d24c815e13382bb0b4907032037f8ea874935eb9d4725b56dda59f116d354312a4b91f5c048882e642d91101d321705e6e745dc7011cb23927135754c716a85cc7a3bc15bb4f6b3964ca0b98c9e59616a0b681f9626874c62549959f3d1e0f91be780ad11e8e727b97a785e8f07c4cac192396b44247ad9a16cb3e2d437a07548f446b376b11830a2da1bac35aaea4c7bc04dfe5cc782a8ac97898e78287048f91bb57527cc9786eb
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_7 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [274,153,67,20,229,27,162,84,154,0,348],0x7fd61ffad7ff597feb07ffe8ffac1ff5c3ffb0ffde5ffac9ff7e7feb87fd60ffaefff783ffb57fd60ffec4),(pack [198,67,20,229,27,162,84,154,0,348],0x7fd61ffbd1ff593feb07ffe8ffac1ff583feb07fd74ffac3ff7c7feb87fd68ffaefff783ffb57fd60ffec0),(pack [213,67,20,229,27,162,84,154,0,348],0x7fd61ffad1ff593feb07ffe8ffac1ff583fef07fd64ffac3ff7c7feb87fd60ffaefff783ffb57fd60ffec0),(pack [80,20,229,27,162,84,154,0,348],0x7fd61ffad1ff593feb07fde8ffac1ff5c3feb07fd64ffbc1ff7c7feba7fd60ffaeffff83feb57fd60ffec0),(pack [86,229,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffec1ff783feb07fd65ffac1ff7c7ffb87fd60ffaefff583febc7fd61ffec0),(pack [97,229,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff58bfeb47fd64ffac1ff7c7feb87fd60ffeefff5c3feb57fd61ffac0),(pack [295,27,162,84,154,0,348],0x7fd61ffad1ff583feb07fde8ffac3ff583feb07fd64ffac1ff7c7feb87fd60ffae7ff583feb47ff60ffac0),(pack [306,27,162,84,154,0,348],0x7fd69ffad1ffd83feb07fde8ffac7ff583feb87fd64ffac3ff7c7feb87fd60ffae7ff583feb47fd60ffac4),(pack [39,162,84,154,0,348],0x7fd61ffad1ff583feb27fde8ffac1ff583feb07fd64ffac1ff5c7feb87fd60ffae7ff583feb47fde0ffac0),(pack [48,162,84,154,0,348],0x7fd61ffad1ff583ffb07fde8ffac1ff583fef07fd64ffac1ff5c7feb87ff61ffae7ff583feb4ffdf0ffac0),(pack [60,162,84,154,0,348],0x7fd61ffad1ff583feb07fde9ffac1ff583feb07fd64ffac1ff5c7feb87fd60ffae7ff583ffb4ffde0ffac0),(pack [198,84,154,0,348],0x7fd60ffbd1ff583feb07fd68ffac1ff583feb07fd74ffec1ff7c7feb87fd68ffac7ff583ffb47fd60ffac0),(pack [210,84,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff583fef07fd64ffec1ff5c7feb87ff64ffac7ff583feb47fd60ffac0),(pack [96,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff593feb17fd64ffac1ff5c7feb07fd60ffbc7ff583ffb07fd60ffac0),(pack [156,154,0,348],0x7fd60ffbd1ff583feb07fd78ffac1ff583feb07fd64ffac9ff5c7feb07fd61ffbc7ff583feb07fd60ffac0),(pack [162,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff583feb07fd64ffad1ff5c7feb07fd61ffbe7ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [86,46,118,141,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffd7affbedff793fef47fd67ffec9ff5f7fefb7ff75ffad7ff79fffbc7fde8ffbc4),(pack [62,118,141,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffd7effbedff593fef67fd66ffec9ff5f7ffbb7ff75ffad7ff59ffffd7fde0ffac0),(pack [195,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffdfaffbcdff583fef07fd66ffec9ff7c7febb7ff65ffac7ff593ffb47fd60ffac0),(pack [306,24,135,192,156,210,84,154,0,348],0x7fd68ffbd1ff593feb47fd7affacdff583fef87fd66ffecbff5c7febb7ff65ffac7ff593ffb47fd60ffac4),(pack [141,135,192,156,210,84,154,0,348],0x7fd60ffbd1ff583feb47fd7affac5ff583fef07fd66ffec9ff5c7febb7ff65ffac7ff593feb47fdf0ffac0),(pack [153,192,156,210,84,154,0,348],0x7fd60ffbd5ff583feb4ffd78ffacdff583fef07fd66ffec9ff5cffebb7ff65ffac7ff583feb47fd60ffac0),(pack [267,156,210,84,154,0,348],0x7fd61ffbd1ff583feb07fd78ffac1ff583fef17fd64ffecbff5c7feba7ff65ffac7ff583feb67fd60ffac0),(pack [192,210,84,154,0,348],0x7fd60ffad1ff583feb47fd68ffac5ff583fef07fd66ffed1ff5c7feb97ff65ffac7ff583feb47fd60ffac0),(pack [96,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff593feb17fd64ffac1ff5c7feb07fd60ffbc7ff583ffb07fd60ffac0),(pack [156,154,0,348],0x7fd60ffbd1ff583feb07fd78ffac1ff583feb07fd64ffac9ff5c7feb07fd61ffbc7ff583feb07fd60ffac0),(pack [162,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff583feb07fd64ffad1ff5c7feb07fd61ffbe7ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [115,29,137,118,160,86,39,162,84,154,0,348],0x7fd61ffad1ffd83fef27fde8fffe5ff783feb2ffd65ffaf1ffddffff97fd68ffaf7ff58ffebc7fde4fffc0),(pack [136,160,86,39,162,84,154,0,348],0x7fd61ffad1ff583feb27fde8fffe1ff783feb07fd65ffae1ff5c7fffd7fd60ffaf7ff583febc7fde0fffc0),(pack [173,86,39,162,84,154,0,348],0x47fd61ffad9ff583feb27fde8ffec1ff783feb17fd65ffbc1ff5cfffb87fd60ffae7ff583febc7fde0ffec0),(pack [212,86,39,162,84,154,0,348],0x7fd61ffad1ff583feb67fde8ffec1ff783feb07fd67ffbc1ff5c7ffb87fd61ffae7ff583febc7fde0ffec0),(pack [118,39,162,84,154,0,348],0x7fd61ffad1ff583feb27fde8ffbe1ff583feb07fd64ffac1ff5d7feb87fd60ffee7ff58bfeb47fde0ffac0),(pack [198,39,162,84,154,0,348],0x7fd61ffbd1ff583feb27fde8ffac1ff583feb07fd74ffac1ff7c7febc7fd68ffee7ff583ffb47fde0ffac0),(pack [214,39,162,84,154,0,348],0x17fd61ffad1ff583fef27fde8ffac1ff583fef07fd64ffac1ff5c7febc7fd60ffef7ff583feb47fde0ffac0)] ++ s0.drop 9
  let c1 : ℕ := 0x4d532c0e58b664caad5132773a787a25abbcb444ca867030b2034c6090c472c8f901a6a08f88bd66ba6a83a92034d55cf8c3447a7a6b2893261d46ee36a83a61d2190472965c9f926c876a3b68ae8e4a668ee2331830472abbc57610f3d34dd4b08b99aba8b4c88a3c2a2a160c83057547159602376510d14c025ed4e6b19989a83057522a043e8a810f07693543430ed5d55eb2785626a8c9410f606258b50b0532223e1bfc8f42467ac87609b245b8edc2e140e7132c74704afa5b262586304ae7134c6b11d8eef0b4d426a1350455221c17885cb064cb87459445b92e627e43a41d1aef328865e1d80e907156a81d423d273532a1c52372d106401d16514729334a5131b96e53f21d864516e46de8e311057846f69d5267b3f5bb91bcb9e27e4b721d8582a83214b4800e9c728750b645a317b03b0f4d6512d123947836f326b535a1d30ec281d8962e4834acfc8d21d812f89696ccf4b2ec1c41bb81d88e557742f29c038a16e43a974041787455ea1d82210cc562e19c8349c50b721d45829635c451c94d43c788dc2d42c716099441bf82f26683b15de5a21638e2687523e471486e87521b91f03b41d87914c98e26b1e21bb14c8ab1cb0e88c4188e9a838215e20bc5b2389a65160c9a80c3cc71e169b94cbbc853763a84dc8b90336dac65120d505f1ee4dd17b0bb81d32bd106d37432058c0875ee70902ee07618ccca25208706e5e5b9417917663931c417917532f0902ec17b03b01d28321b59b5431c0e8dd051ce46e461abc1e882ff7912d1139e2ff0c315f08621855a242143a845d2d08b505fe6d47810c808f83208e4a64caf506418e2ba83a42fd2dd8e10836b447910bfc3a81d317e9c50b721d40ea074c6402ffaef06723942f7785ac198ca5b22ec1731e710600e941a95d41d10cd0be45a81da0ec1c4d3282d423506313281874c690b88f43310ec2d5dbd247d8de11b868a5954289b648f4f091a28760e7a47d0c2c7258961790e9075031842e18f312cdb22d47110c803a684b5789654b1ab1e17fb6ad19ef0e65111e830a17941cbc2533431db9d9c4cb76b084d497d0bd8713b9796345a4431425a0e5b562d2168623c8f588f23d1b6430aaea2caa33d186b1923d2bc4b1c1852bd5cccda898d36c8b505fe9a842e96d540cc6b
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [122,29,60,48,162,84,154,0,348],0x7fd61ffad1ffd83ffb07fde9ffac1ff583fef07fd64ffbc1ff5c7feb87ffe5ffae7ffda7fef4ffdf0ffec4),(pack [40,60,48,162,84,154,0,348],0x7fd61ffad1ff583ffb17fde9ffac1ff583fef47fd64ffac1ff5c7feb87ff63ffaf7ff5c3feb4ffff1ffac0),(pack [41,60,48,162,84,154,0,348],0x7fd61ffad1ff583ffb0ffde9ffac1ff583fef07fd64ffac1ff5c7feb87ff61ffaefff583feb5ffff4ffac0),(pack [312,48,162,84,154,0,348],0x7fd61ffad1ff583ffb07fde8ffae1ff583fef07fd64ffad1ff5c7feb87ff61ffae7ff593feb4ffdf0ffac0)] ++ s1.drop 8
  let c2 : ℕ := 0x36b907858819c3698598af66d86ee10603384180ce3770b6cb1e57505d71209a941f2128dfe5ec105a8ae0ff1dc22e95f0e0299720f1b49e10706380b7729024580e8a65c3a499763bc71d1ac6ff2ec21283a6320991994d32e1d2b97c85438a9900e9084443af088dd265cdfe3200e8b288b6cb1e18f0b490666d21631c04b6c2c61694d0430a9a83690b405a4185784314c5f21da0e9a651e1173336a26a18a6f0b2db2c19eb27139af5cf89c50b89af3c2069665e1e8576e646ca27be89a5eb2b446ed15f48631ce65116d5e3c5f42f6163a63047a17fa359e9b1c018f86f93c2f0817fa0c8b04ca24d4b2c239c57d4d4b6a139899522c473a6325bb3753ce8a0057d0ce10c5072f733b2cd7a90af086d418ec4b42ff17ebc79b50aeaa3b06150641b27a6b6a1e1cc5379111f238b1bc17ea39ca008f32d19c508b66d824707521531db632c6f05891bc20da64db52aeb706c7385fe21122c16d433871423e116de9a57a23e07510ba9a87ac97d2e7573e5988c2cc6ef3822d91616cd22a109dce9410aea2219639e115db425c76d892f383899bfc8f8dda3763750b0458eaec32c0f3cf9347e1f3cdb18a01c90e389fe3a49a609191f824326e4c99738af316015e8dd8f21221265c3a8da8625e241e002f98488968da819c4c6c7069566534fcb14e4061d44ca0b48aec2c46d43881e026eb98c312f12108523e0752630c53172061e0e03da2fa4370c28b2058c1c5cdff73e4fc8db112c73ab9bc2e0be86ff23e123863a7266583e4d3548f34739400f766511d19975c8c5008e73ce0f9f0a986489c84fc51412c0e8ee7d32727752049da4cf1d20c8119ca411253e4dc8c35e7115cdcaf441e28b097ebb67653b7a65667331d510a359c443924dd0744bb8ca21d407614823a82ee4725bb85ec4c807459445b94dda668bd83900e9cce4a0c48e6330bfc5fe2fd17cdd5868a6d40c2cd05ec09a85b32bcce2f32830047015d474918e074a120f4448e383a1985d85a32c80384f464e73886e7d72f99ca6e5bb8de65a35ce9f2673f3b9082df26a2b59f976c3b04300c2cc75e622c427695e88362ff4cb9cfcc291c55a35ccce0c9a8520971d9445ec8481762bb949f42eb3090bb4811af07603a85ec0e9abaa6510646ee377111431c0e89078837203
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [219,143,153,117,21,60,162,84,154,0,348],0x7fd61ffad5ffd8fffb07fde9ffac1ff5a3feb8fff64ffac9ff5cfffb87ff68ffaf7ffd83ffb4ffde0ffac8),(pack [179,153,117,21,60,162,84,154,0,348],0x7fd61ffad5ff58bfef07fde9ffac1ff5a3feb0ffd64ffac9ffdcffeb87ff78ffaf7ff583ffb4ffde0ffec8),(pack [198,117,21,60,162,84,154,0,348],0x7fd61ffbd1ff58bfeb07fde9ffac1ff5a3feb0ffd74ffac3ff7c7feb87ff68ffaf7ff583ffb4ffde0ffac8),(pack [135,21,60,162,84,154,0,348],0x7fd61ffad1ff58bfeb47fdebffac1ff587feb07fd66ffac1ff5c7febb7ff68ffae7ff583ffb4ffde0ffac8),(pack [24,60,162,84,154,0,348],0x7fd61ffad1ff583feb07fde9ffac1ff583feb07fd64ffac1ff5c7feb87fd61ffae7ff583ffb4ffde2ffac8)] ++ s2.drop 5
  let c3 : ℕ := 0x6f326a0b6d1c538bbc14862f0ea3f074e0bf0a3a3b27a0c974761631b613266d4a3c1e66e7836c83e47c638af7d1d12e703b01d23b78a0c48ef6b31433a91ec1d159741c2e78ca24dd07466c05cc83827cc62472c3c2a2ee8ec6eb0bdb724da84586f3dcf2e7686f7b9c721410b2d7b5a6a19d547620f9c045a0dc94dd07458d66ff22c0672e784e0651417d0927132d92c7960c9ba8dd9770b1edda0e885ca0bc9a8625163c5fa2f99a7b68d5db73c8e51418494e1fb05992cc6f06b46b18a0ede24626e0e8c9ba36c1b418a2e784bc7b594954424e05342884a4a664125144c9df8931ed2884a261721da992ebb6b063760da02ec9a815f8a14506baf5ab93bde6a86fa42a1d48f89cf70f94b8a4a2fd0bdc714f583a329714049df5f7b9d93be0f8f731429494f583a328093be0d64dc8e2cd845fa8f6b9e1e145069ba0e8cc715e1064b9e3920c70a5312514953741d198e2bc20c973c1428a0f13ecea65141b20c09978e0163a3b458e6252636380aea2d0a6342e45b5af0ac7931a5822bd217565d1c60ce265c5a05a136c1dd872f07c4eadcbc5a62c1ba04c75bdee2258f1bb05822bfb9c8b4c2e42bf0bb05d4da6b1e8e4b6d03854ab5a82bcc7462440e2c7b88aab062c786723763a31d0c7bdbb445b57841924122460e8bd1d3741d122c061883c17b7843726e7886fb9da6a0cc83687c20a0c9b373c3141d24db218616896983a46deaedb87cc503a22713c00e291f18e28e89738f212800db20e0628b9e13be0d62854dd0746638af08325cf19d4ca2424a0dc83483737fb6a15dc41836995e95dc9d337fabb9e0483e2c11bfd092dab16237bcdd8b064c816848b09cc0ce5cdd60d069577a65dbde7142da968457ae020e11686374e02782a0c4dfe1d158f36ac5ff1db46b2785bb4b2e8de05ce630e202c126a5bb4e0222ba63c336ddc50c9bb0db0b1e2bd16cc338ddc4f0cc61c401d40e99bb1bb85ec59721259448324248666376f0b58f06703a21c52bd8670aeef00575265c88a5cc57507443326ff30d20dc8601d30e91114338ca26ee212433219c5753c0531e175625dce5b505765771b6141820b37fc71db562c40b99bfc8b70901af4cb9bb4f085750b4dbb86d858f23f14185ecaef1c18aecc8c16c9c18dd6ddc3833c1532e58e
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x22c0b919908fc99d3d1e1709ba0e8891db68c66673b355896cb18e09bade0f47e7829c5cb6d32c1059dcc9524708e292a48e01fe0fda0c5e8ea2b108cc746de35c22dac1906c58e0d91bfc8b07172db12e8ee73525b31dce6584a37a392a48e01fe51588448b642fc484c803a6b1879995e83a661438bb6b8624f312bd315989adb43831c043a6b1e42e92508e172f647d1f9e6245b1ae379989749d36cbc04b1d3180c351f965c35c4878a0cca68f7a3f90bc2c446a18687e0af81750bb1071326c4e503dd208d435c71d891a8fe7a93a651d96a8a3f266a944a7428f0e8ad4638f7305ce327d6a824c5ce5cc19aacb1123cc75072b2e22c5764ea035c0e1311e67241d20d51fe90adb425091604221bfb9d99c1f00cc366ad2146b883622d96388861d40e915f08b0b516da1ce993f47685cd21595eb2e22dbd1e8eccb1a4eac79c4c4a744407e4e4e1fe247928537a4dc59736d23765dc0ea3799bb4b665071e14e261d183e3dcc51e3953898bf45ee7132c7a6a1ed6b2e3c2891c9deb462be91f2390b662e60df23785a37b986702ec9916da372472b4795972c78b98dda3809b5c8b641b0bd9b505fa2f92bb9c4f11b05f4cb874a3765b35a31bb03657553cf314857a2fd6d486c960e3da2e3c1c2e781d40e92d1965c9973145780cc11cb67523e85fa2f912c4d3ee6676fb9bb7999e0e227b58a0e412f731262c797203da2353c005766d22702cb8c5664ba3f13bd48228f292a820c7c785315999106c176aed9bfc8f8aee15e9b498946d32c78b051086d72bb93bc74a6d84c8b1ad60c24c12537251f588d82fb288b1c4430ea2c6134c2d31608af5b6847d26e2cb963cb4438996e60c973c5b3328a93e5b94dd0744e085d95830da2e7cb466f307613c34be23e97b03a9318701107a63083e2c115e931a6d4222b80857a1764d336d28f388d8e520c161045b0ea20c15d4b1820f4c8a63083e2c115e8da84421609b5c57a2d36da51d90621c2a55ad4048850057587163dc45558338891863971d0963c3391bb28037688b6af083e09183a2f474d30bfce0243716cabc55e24370bdb885610b196268d1540a7368f752103371ba4dd85ecb2a2ff78713b8338a058f73c148f82ff23e171ce24b1b39d1c5c5fa19c7b008446d6c8944b194d442a2b
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_8 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [86,46,118,141,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffd7affbedff793fef47fd67ffec9ff5f7fefb7ff75ffad7ff79fffbc7fde8ffbc4),(pack [62,118,141,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffd7effbedff593fef67fd66ffec9ff5f7ffbb7ff75ffad7ff59ffffd7fde0ffac0),(pack [195,324,153,24,135,192,156,210,84,154,0,348],0x7fd60ffbd5ff593feb4ffdfaffbcdff583fef07fd66ffec9ff7c7febb7ff65ffac7ff593ffb47fd60ffac0),(pack [306,24,135,192,156,210,84,154,0,348],0x7fd68ffbd1ff593feb47fd7affacdff583fef87fd66ffecbff5c7febb7ff65ffac7ff593ffb47fd60ffac4),(pack [141,135,192,156,210,84,154,0,348],0x7fd60ffbd1ff583feb47fd7affac5ff583fef07fd66ffec9ff5c7febb7ff65ffac7ff593feb47fdf0ffac0),(pack [153,192,156,210,84,154,0,348],0x7fd60ffbd5ff583feb4ffd78ffacdff583fef07fd66ffec9ff5cffebb7ff65ffac7ff583feb47fd60ffac0),(pack [267,156,210,84,154,0,348],0x7fd61ffbd1ff583feb07fd78ffac1ff583fef17fd64ffecbff5c7feba7ff65ffac7ff583feb67fd60ffac0),(pack [192,210,84,154,0,348],0x7fd60ffad1ff583feb47fd68ffac5ff583fef07fd66ffed1ff5c7feb97ff65ffac7ff583feb47fd60ffac0),(pack [96,154,0,348],0x7fd60ffad1ff583feb07fd68ffac1ff593feb17fd64ffac1ff5c7feb07fd60ffbc7ff583ffb07fd60ffac0),(pack [156,154,0,348],0x7fd60ffbd1ff583feb07fd78ffac1ff583feb07fd64ffac9ff5c7feb07fd61ffbc7ff583feb07fd60ffac0),(pack [162,154,0,348],0x7fd61ffad1ff583feb07fde8ffac1ff583feb07fd64ffad1ff5c7feb07fd61ffbe7ff583feb07fd60ffac0),(pack [162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffae1ff583feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [116,60,230,84,78,124,122,98,162,0,348],0x17fd61ffac1ff5a3feb07fde1ffbd1ff5a3ffb07fd77ffbf5ffdd7febcffdf3ffef9ff5e7fff5ffd65ffad4),(pack [192,78,124,122,98,162,0,348],0x7fd61ffac5ff587feb47fde1ffbc1ff5a3ffb07fd64ffaf5ffdcffeb47fd71fffe1ff5e7ffb0ffd60ffad0),(pack [118,124,122,98,162,0,348],0x7fd61ffac1ff583feb07fde1ffbe1ff583ffb07fd64ffac5ffdc7feb07fd60ffee5ff5ebfeb07fd60ffac0),(pack [198,124,122,98,162,0,348],0x7fd61ffac1ff583fef07fde1ffbc1ff583ffb07fd64ffbc5ffdc7feb47fd68ffee5ff5e3fff07fd60ffac0),(pack [136,122,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7ffb27fd60ffee1ff5b3feb07fd60ffac0),(pack [156,122,98,162,0,348],0x7fd61ffbc1ff583feb07fdf0ffac1ff5c3feb07fd64ffac5ff5d7ffb07fd60ffee5ff5a3feb17fd60ffac0),(pack [160,122,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583fef07fd64ffad5ff7d7ffb07fd60ffff1ff5a3feb07fd60ffac0),(pack [124,98,162,0,348],0x7fd61ffac1ff583feb07fde1ffbc1ff583ffb07fd64ffac5ffdc7fef07fd60ffee1ff5c3feb07fd60ffac0),(pack [136,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7fff27fd60ffee1ff593feb07fd60ffac0),(pack [156,98,162,0,348],0x7fd61ffbc1ff583feb07fdf0ffac1ff5c3feb07fd64ffac5ff5d7fff07fd60ffee5ff583feb17fd60ffac0),(pack [118,162,0,348],0x7fd61ffac1ff583feb07fde0ffbe1ff583feb07fd64ffac5ff5c7feb07fd64ffee1ff58bfeb07fd60ffac0),(pack [122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb47fd64ffee1ff5a3feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [143,198,23,118,103,141,39,210,96,154,0,348],0x7fd61ffad1ff787feb27fde8ffbe1ff5b3feb17fdf4ffad3ff5d7fef17ff6cffbc7ff78ffff07fd60ffbc8),(pack [43,118,103,141,39,210,96,154,0,348],0x7fd61ffad1ff583feb27fd68ffbe1ff593feb37fde4ffad3ff5d7fef07ff64fffc7ff78fffb27fd68ffbc0),(pack [118,141,39,210,96,154,0,348],0x7fd61ffad1ff583feb27fd68ffbe1ff593feb17fd64ffad3ff5d7feb07ffe4ffbc7ff58fffb07fd60ffac0),(pack [162,39,210,96,154,0,348],0x7fd61ffad1ff583feb27fde8ffac1ff593feb17fd64ffad3ff7c7feb07ff64ffbe7ff583ffb07fd60ffac0)] ++ s0.drop 9
  let c1 : ℕ := 0x22196083aaf0298f327830e9922d086228ec6d963496d4a004222c73709324cc27868800c30aea10597710e4b0457638316084582da8756e774762d0a648dfb73ea4c93703aac9e253b6d1b5547e0e9a73037e9e157a23d948a9e16e147388d4f382d9129c9b90b859626ec6410b88f09600c010b88e03c06170b068f08c820e060085c4701e195e438092858c63a40e8abb1e1a1feae92e28640dc23a58d62634c8c39ea78e17c73d3273d2cea172f661b3551a106246852146b8c4c4c9b79abc90642be2bb10949bd380b1e6658b2e0d0b1308ba45859715f0342aec58f36d160c2e62be1065326aec36cc7013241d812351da93b4858311bf506d05e221a0c03426245760c783ab0b81631600b015e44dec188b6c89698d076237a36c1af27563929a8376c716e80def18f41747b84baa428874cbc2136f34c687b435eafa5cbcef019f4190b9c5eec9e4675cbe0c0aec4252d40c28b063120c7886a9bb58316d948224abaa889abe906030a2d18ef04db46746f565ca2b264c1826a51ce6d51c05b689bb21ab6a8e029f91a1d1f83b0c569904716be8f2730c41f1b68a511cac1c09b26282d957ecb1b1bd5830c708621d57a2281e0e0de6838107c6390b8c50e23d60c24c1252bb2ba82ea0d0b8998eab542e63d1dbb507c0ea624a6a533a99441f189ae0299417303f6f470fcacb9e621f983e3135b481c5b9d2d520c907c5a207ede8eb440fc916d6cd47e1ae4ce9bcc71086e52ca0cac4ba3b225c8b04581180dec99a31f388472dc454b233852146b8b064dd16da42aa0c3a639189c44cd21b875063eb2e71342e593eb664dd2cb88b673722dbc1d4106eb22d9bb0b1c9ba98ebc25e0098f57505d53741d1a40a1d5bcd5d94e787e9e8e1c290210bd9ab8904dd27e43a35e07a39cdc8b6f0750451d98cccd5625b2c4dc03c87a3a87d3f2db4332144ca33890a4c938899ab2e9a92228754f479a607e83a29f97a3cce96cc1b425487f88b78927a3a73d1144700ff4c70b64470221b1403a81d118ecce663a47098e07448b631f0e13cc53751cb237339c99ab2e9a92c189b89ba5158e5c9b974044511c03fd1ca22dad9b1209baaec91613f29cf0e8ac203f6b8c22dad991144700ff116d410c66a42994c48cf6b126091db683a127a93bc30e6d9
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [116,80,97,79,249,105,162,60,156,154,0,348],0x17fd61ffbd1ff583feb07fdf9ffaf3ffdcffeb57fd67ffbcbff5dffeb6ffd7dfffe7ff5afffb77fd68ffad4),(pack [100,97,79,249,105,162,60,156,154,0,348],0x17fd61ffbd1ff583feb07fdf9ffae3ffd9fffb47fd66ffac9ff5c7feb0ffdedffff7ff5affff77fd69ffad4),(pack [80,249,105,162,60,156,154,0,348],0x17fd61ffbd1ff583feb07fdf9ffad1ffdc7feb07fd64ffbc9ff5c7feb67fd79ffbefff58bffb57fd60ffad0),(pack [86,249,105,162,60,156,154,0,348],0x17fd61ffbd1ff583feb07fdf9ffec1fff87feb07fd65ffac9ff5c7ffb07fd69ffbffffd8bffbc7fd60ffec0),(pack [309,105,162,60,156,154,0,348],0x7fd61ffbd1ff583feb47fdfbffac1ffd87feb07fd64ffac9ff5c7feb07fd69ffbe7ff583ffb47fd60ffac8),(pack [117,162,60,156,154,0,348],0x7fd61ffbd1ff583feb07fdf9ffac1ff583feb8ffd64ffac9ff5c7feb07ff69ffbf7ff583ffb47fd60ffac8),(pack [198,60,156,154,0,348],0x7fd60ffbd1ff583feb07fd79ffac1ff583feb07fd74ffec9ff5c7feb07fd69ffbc7ff583ffb47fd60ffac0),(pack [210,60,156,154,0,348],0x7fd60ffbd1ff583feb07fd79ffac1ff583fef07fd64ffec9ff5cffeb07ff65ffbc7ff583ffb47fd60ffac0)] ++ s1.drop 5
  let c2 : ℕ := 0x1860bea0c099317196d06249a820f8b44db22e3785861835c1a1a54cc89e4e7834c957a0750e223bc16d1bcc19f830379965cde61863278af246a8ddacb846479917c1dbc46e39525e2648342b310d0b7982cc1630d0a6ed5f02c64c95cf16cc2f80d0ac793751cbc4f936913a4bc832ae8c978a0c3b7890dbccb665108a0cf063a42712d18c34de60cfad1965ca32a4c9dbc9789920d08a1690b47622b4189b843120d0867d32e5a83883c14640ddc0d0867c34219f4cbbcc4e32de60cca65d65d3224cb96a1bb88390d6866063ef312351d9538107f2d40c488d4aeab9b217639299717606b4342b2e17d067c894992c480be834235c3b791adbcc5c70cf86d135e2fa8518be20e05b44deb7988d6992625b79a9141ad83816d28fcde64c946f035a2f80d0867c34219f6f34d816cc8d60d0867ebe899222b62420c4b2e36c8be8dbcdaa376c1c0b681d86da06b9bb81da0ec37b5ec08d6225067c8ac4444d406d10a21b4842c6e8dda2ea4cbb27a382f071762d050ba35c6ee4c745f446b17b4d48b4041f2c60622bbc5a8626e248ccd354626cd4ae5eb1e4c9cce95e0f331ae0be10ba5eb7a3971d8ac7066da0be06b8de62359128b402ea98f0baa674b4099c15e26a430c99d164083e58c6d5264d5f07734e787ec8ac358626ac626715e857c06d11145b483e3c848d69cd9904cb8ebeb1862b38986b131c99d4cb1c4d5e837eabc20e05b4376b6a85f04445c822286253388e52c626410702da3798dbc2fa3c28c49e066de990092835a2f836b8684dbc5b61860be9e429976d546f44955de1891bb60e05b46f3067c35c456b98d2643425b45904cb9bcc8d6225115888909258f16c960cb2e17d1b5cb6d3220d70be135e84c5a9989ebe91caa4f96e55e8f3122ac2e1608b0457a5cf1e18f0c2be8624b435f42ecc184e035d98e5527cb7234b1a2ac12394a1b2ec17d0a371f17988684bb307d832bc34bd8db499ccc74c30778780acb033e9a63880cc56621d422db6b68ec9926d6b1348b69924d40cc45d4dc17b010c434247d16806fc63a30b4cabc0d894f010c497603121a17910c7d3288392caa649e62c53b04acc6bb34852d0d1d9e441bf18ed1d86162e40c4862030e187a3b3c38dbc6fd0d0c70d894b0457522288d41d543942e1c1973b
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [136,84,122,194,86,162,0,348],0x7fd61ffac1ff583feb87fdf0ffec1ff783feb07fd65ffbc5ff5c7ffb07fde2ffae5ff5a3fefd7fd60ffec0),(pack [156,84,122,194,86,162,0,348],0x7fd61ffbc1ff583feb87fdf0ffed1ff783feb07fd6dffbc5ff5d7ffb47fde2ffae5ff5a3fefd7fd60ffec0),(pack [99,122,194,86,162,0,348],0x7fd61ffac1ff5a3feb87fde0ffec1ff783fef07fd65ffac5ff5c7ffb07fd62ffbe1ff5a3feb97fd60ffed0),(pack [119,122,194,86,162,0,348],0x7fd61ffac1ff583feba7fde0ffec1ff783feb07fd65ffac5ff5c7ffb17fd6affbe1ff5a3feb97fd60ffec0),(pack [136,194,86,162,0,348],0x7fd61ffac1ff583feb87fdf0ffec1ff783feb07fd65ffac5ff5c7fff07fd62ffae5ff583feb97fd60ffec0),(pack [156,194,86,162,0,348],0x7fd61ffbc1ff583feb87fdf0ffed1ff783feb07fd6dffac5ff5d7fff47fd62ffae5ff583feb97fd60ffec0),(pack [214,86,162,0,348],0x7fd61ffac1ff583feb07fde0ffec1ff783feb47fd65ffac5ff5c7ffb07fd60ffaf1ff583feb87fd60ffec0),(pack [274,86,162,0,348],0x7fd61ffac1ff583feb07fde0ffec1ff7c3ffb47fd65ffac5ff5e7ffb07fd60ffae1ff583feb87fd60ffec0),(pack [98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb07fd60ffee1ff583feb07fd60ffac0),(pack [118,162,0,348],0x7fd61ffac1ff583feb07fde0ffbe1ff583feb07fd64ffac5ff5c7feb07fd64ffee1ff58bfeb07fd60ffac0),(pack [122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb47fd64ffee1ff5a3feb07fd60ffac0)] ++ s2.drop 10
  let c3 : ℕ := 0x19b1c94664e002e33c04624f028e54728bd9320838106cdfa5b46f336d20e05b40ec36d1e045ec17c36d163c2f80ed07603aab186f311598c6b2c626d7795e05dc786058c8acde683216d033eb1e6ed1721658dda1861b5c30c5c85781370b901ae0e8dcf1b54b2c2e41e15b5430c17c27e5bcc4564c906856591c71601771e186d483216d033e6eb0d6acb030c1852da0be834373c2e40c4ae785c88e437ed63cdda6fd8684b9070117c1c4c33e19fb9e17205f42f88e40c496585b417d5cf0ee01a1a3e067ee785c86ed0c30dd6b2c0c3172035c1a1a5491598a2c7538306b45f4e026f346f035a6eb17d0be034219f225068433ede63821720e081a10cfa64965c1a10d0867dbb8ddc0cf86b5680368afa2c7931e35e5821c4e904c7e17b176433ede65b31c4c8fb0983820be0342b2e0d0867dc04de663c312c3a41d117ba65d65c61a1b416a03a499758f0bd93741d43789687120b041860be0b907062db106c35ac497013772be89925972c7932e1d459716a05ed89058f06b4dfe5c817c264834219f58f0bd9608b461c20df9e703977c988844891bca4107545d9318597478dc045dc6d43d646d15f45a309b06bcb048f1b2305f4b2e2548d7835a2fa8300be9984e023cacce495235e0d68be833ede663f2c785ecb04515b80abbcb6664f57d2130c4bc4851e48ac85e17d06846b876f235b799b6888a2383c39e671cb62b3c3a378db47871c045f09bda3b11ad32531e37586845f05b46d22bc16101a14f187e912c8ae7a3bdcdb481fe2da4c89b5c35817d10b8dbc17636c9b6430c6de0c31bb5b544580bd9e64ccc3aa1d41cde67549d235b89a3802f836f06185f4176afc22298ac2ff0cfac202f27731ac0c326702f8380dcee6589bd4452d184261d5b97a6a0e702ff6f6a6ec5feded8e136a8ddadb42bd0928dfa19f3691b5062417b2db37990630851719654da857636f092844c615afa16d15d4f033808be13241a15a02cb9ee61a1125067eeaa24a315890d4a6a450d08e549c05822bd62803b0db4b9e0e96e689bb6298685e17476aef0c32bd06d7af40c305f4dfb0d7068449457a24a2c78da973ca3b0be0342b1ea3abc2ebbcbb01260f684948faa3e13bc33e84a1864ce168031e2db2c18dfa2f98dec18165d0dc380ad00e03060
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x37f9bfc3122d441c06266390b8472136515c9e198c38d0dfe1c138bc2906bcdda4844290cc021d1b423d0f0ae346512cfa64cc6358f0cd8664dc43a695e8aec85c246861c30d34c20f0cc93f6ca24fca344da8187c482d103a505d0f598003a2dd40e908753f30c965abd785c81860c2c7216889ba4fdd76866c3324371234bc24cd8dea22932a47062826e932f1c00ea0c8066caf22bd15d8dda9f36463c0430f34c19b377083c3326f6bc286bc5a10c3d1e96629ba5988b9030e2d065111f45c82d22371685374187aed0cd866486e246b230edf1bd4cbc7003aa1d82778e449c0b511222d451767834c99241ebc9d51900cd95e4739a4c067e6451c8a5f1680b20c5199231d4882435a428c715e573c834b8813f2f480ec0cd86bc1e75b20cda90a43563acd30664f322bd1078db618799110796883363768ccaba2187a3d074596af5eb99a64cdb618c0c387485a86db172061ebb433619921b891b06062698a04891c5238212e6991c8aec8c8066caf23929ce5b603304d68bfe6349910cf8baa12cb905820ba95d84569921112e662ea5821110da81870c2aba8db2ddc36caba9e144ed1d11b58b1a2ff20f9b6935031c20f9064af8af422511066486d91d24d4abb8c4d7c9ad185d506418911293775da4c9b699658af257616405d4de66d357728f457715e312d68c6ea21929903a2778b97d1e8dd46db6e0275711c6d4aee1b6c3a2ca223d3c283a49bb16a1bc43a35dca40264c836af279c3130c306145aa3798b421c16f79bc5bde71485147253261c718e18f91789ce44ea8253345c50e8a6a2e78f7d48326a16ccb445a35768e4a89883241c066cb4698d3c293266d936c8631608b4620dabb066ca0963acc908fd07084b26a0b68456992076132e44419b1158db23366ee3c2883c47e0f2876160844a6ee26a29009a8627a1b9bda3ce504d7620c867019b4c908acb466ee36a935047a184867e93089d99211108acdc723d0bfc33e9976263808c30cc45b32cb1608336659264db4cc63631d25c3ca1d82784772148c75631d25c3cf1f021ac7788907785a336d1740441294241a90a336122090d6c8b2c57616405d4de6662369913086e246a63237a72a21885e5b589970bc8b1189841863305ec5fe63e5b3265c30e6ed21822f189841e
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_9 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [116,60,230,84,78,124,122,98,162,0,348],0x17fd61ffac1ff5a3feb07fde1ffbd1ff5a3ffb07fd77ffbf5ffdd7febcffdf3ffef9ff5e7fff5ffd65ffad4),(pack [192,78,124,122,98,162,0,348],0x7fd61ffac5ff587feb47fde1ffbc1ff5a3ffb07fd64ffaf5ffdcffeb47fd71fffe1ff5e7ffb0ffd60ffad0),(pack [118,124,122,98,162,0,348],0x7fd61ffac1ff583feb07fde1ffbe1ff583ffb07fd64ffac5ffdc7feb07fd60ffee5ff5ebfeb07fd60ffac0),(pack [198,124,122,98,162,0,348],0x7fd61ffac1ff583fef07fde1ffbc1ff583ffb07fd64ffbc5ffdc7feb47fd68ffee5ff5e3fff07fd60ffac0),(pack [136,122,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7ffb27fd60ffee1ff5b3feb07fd60ffac0),(pack [156,122,98,162,0,348],0x7fd61ffbc1ff583feb07fdf0ffac1ff5c3feb07fd64ffac5ff5d7ffb07fd60ffee5ff5a3feb17fd60ffac0),(pack [160,122,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583fef07fd64ffad5ff7d7ffb07fd60ffff1ff5a3feb07fd60ffac0),(pack [124,98,162,0,348],0x7fd61ffac1ff583feb07fde1ffbc1ff583ffb07fd64ffac5ffdc7fef07fd60ffee1ff5c3feb07fd60ffac0),(pack [136,98,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7fff27fd60ffee1ff593feb07fd60ffac0),(pack [156,98,162,0,348],0x7fd61ffbc1ff583feb07fdf0ffac1ff5c3feb07fd64ffac5ff5d7fff07fd60ffee5ff583feb17fd60ffac0),(pack [118,162,0,348],0x7fd61ffac1ff583feb07fde0ffbe1ff583feb07fd64ffac5ff5c7feb07fd64ffee1ff58bfeb07fd60ffac0),(pack [122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7feb47fd64ffee1ff5a3feb07fd60ffac0),(pack [194,0,348],0x7fd60ffac1ff583feb87fd60ffac1ff583feb07fd64ffec5ff5c7feb07fd62ffac1ff583feb17fd60ffac0),(pack [198,0,348],0x7fd60ffac1ff583feb07fd60ffac1ff583feb47fd64ffec5ff5c7feb07fd68ffac1ff583ffb07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [27,212,193,86,156,179,314,124,122,198,0,348],0x7fde0ffbc1ff583fef17fd71ffbcdfffc3ffb47fd65fffe5ff5c7feb97fff8ffac5ff7e3fff87fd60ffec0),(pack [233,193,86,156,179,314,124,122,198,0,348],0x17fde0ffbc1ff58bfef17fd71ffbc5ffff3ffb47fd65fffe7ff5c7febd7ff68ffacdff7e3fff87fd60ffec0),(pack [118,156,179,314,124,122,198,0,348],0x7fde0ffbc1ff583fef07fd71ffbe1fffc3feb47fd64fffe5ff5e7feb07fd68ffed5ff7ebfff07fd60ffec0),(pack [172,179,314,124,122,198,0,348],0x17fde0ffac1ff583fef07fd61ffbc1fffc3feb47fd64ffff5ff5c7feb07fd68ffec1ff7e3fff07fd60ffec0),(pack [214,122,198,0,348],0x7fd60ffac5ff583fef07fd60ffac5ff583feb47fd64fffc5ff5c7ffb07fd68ffad1ff5a3fff07fd60ffac0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [268,136,232,155,58,84,219,211,118,124,98,162,0,348],0x47fd73ffef1ff5c7ffb0ffdf5ffbe1ff5d7ffb37fd7cffad5ffdc7fef37ff7affeedff5fbffb77ff60ffad0),(pack [308,136,232,155,58,84,219,211,118,124,98,162,0,348],0x47fd71ffee1ff5c7ffb5ffdf1ffbe1ff5f7ffb17fd6cffad5ffdc7fef37ff7affeedff5fbffb77ff60ffad4),(pack [232,58,84,219,211,118,124,98,162,0,348],0x47fd61ffec1ff5c3ffb07fde1ffbe1ff587ffb17fd6cffaddffdc7fef17ff70ffeedff5cbffb47ff60ffad0),(pack [250,84,219,211,118,124,98,162,0,348],0x7fd61ffec1ff5a3ffb07fde1ffbe1ff587ffb17fd65ffad5ffdc7fef07ff60ffeedff5cfffb47ff60ffac0),(pack [198,124,98,162,0,348],0x7fd61ffac1ff583feb07fde1ffbc1ff583ffb07fd64ffac5ffdc7fef47fd68ffee5ff5c3ffb07fd60ffac0)] ++ s0.drop 8
  let c1 : ℕ := 0x5ce4dd0c50dda389bd36bd532e6ed2358356c4b1b431d617089683e3198356b510f2b1e1e8e2441233c94b72f0826c98909b373cb9e3769c684dc6ed06aebbc48e65122593543dc1ed1932bd04d94d512d49b248ea408685c509951750685b801e623e124512d36030d12443cd320af411f09b29aa71406acea5475378bc1a0e058017510de3da47c0f32258ea4ca26e04705326dc09af41f08f81c02c11baa0cf5d823e123909299626e15dc3d6c4bc48079c3ccf2183e3c79e1043228abd64cba4ee5b3624264057a0ba419c85d1c6c48312e38d1c62772bc0318af121b9b5030edac23e576264098c98d1060db707c6e05768de29aa47b13651ec4d92c105e589447c8e738a19451be66bd2ad12c6f123e11f02f71be625476c3d62f679c1680b209d34f0c76ce7f0dc5abcce2bb51cb8df3146bb53604f0876a1b8b3f584313ebf0dda8e5c6f8f52237519383a41332699c18903ca57d0ed213d9441e78edbc205a871359f3dcc58131c24711f13229bb7840630af898d378c6f931a437b9a0af0318f010c4861c5a8a05af54cb8be8f2559f42616d88d67141c104409d5714478665c35e71a22586bc1ac6ed07156ae5eb0e2a708de247daed274e6405f46d62cf8f0b5da1099c103ccf3823e4c806bd1cb8df318d63cc630d09c12e5e44878421703133180d62c126bcc756e236c1b4c72563ca1295f08985833801c0074d6e22cb88944446d30bd8b20db083f1b6db80b061b4380165cca2169061cdfab2e57a20f83182d26d81ce507cdef2f086845d46d478506203428bc0d095f0da418758231313264940bd90d5efa9ad2be08019611c15a20ba831257858f1ca8e9a5a13a68b90b046eb0e02c193741897000ba95e82e40c4b800e4ae003a6b710e72db04cbac1a634dd430037506d11db798861de02b200d5b7691ac1ab6258da18eac63517a8689b30b883e23d89b84d931206ae426dc020dbdcebbcdda38206ac3d6ca283e12d47b83da32657a09b2f310d0d205c5098d20f0630342b081621bfc88b5e00cd484db8057a83e1b5932c6ff0cd18a242657ab9fb8a0356752211107d4190702c00ba8dff32838b95ea0f86ea37fb701b6d1db7ac9bfc882ca27988bd9e705900c64c602f707c2d01bfcbbeb3e2f5977c3cf32699c26a58a2b08
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [61,267,67,79,20,46,250,141,179,84,21,268,136,98,162,0,348],0x7fd61ffbd1ff587fef27fff8ffbf3ff78bfef27fd7effbe5ff5effffa7fdfaffee5ff79ffebf7fdfcffff0)] ++ s1.drop 6
  let c2 : ℕ := 0x98db7e589299415f15d85788321620af05882bc0baa65ee7e1d1a3bb802bb41d20e8a7e5e3cc650c7273e38c5b5a422d653f2b065041cfd3522ff4e107ae8ee46e0f3b1dd39edef504b12a194f7eaf52824e9a6d64f91bc4e546eb11932890921d20af8578da818c0c4a0cae6ee00aed1c95bde7143a686868ee72a219369a39cdb05822bd135aaec4c98ba9376c5121a86848944446e22c7932ef080e8c72058057a629e24132818c36de242e766d48f6861caf441b4c98748db641e0e89b6c30e41e20dbd1cdd57330c390788369a9160074883699370032898969930bcbc21eb26725b336b085eca20e02d113501d170057698ca2bc7001d3458018e0c610dc2c65762bd058c57874d4ea8630db641e7000c2c8f57338e195e85fa2f942491b830ec5316015e8aec41b4c9d1f95eadef38a3288b729a83a693d49de9e19af2d119445b94d42d99c00b2e7a6b12ee657324e796d5edc4ca10732245c82c64c9a73cdc02c67b9b288b6a185378bc853802d40c39684af86862373c291acf311633dcd9445824c99d363889d565116e5350ca22dcbd693c2b445b326a165c74daf55768e54725b9988795e243715f1b513298900c65769c0099421b9ce5c0074d2c13800e9adc41765ccd6cc2920c626345a4e342489e646fc8f65a233c08f935e7b6ad11e4b35e5b34c62630b446d327e535247d4e7a6ec358f084d486b0e729cf0e8ac7a3b699120fb18d32258d2c006845d55e898e16003433528e7314486a9bb62588dd94443236a26a03cef380f398921711c14d310b932241f0c6472c68a1e74d307963961e70c6079534d733625858d8949a64ca2645e1e19923e4778318199a3c1d49e115eaaed1b51350ca20e29b6ce081da8e31b520c8ca262595e08328f626cc1f085c41f4c9c89a6a498d0c65cee0f8896312079c3cb1cb389876931a18c58ba6523c21da0e2dccde1047a0cc8c966a41da8ef06303324ca0cdd1e0ea4f08af55768da89a8219476de16c63990071539a1a199057695e01e70cd90b83caaf03821c4ebd55da9a0dcf0da89944c6a64d944b5063e1d49e171e144b38a02c6f382fa1c111602c078011f26c0896afc57a16a05f46ed4c703564445831609bb47134ca376931a18c17251d83ce47c0f3225945f37427a9e656d90b8
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [214,62,46,122,162,0,348],0x7fd61ffac5ff583feb07fde0ffac1ff583fef07fd64ffac5ff5c7ffb47fd64ffff5ff5a3feb07fd68ffac4),(pack [78,46,122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff5a3fef07fd64ffad5ff5c7feb47fd74fffe1ff5e3feb0ffd68ffac0),(pack [62,122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff583feb07fd64ffac5ff5c7ffb47fd64ffee1ff5a3fef07fd60ffac4),(pack [78,122,162,0,348],0x7fd61ffac1ff583feb07fde0ffac1ff5a3feb07fd64ffad5ff5c7feb47fd74ffee1ff5e3fef0ffd60ffac0)] ++ s2.drop 4
  let c3 : ℕ := 0x5972c7960c1b20d71b5cdd6b6670020c08866ff780cc60312dac1851badb801b24cba77cdfe8320c495d96cd31819b31d5e021ae6d31bac5893220d91bfce9a3364c69b4830a2d0169265c6141ab20f061830edb018536c05f42f878187686d098d83820c06bcdb021a8da05d473963a910d34e336184b1d5b4c98d36cb6c131a1e723d31d43cb07c5a81b79b4c6d917506858c69a76ed1b688ace28af4376a6309a736d0b95e0a99422b0630ea4dc48ed9b66630da618e876a8f71c336c91e837c9a70f5bce263018c19b31d58c61ae0d69638356df92f0cc6ee7298f83e4c698acc4d41791509b4aef6313141e0a9ba37586c8dfe30a3a69bfebbc3361850be3124c4d41b110ce9b1c00d92c65944f47aee3801608ca27003801944af12353289e0a2c063cb69837cb44993cc69b50a0c26cd2291ec4d9a3e97d09b2a1a121cc6637c6ff506264c48a5f41c851f6e6e6ff6513cc637b47b0f5d265e7147d901476de8e1da4423cc5c505f44ea9e663b67136513d1e17075239d41a9e6347d8edc809bb47136513d1d93cf5919b119d5e81a14c815e4dac1b20d68be83566ff22c2bd034270439c91623801a10d586866441ad3770685b88dac0d90cd991874d47d2359c00e00578a2108d51ce0df2d1035c17562586c95e8ca219b21c90909959099109c50a0c36f31356a107cb042d41e06368784b1590610701af06306141ac6288be03581ab4180bb2bb0c4d221c1a9b886f341810c50781a117547388881a11754d785d433639cb1d50bc72541b10c48b61a117537118a2db05a22784dc0f7346b110d06c336784119ce5483caee083a3812136d80ba989847d17538318ea1a1631a82037c2698384702bbc3360d69d350e473983541785f457c1631b81e1a9a9b9e32888dc1b23b29ce4dc057883520c0b0472a0d698e09b88bd24746ec4866f141818e09b84d9121c17866499019b318c5d4b503761114b1c1ad39c8d785f02ec2c71ce5e1020e39cb8893f2239a42cd2c426c756289d34e72db058d86858a21ac0d5d7a99452020df3ce1662ca22e2abc5efa72a19b0e8848b06a7989d49c5131911c9cfde708b01c82d411561eb50638a03b4f5979c4809ee6b0b2471251c50b1b1c838a16362431c73278e9ac8c5793801b8874d0ea8cc26c29f2
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0xb9b9364c50af81ac062189e63824b22c1e62b061a21d491f44d9515d77abc43380c4a7806143440c48ce26593381d547091f8b065c622b86b03446d51c066582e698e06245cc1f919c3cc56d4e2870017ba64c9f56243698b2046ba4bb1f0e4e48f85b21c11284a144131989ea9af0ec2d066750928f0890cc7048d3b999009027733b9c18a3b89f5320133cb689f53b9c2483fd31c627b2c8e027732469bfc91a1fb8314c7a6749bd6d357a091a1d8625912a1245a8246abd4342aed2d457a0dfe469713185091a86e23f21b88bb48716315e132e86e22e96402f2aec246b1308ba47e0fdcc7937ada664ea262e7284a5760be9b68e26831379a63c7256d32c7a0c5200234a1b968cda6392a65c744b466f31234ee70926592cb960c8701691c048bac754cba250e4ab1e583225094287038096321241fa5830b4965cb2e0d91c068fa38e22e9121c4d1e18311dcd63c9bd9961860dd46db83e07f83f6b1e37507f88d65c94d787ed63d0928314ce868833879c26a60e0c7599736905d498d2be4c61bb48885781609b50888aec4c80af0af06ed22220c418c16a36910e0dc29a93691338dc2990376a6791be378b6babd132099757a20f8e026e121215f446b191b80a0baf1e247a69e16c87044a1285104332a3ed1f64047630f69bf47484a77a396005d458041e3708688c63250b1d664cf474f0b6911f8b6c233c1f0edf33a7860e9189b73c233b8d1edab661d541f263c3441a215f106cdc27a392859aa4a744416e589573b0d905ec8dcf1e7844ce83fc72321b85ec8b6dc23950d1293a4a1aef079d37a4a178f26be0c487019c17685a8c51780b1e567c1ae0d6b18ce9a99722ea0fa38018798e3c1507c2d40c3cd3106ce00909b1348869d39af270a0e018998e07693761e76fd3c302f69a936ba6442f331916a4c7194498f65106f8aec2d4780a1dc5882d40d94c648a86eb3920cd86183368e00b18af8daa6d306b90dc84a0d0b13066cb2e0d73711b60db06d32cb95e81a137fa17109486e23da1b891a47e22eb1e51302c63809bfe64483836da65c5893223809bade10b2e6ee1c1965c70170042893349d0597377165c70116905ec5fe6eb0dfc7003649906511c40e54336392d1ec9467394c6cc6167c1ad6318c303422fa0d5b6c035adb4
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_1342_10 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [27,212,193,86,156,179,314,124,122,198,0,348],0x7fde0ffbc1ff583fef17fd71ffbcdfffc3ffb47fd65fffe5ff5c7feb97fff8ffac5ff7e3fff87fd60ffec0),(pack [233,193,86,156,179,314,124,122,198,0,348],0x17fde0ffbc1ff58bfef17fd71ffbc5ffff3ffb47fd65fffe7ff5c7febd7ff68ffacdff7e3fff87fd60ffec0),(pack [118,156,179,314,124,122,198,0,348],0x7fde0ffbc1ff583fef07fd71ffbe1fffc3feb47fd64fffe5ff5e7feb07fd68ffed5ff7ebfff07fd60ffec0),(pack [172,179,314,124,122,198,0,348],0x17fde0ffac1ff583fef07fd61ffbc1fffc3feb47fd64ffff5ff5c7feb07fd68ffec1ff7e3fff07fd60ffec0),(pack [214,122,198,0,348],0x7fd60ffac5ff583fef07fd60ffac5ff583feb47fd64fffc5ff5c7ffb07fd68ffad1ff5a3fff07fd60ffac0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := []
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c1 : ℕ := 0xb183131dc472281d6d472a58326f535ec504dd0624e551c098e2be0af457639507e838131c5b50b4066d73b4cd15ea65841e2bd1060aec9e619b0d12bc534c99d0cd88aa2e44d79285374b6a3929ca9b60a5827142e15dd32c2bb14993f68fa8e112858ea226a558e46e7947e4e64198312f315b50ce263c832584107883c41e20d99307547825a857509b31bf36f20c06b02f82c7110c8dc4437830700db49a836db11c88643116ba6f45f064c32037503f43582c00bd8db49a80cd066238a43116bdcdee76b6a79886263dc1c08ee375189e358
  have e1 : run 131 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 131 c1 s0 h0)
  exact h1

/-- The physical board with interior residue mask 1342 has no avoiding colouring. -/
theorem board_1342 {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → (1342 : ℕ).testBit (x%19)=true) : False := by
  apply certificate_sound no3 hit19 first last 1342 support 0x7fd60ffac1ff583feb07fd60ffac1ff583feb07fd64ffac1ff583feb07fd60ffac1ff583feb07fd60ffac0 (by decide +kernel)
  intro bit plant exclude children step run P firstState keep
  have stage1 := trace_1342_1 P firstState keep
  have stage2 := trace_1342_2 P stage1 keep
  have stage3 := trace_1342_3 P stage2 keep
  have stage4 := trace_1342_4 P stage3 keep
  have stage5 := trace_1342_5 P stage4 keep
  have stage6 := trace_1342_6 P stage5 keep
  have stage7 := trace_1342_7 P stage6 keep
  have stage8 := trace_1342_8 P stage7 keep
  have stage9 := trace_1342_9 P stage8 keep
  have stage10 := trace_1342_10 P stage9 keep
  exact stage10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_1 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [78,12,69,43,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdfabf3f07e7f4fefd1fdfcbf7f2ffff6fcfdbf9fd3fff5fe7f6fcfd0),(pack [96,12,69,43,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf8bf3f17e7e5fefc9fdfcbf7f2fffe6fcfdff9fd7fff5fe7f6fcfd0),(pack [59,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf83f3f87e7e4fefc1fdf83f3fefffe2fcfdbf9fd3fbfd7e7f0fcfe8),(pack [99,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf83f3f07e7e4fefc9fdf83f3f2fffe2fcfdbf9fdbfbfd7e7f0fcfc0),(pack [98,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fefd1f9f83f3f1fefe0fefd3f9fc3f3f07e7f0fcfc0),(pack [116,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7e4fefc1f9f83f3f0fefe4fefd3f9fc7f3f07e7f0fcfc0),(pack [59,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f4fefe0fcfd1f9f83f3f07eff0fcfc0),(pack [108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd1f9f8bf3f07eff0fcfc4),(pack [136,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7ecfcfc1f9fcbf3f0fffe0fcfd1f9f8ff3f07eff0fcfc0),(pack [232,134,0,348],0x7e7e0fcfc1f9fc3f3f17e7e0fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [259,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e4fefd1f9fc3f3f07e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f07e7e0fcfc3f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [108,212,298,20,286,50,195,154,222,164,115,134,0,348],0x7f7f0ffff1f9fd3f7f57f7ebfefdff9fe7fff67ffe6fefcbfdfd3f7f57eff5fcfdbf9fc3f3f57e7e6fcfd4),(pack [62,286,50,195,154,222,164,115,134,0,348],0x7e7f0fefd1f9fc3f7f17e7eafefc5f9fe7f7f67e7e4fcfcbfdf93f3f47fff5fcfc3f9f83f3f47efe5fcfc4),(pack [175,115,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc5f9f83f3f07e7e4fdfc3fbf83f3f07e7e5fcfc1f9f83f3f07e7e0fcfc4),(pack [252,115,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc5f9f83f3f27e7ecfdfd3f9f83f7f07e7e5fcfc1f9f83f3f07e7e0fcfc0),(pack [214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd1f9f83f3f07e7e0fcfc0),(pack [232,134,0,348],0x7e7e0fcfc1f9fc3f3f17e7e0fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [259,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e4fefd1f9fc3f3f07e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f07e7e0fcfc3f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
  let c1 : ℕ := 0x18a2390f7f31c3b00db16f32033d09e35210f5b9b124206d836c1058f70d0c9085c5578aba4a0832622aabf07bf1b419c0cd0dfc4554d82e5e66817d1e6546eb8a5c10db0c04df23c2bd6dbd05fe85b2e2a4024c73cc9c9e124f5b9b11c9e4070cc3cc931c91a20348508f2426797b041e3517a76067eade911821f799c7016211c04384188e2131c51212d97041b71a6980641844130a9159914b7a2ff2820346f458e58be109847d8491c405f45fe1b4090c4788ce4f59c06180f503ca9894e281b63c1c7009a48827ada8904864dba56b204e0287a3b9dd59ea073717d1c044654ad1c39e5c9b306d31cc700e5cf5b52acd8894420325f8988666a2e30e9805c6675d8528dad45cb493b0432516687919db70ce848bb300be268f91ee5b38ccd3a074299132723741e81d22740e842022f7882c66620b246880e0bb4bc5b38ccc91e8a9300c2959fc26226d11a0406771a56b3ccf0b5e124313e06d633b864e23441c8bb44b980614b5d15172340628ccd65d0eda97f1e590632c547e6423d088f295a4ed5bb8ede978cb1186578a64ca2c5289364994a511c7d2b54584da5c094091404bf339277cb914ad832921a3ca4a466c21c117cf9464e1408f50cba101d2b4f32b7930916d08ac6da83fa1c0337478aea06ac59057a0cd1159e0a19a0b51d745ec57a7841b508ac47d17b11105ec98c22b21ba9004412268bd8dd845658410c433044478b10e92108c6c4c41ac3586eb2523c1c35885b37aa31885c43a20fabc09302f6220a63c948c78375abc561e42637aac3c2fc88216e15d98b41ac2cba0c68f017d46357503586e220f86b0ddcc655749104ddc2f922b28604b54a146cc2948ac5ff9a696d08ad07f7831b54dc457a2d09234bd6f0817b91054493314c88cbc5de44d0f28cc569287017b1bb85de2ef19da6c90ce1ab222219d0921912d00640db444d4262128b684452da21308be3310d1928531f738aee41a28ec738a56ac3ded83312f7d7b4684cb2906624e15aa245d442499870622479d091043015781bfcdb084c2c60cc50725bd180abc08be48d17b57783ca7137a39c4c6861e666a992a6c091c3250eb0748e34281521cbc83ac463575035645f42657790e13384c7a65c96a6d636dd7705b85970be9b890991c34ddbcd595e74d
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [50,88,23,116,59,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7f6fefc3f9f83f7feffff4fcfdbfff97f3f67e7e4fdfc4),(pack [62,88,23,116,59,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7f6fefc3f9fc3f3feffff4fefd9fdf97f7fe7efe4fdfc4),(pack [97,23,116,59,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f47e7e6fefc1f9f8bf3fcfffe4fdfddfdf97f3f27e7e6fdfc4),(pack [100,23,116,59,24,214,134,0,348],0x7e7f0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7f6fefe1f9f83f3fefffe6fdfd9fdfc7f7f27e7e4fdfc4),(pack [51,116,59,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7e6fefc1f9f83f3fcfffe4fcfddfdf87f3f87e7e8fdfc4),(pack [100,116,59,24,214,134,0,348],0x7e7f0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7f6fefe1f9f83f3fefffe4fcfd9fdfc7fff07e7e8fdfc4),(pack [117,59,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f87f3f07e7ecfcfc1f9f83f3fdffff0fdfd9f9f83f3f07e7e1fdfc2),(pack [99,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f8fefe0fcfd9f9f8bf3f07e7e0fdfc0),(pack [127,24,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc5f9f83f3f07e7e4fcfc1f9f83f3f8fefe8fcfd9f9f8bf3f17e7e0fdfc0),(pack [31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd1f9fc3f3f07e7f0fcfc0),(pack [59,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f4fefe0fcfd1f9f83f3f07eff0fcfc0),(pack [108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd1f9f8bf3f07eff0fcfc4),(pack [136,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7ecfcfc1f9fcbf3f0fffe0fcfd1f9f8ff3f07eff0fcfc0)] ++ s1.drop 5
  let c2 : ℕ := 0x2bb115d31a70823916cd0be45518a8c050835f883e1180dec5db18f9c50b671c239b3cd4e101e741c116188e8300fbbc0188e1fa78386ad0941fa0d206688b11ba4f991f8e104722d9a17c8aa5b322bb18d09420225096a83945fe98e27ce95a74a8659cd91411ba3939114356590af0471e6c447e18f976de54997595c8318ec3584cb9ce8bb65b378128693fc1c22d5a656120b400f8274138a3024200bdc33444378431b56801f02ee0d183deb40393a100ba0713247c1803f09bb0f81688ece7492d50d143e09bb9b0bc843e071324792dc689730649b7318c8342aef31906855de8493c1c3389a736d0be53a05790ce06b88897320cd3c1d88e1af57826985f1479625a2803f6b072342714bb834e39387c0ba05d044b8d183df0b5aeac1960e89d036d07c14104a457506b0eb8342389c2b60cb479250a20891e8707954ca0e289d7246c29690105d199972485c41915dc6ec576f0743c917c8ad3233a10cbd0f2a244ebd82e4532020f251e4b1f5db2212634593065376a6364041e4a47d200e0232f8ed275ebc35d12e297444507865029d714487141999724eb86020f4311cba25d00dbc190e4e7425b2079f11d72f41932e83ce3568300d383cf5dea3e330d9750b684922808d685b2341c4e6769a76e9d7543e048d83acc6c440b798528d3910b05f98b87a0db505d442ac4084d47caeab204e949f636d41d53a08678ddac409471bb45d2860e947271a3079d1048703009c9ce2747a455123614a48d83ac2960ea5e430087c03d048f2340cec65f1bb1a7079d33cb7923592183c832f19db79c41a1e83a52d4491a74a44b928dc6475c5a89d70c04c47901a2150ce6011a18cec3d0e328ee16a83223580cc8bd8eb8c787191d7118cf215c10df0ee420d1a1a20467632f2560cbc68633b3ae289094825a118a870eb85dc2e832051747272f6ad450ba74c0f29d30ee4da52bac8121931db0f2ad45448333426117c8fb1da3a612b0e4832fc46bd1db4b32566287943c898f2f2476c90c45f38997648d033b197d1e48d04860f222e89401f03898d0d0ce4446312235b4a77251228146865d01998cbd44821f446d1d494032f32107a2ba49f34cb51e5b4a88d36a0bb83225c8197b1e08825d02268cec6627094f5a73d69230c9060db0628742
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [88,58,13,50,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f87fbf0fe7f4fcfc5fbf93f7f5feff9fcfd1fbfd3fbf6fe7fdfdfd4),(pack [108,58,13,50,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f87fbf0ff7e4fcfc5f9f93f3f1feff1fdfd9fffc3fbf6fe7fdfdfd4),(pack [79,13,50,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f0fe7e4fcfc5fbf83fff0ffff0fcff5fbfc7fbf27e7fffdfc4),(pack [21,50,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f0fe7e4fcfc5f9f83f3f0feff0fcfd9fbfc3f3fe7e7f9fffc0),(pack [22,50,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f0fe7e4fcfc5f9f83f3f4feff0fcfd5fbfc3f3f77e7fbfffc0),(pack [89,32,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f0fe7e4fcfc5fdf83f3f0fefe0fcfd1f9fd3f7f07e7f1fdfc0),(pack [193,32,77,31,214,134,0,348],0x7e7e0fcfe1f9f83f3f17e7f0fefc1f9f83f3f0fe7e5fcfc5f9f8bf3f0fefe0fefd1f9fc3f7f07e7f1fdfc0),(pack [232,32,77,31,214,134,0,348],0x7e7e0fcfc1f9fc3f3f17e7e4fefc1f9f83f3f2fefe4fcfc5f9f83f3f1fefe0fefd1f9fc3f7f07e7f1fdfc0),(pack [40,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f4fe7e4fcfc5f9f83fbf0fefe0fcfd1f9fc3f3f07f7f5fdfc8),(pack [60,77,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f0fe7e4fcfc5f9fa3f3f0fefe2fefd1f9fc3f3f97f7f1fdfc4),(pack [89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd3f9fd3f3f07e7f0fcfc0),(pack [98,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fefd1f9f83f3f1fefe0fefd3f9fc3f3f07e7f0fcfc0),(pack [116,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7e4fefc1f9f83f3f0fefe4fefd3f9fc7f3f07e7f0fcfc0)] ++ s2.drop 10
  let c3 : ℕ := 0x2da3c01890832371a6505dc6d54cfa65037c19057626342c71c42c20b205912030fd931e90eb1a2c2107c5cc8302e807085a498d21cabc059086e0e0c7085ec1c22d5a6e463e1c24e61610db647b4370b98384f47a56d2b43d11ba8e391f83835e21a14701174b1aaf11cda638b6f48ce230f0c36910f12fceab7429abad71494f7f90bb3344ac24e25fa46520f7535cfb311438cd8440cdcd1c69fe0fbdce9e6434610b3cf56f52178dd10983821c28648d0ee83215a5695dae62b8c5960c2837e71236d8704614afc2da1b6ebbc6011a1c6e88fc3c013ac85c7709fec4dcd0e42a35538e140911820d5c157883843c02ee3cf611020b7add21d6355ec1a30d10dac6d54cf11f8dab34e17b0b99102f0618f9c0435b0672484330e381c2af647013ae1bec489c8d3c389157506b437c31fba09bf8dfc19158d1b6c84c9944cfac6931a6e30c33c093281be57e16606847015751bb430a99f58d07083129b10e111f85ec30a0dba10084cf0642f5748bfc1c24d88c282fcb53393c72063e3423938c286142f642f277c3f4f444339d303ca30217b1c4e4524264cfbc14bfc6db173471106c57c22ac18837c1b64191ba889817d36b419d320458186ac8c36c72711a27c964630d6f8c76dba66ee2d1a12d5e86ec22a07050ba5fe0e0a0e10708324d3872a8ea6ea36c115c3305d82e826c4ded6007820c7e38a2e70e1471497e2f637b070a8f29920b01c0063e1ca6370b905ed4858e2a13136271c0e1264a38e17e4d51bb238a5db23f1284e5c17e576070934e6f6628866e6873274ff22043131c07105200dac8324c6bc015d898d8e03dad3621905764c7d3281c220f95ecdb28354410708dc6c51a5f8c7c3588817840bb8e2647b44a96d063f08798fccee10eb171730624884af42da1180dea1c278286253208417828b6c310c4c36b20d9e6b1c2623a6c511a4390c286260fe5db8339ba830c2fa0e08b4c5a285e3841c208b047ba42c189098aeca42c188604f080e0a12de115dc42e8b4c5ca8414c690c20c65db78186708f69a717285845a657b0d18c7caf66d918fc18d06a454213862132ef0558d21060ce4584d5113061470157a16d2bb81ac62895d8b442e462dd1fde0084c37516a8dc75dc0d631445cc5763768bb9e106ea37f2714e109a7
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x42010755e41897810b7106846b625a65084c59f376176037c4690cc214d8dc30a37aa6515f81be38427148c03020c851d55e847237111048f66ed0c2968237647e17b07085c841a0cd95f4af89c52be8704af0dae83436b90686d30c80b488824261a22281e04af49932bc83d0cc42134d7c332e0c5bd07043362dc7834c716205fe389ac8833285b0c2a6343cc6e321791063769a742020d0bfcaf20cd8d1a3761c26370b903373242479c21e0e4a34e6109a3765ab0e09c4c88217e18531b8e261c157a110430c84041a11055d62f61728b8d8dc5f737ab1b83462e437f06243311bc218a0c063e19941b11ed31a163aee3c2a1203025760af0862b102cc20c9634445234c240e00dd458d1bf82c698d0c89b6cb3034258d2634dc685e2359c05e046e34ca57b29004692cc1c0533e6ed6242634dc6994376a67c32098d1852bb0312c6e1851b6ce2085e58d967d8dc1c24d88c285ec2ee2c21bd931a2bc5780b00dc698d4c88b010607272da15d888230217711ece4ef0b177419061498d418115c39441f25996806044600e5419de042ee62406ac61498d418058db495de3b9d7721207011771c7037c30220d0bd85ccaec15e0b9868847b36da1b91741ef1a3578a8fd74225146e83d11c723f5d4c3835e21a14701174b1aaf117bce6d31c57662310681f057a372c312786aee189c6d68346620b9a42eccd12b093897e919483dd4d73ecc450e3361103373471ade939a834106dd4de7adcc5bd485c6d24bf39b15da644f060e087085cd7315c62cb06141bf38951f43823691b091ee8fa1c139b5778c023438dd11f878027590b8ee13fd89b9a1c8546aa71c281223168288c5bd0834bb85dc7830be10685b41b48828416f5ba439870ee7320579521c37c2e60b1dcc463a30d41a46ec5cc31d4fb2c686882e68f29bf96584542f7e244e469e1c48aba835a1be18fdd06bb86fe0c8ac68db641a4ca31202c098d371967de04aec4cf8c7430a6ed2cc1c055d499f0e10625ba86fe36da0d08fcf0642f5748bfc1c24d8a0d05ecaec1731068b542ee62585813222db0c8115061259f4298d1868934398f90bd0e26d5c48abd1398190217abd138a2ee2d5057837e2ee3842bb02be1912cfa64510648f0e090685dc6e30c811ed39841d36a8bd8e4e42f
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_2 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [78,12,69,43,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdfabf3f07e7f4fefd1fdfcbf7f2ffff6fcfdbf9fd3fff5fe7f6fcfd0),(pack [96,12,69,43,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf8bf3f17e7e5fefc9fdfcbf7f2fffe6fcfdff9fd7fff5fe7f6fcfd0),(pack [59,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf83f3f87e7e4fefc1fdf83f3fefffe2fcfdbf9fd3fbfd7e7f0fcfe8),(pack [99,32,127,89,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1fdf83f3f07e7e4fefc9fdf83f3f2fffe2fcfdbf9fdbfbfd7e7f0fcfc0),(pack [98,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fefd1f9f83f3f1fefe0fefd3f9fc3f3f07e7f0fcfc0),(pack [116,31,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9f83f3f07e7e4fefc1f9f83f3f0fefe4fefd3f9fc7f3f07e7f0fcfc0),(pack [59,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f4fefe0fcfd1f9f83f3f07eff0fcfc0),(pack [108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0fefe0fcfd1f9f8bf3f07eff0fcfc4),(pack [136,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f83f3f07e7ecfcfc1f9fcbf3f0fffe0fcfd1f9f8ff3f07eff0fcfc0),(pack [232,134,0,348],0x7e7e0fcfc1f9fc3f3f17e7e0fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [259,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e4fefd1f9fc3f3f07e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f07e7e0fcfc3f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [126,260,202,60,298,251,232,134,0,348],0x37f7e0fcfc1f9fd3fff77e7f5fffc9fdff3f3f77efe5fdfc7fdf83f3f5fe7e6fdfe1f9f83f7f07f7e1fcfc2),(pack [135,260,202,60,298,251,232,134,0,348],0x37f7e0fcfc1f9fd3fbf77e7f5fffc9fdfe7f3f67efe5fcfc7fdf93f7f1fe7e6fdfe1f9f83f3f07f7e0fcfc0),(pack [210,60,298,251,232,134,0,348],0x27e7e0fcfc1f9fc7fbf57e7e1fefc1fbfe3f7f47efe5fcfc5fdf8bf3f1fe7e6fdfe1f9f87f3f07f7e0fcfc0),(pack [326,251,232,134,0,348],0x7e7e0fcfc1fdfc3fbf57e7e0fefc5f9fe3f3f07eff5fcfc5f9fc3f3f1fe7e4fdfe1f9f83f3f07e7e0fcfc0),(pack [336,232,134,0,348],0x7e7e1fcfc1f9fc3f3f17e7e8fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e4fcfe1f9f83f3f07e7e0fcfc0),(pack [250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [259,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e4fefd1f9fc3f3f07e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f07e7e0fcfc3f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [145,117,271,5,164,269,3,108,214,134,0,348],0x7e7f3fcfc1f9fcbf3f5fe7e0fefcbf9fabf3f67efe6fcff1f9ff3f7f0feffafefd1fdfbbf3f07eff3fcfd6),(pack [127,271,5,164,269,3,108,214,134,0,348],0x7e7f3fcfc1f9f83f3f5fe7eafefc1f9fabf3f47e7e4fcfe1fdff3f3f2fefe2fefd1f9fabf3f17eff0fcfd6),(pack [70,164,269,3,108,214,134,0,348],0x7e7f3fcfc1f9f83f3f17e7e0fefc1f9fa3f3f47e7e4fcfe1fdfb3f3f2fefe0fefd1f9f8bf3f07fff0fcfe4),(pack [96,164,269,3,108,214,134,0,348],0x7e7f3fcfc1f9f83f3f17e7e0fefd1fdfa3f3f57e7e5fcfe9f9f93f3f0fefe0fcfd1fdf8ff3f07eff0fcfe4),(pack [135,164,269,3,108,214,134,0,348],0x7e7f3fcfc1f9f83f3f5fe7e0fefc1f9fa3f7f67e7e4fcfe1f9f93f3f0fefe1fcff1fff8bf3f07eff0fcfe6),(pack [192,269,3,108,214,134,0,348],0x47e7e1fcfc1f9f83f3f57e7e4fefc1f9fa3fbf07e7e4fdfe1f9f93f3f0fefe1fcfd1f9f8bf3f07eff0fcfc4),(pack [157,108,214,134,0,348],0x7e7e0fcfc1f9f83f3f97e7e0fefc1f9f83f3f07e7e4fcfc1f9f83f3f0feff0fcfd1f9f8bf3f07eff0fcfcc),(pack [213,108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f93f3f07e7e4fcfe1f9f83f3f0fefe0fcfd5f9f8bf3f07eff0fcfcc)] ++ s0.drop 8
  let c1 : ℕ := 0x83a976c4142e7172b705bf2b2d18fbc0c63e88142ed1d237c9fe2e390e8da45a3579bc3931a3092d19b48b08f0041c85d10671be4de1c010730673759b4830a2e3169a634daa1b642e8c3564416a4e29c4a3b4b2322a20d46128bb44095d462a472990d1d0b8e315160d1d0b8e8392e3c19d6465ab58dcc9e63230a2ec115d5f883838096d1e0083416920d02bc6f637520d4dd91be8de0af42e66e38363c1c88ab8a3b426e93e49ba0fdbc21c086f6397118131a84017257710691c44d4a714e384264d49c20dda1bec4bd2011064602d106bcdd4c490d605d42e61a443d31255e04572ed8c743565850d20c7d5ea31d0d216105ec34442e27145f41ab0b58690e106fe8e23c145c87146ea107532070922c11555d41743751c50b6a5bd17be240e1131c5912714e389cc3840b482ea6db2be0c748b0f050e51c50dec31d0ce1bf862a84138a16395d42bc1b042d91418900cdcc91e1a9c56ef05d4e106fe18591a563434438086b1e0a70938a06b1bf46d6380a0d04787360ba907638b89117b96f43589cd22a91343498987022bcabb42e423f216c30a834121d1e08f49cd5750b905a51c44e7d74939a44d41a2100356701185ac683de1f939207e4e02aea23f5761e1b4ad78f0c54dda5a2b9791f8ebe61c41a267d65ab1a380a2083f29cd2c20bd861a2bc0b5961084e6d61641b5883230dba147108b047e0d6523e3dc3574eb91f9e6a45817b3148bee5db22c0c348aa7142ed976e0c671479aa1c4bb631d18f8c563886d62d120c035834e1a127f95d47144cf2ba9e0a5bd0d6383238845518587283841c14250bb8b441f70f7ac6965a9922391c205b8838c480b48e3817e38e273508041a5750cec30a71c2de90bcdd841a2c69614358aea2da8bdd5d46f64cfa6ec6021a42d511303581a40e541b5e0e86f1ab0d1912815f78212cc6884860f857516b9088a51521106819b22f8c2c3841c1b980c7c3301c02d5915d5e88382e8123d608af437615e0b181c1369866c5dc19bb989ba88a8afd389626e3db5d48442bf0384c47a5152106ac346aea07bdc7a4b344a0d121114a2a420cec6161c1b9821bcdb641d37b15d90ba9bb0d21b8884caf321d1074336840375312c2fd31f38e10bc8342e30c3b7e933e9a64c6aba83849a938e2bc8e4e9a9
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [155,13,336,62,43,213,108,214,134,0,348],0x7e7e1fcfc1fbf83f3f9fe7e9fefc1fdf93fff07fff6fcfe5f9fc3f3f0fefeffcff5f9fabf3f07eff0fcfcc),(pack [195,13,336,62,43,213,108,214,134,0,348],0x87e7f1fcfc1f9f83f3f17e7e8fefe9fdf93fbf07eff6fcfedf9fc3f3f8fefecfcff5f9f8bf3f47eff2fcfcc),(pack [77,43,213,108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f93f3f0fe7e6fcfe5fbf83f3f0fefe0fcfd5f9fdbf3f07eff1fcfcc),(pack [89,43,213,108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f93f3f07e7e6fcfe1f9f8bfbf0fefe0fcfd7fdfcbf3f07eff0fcfcc),(pack [98,43,213,108,214,134,0,348],0x7e7f0fcfc1f9f83f3f17e7e0fefc1f9f93f3f07e7e6fcff3f9f83f3f5fefe0fffd7f9fcbf3f07eff0fcfcc),(pack [51,213,108,214,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefc1f9f93f3f07e7e4fefe1f9f83f3f0fefe0fcfd5f9f8bf3f87eff0fcfcc),(pack [99,213,108,214,134,0,348],0x7e7e8fcfc1f9f83f3f17e7e0fefc1f9f93f3f07e7e4fcff1f9f83f3f2fefe0fcfd5f9f8bfbf87eff0fcfcc)] ++ s1.drop 8
  let c2 : ℕ := 0x42e8c7c8fc34d1015cc0e2907f852a7cac1707f5a9ac8ee745a30d2068ce6c1e75a891f9e6a1a310507bd6365fe101c7695e01fa255880a6989eb101470095675f1a687bc3ceb23833d1ede0434e8443c0c34619c39b87bc666f3123f1c508fc6fe8648d143ca1ef0f3a73ce1019c79097f85f4f212d18c261811c4ba591315d62d136926343105a20d6a0e483ec4b2da91605f498d1718b4d60e31f2d58c350ce30b18fe244decdcc8df068d32547415e05a938a2ee37b1bfa8e81743a51d282e8454831a7313226fe4e620c2ba45fe8e5a731e5434424328258ea85d2fb976dc411be4460be938a34424c11308b01750d61c2486082f4de11ec8b02bb4dc9c248b15df2d5882910247b2392104b562bb15d868c5826f6aefc19c61306315da204b5699f389d74834816b16920ce3881729920bea37815e2da86d88f688c58810602ea6ea2264182bb63a543d08093731bc8ed13c06c01fb10146f21203092d5a104e1388f23dd77c5df067623916238906359185a82be41b783c18c8af5df41a8c24f426559a5b8cd6a2f07aef8b04da90632d5d76c4b547438e2698b564602d58c3461630142e90e8bb631f18edcd10b89c537b1bf8e244723801c210dc6fe0e51610af89cc25a9c9c85e9cf0b596a85dc16a184a2042d4460833c80cc2a71c23ddcc05ec2ee25196ad31a58439b11ec4151c436d9c2131a42638486ade0016a6d6a730dfc8308ed1c2138aaea0ce1bf85f4c634d4c72d070aea6ea1ba96342efaef8d65102ae922a16102d44a322c16ac6131c4217b194b6a17525196103481ad1849c4ae60833591c19c6849d723dbcd68f6c6516847008e446937f51d057816a8de3c843ce64c79a99c264932417d17f8b5630986047106121b618ea234b561b62d5c76a0ff067446ac88bfc5b50bac6f1118f03230273cbfc7428de26788ae31f4259c4c5f48ab2daa634dae5bd0d61b485def0444691ed64773a2262bac48623c18a8c360ff4745a88ccc8fc5c7251d2603e15db18a8c360ceaf363712d71221f92cfc8090970635a9b20162109318fb8356921f81a1a2356a6f33591a0c8e289bb8ed0671e1ce0c45f43311a15deb979d7e38906c8661cde19836039ba2050ba9902d5a12ce28af09b4b1916a62d320c3d3c2eb5db185c70312e454
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [172,81,232,134,0,348],0x17e7e0fcfc1f9fc3f3f17f7e0fefc1f9fc7f7f07efe4fcfc3f9f83f3f1fe7e1fdfc1f9f93f3f07e7e0fcfc0),(pack [270,81,232,134,0,348],0x7e7e0fcff1f9fc3f3f17e7e8fefc1f9fc3f7f57efe5fcfc1f9f8bf3f1fe7e0fdfc1f9f93f3f07e7e0fcfc0),(pack [298,81,232,134,0,348],0x7e7e0fcfc1f9fc3f3f57e7e1fefc1f9fc3f3f07efe5fcfc1f9f83f3f1fe7e0fdfc1f9f93f3f07e7e0fcfc0),(pack [98,232,134,0,348],0x7e7e0fcfc1f9fc3f3f17e7e0fefc1f9fc3f3f07efe4fefc1f9f83f3f1fe7e0fcfe1f9fc3f3f07e7e0fcfc0),(pack [251,232,134,0,348],0x7e7e0fcfc1f9fc3f3f57e7e0fefc1f9fe3f3f07efe4fcfc5f9f83f3f1fe7e4fcfe1f9f83f3f07e7e0fcfc0),(pack [336,232,134,0,348],0x7e7e1fcfc1f9fc3f3f17e7e8fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e4fcfe1f9f83f3f07e7e0fcfc0)] ++ s2.drop 9
  let c3 : ℕ := 0x393a2cd3b04be8ed9d091744a3504a7ad0984a366b9cd8e4e2478f30c503930b890accf1174f322ee5cde67831498e0705e911c03b78d8468c2021ab1d709408bac464191718344991335d45d08883e1791eb64a045d62320c8b8c5c620c05906d31a31770e398900f21bf8e293170e51c9f1201e44181c9c3921ca42620d06283581ab38c8eb834e51588c46f989ec4622ea0c8b8c5ae1c9e0c85dc41a0cc51064722f1a130c144ab248178c3953221069c9c6b10b884412fd17ca1951792613fd0b85c117f8c1421fa3bb8c92242dc393980a64c3b885c1ef0442799c4f3cd49484a12e812848fa84c30520d83849b1832521ce4e834832213313c83418a07251641c20e0c19290e7278e00da04068415769bba0bada40b5965cdc4c4c417a14de106d863c9b88decaedc489c00decaf5576a64a0c06ec783267c68c71221d11323df0624fa0c9d0e26ee4e7bc350e25e33939b560d6486628a1c0e006f61a120d8e206681d622ca6390924383cc917473899e17fb11b09282fd1d8b44b1a22ad74932a836783318ce241be78426a7122442213a0d436c1af57a95e4e2417e1648b042e82d3420a6ee68974b24791f512887023e976c37e30223e8c7c5dc47a101aba98c8701786a17836e82f0c32650e0244c4d4a6a43801c10dfcc9d31c71442ebc0a0cf07536a061e8f25760c341895e016a18f86710ba8330cd9c8c3d0f02b981c520ce6d46258b948fc1881728c7d08231f171c1d43102e516995de382dd341c971cb56c8098ea8b917a4dc0f2083497c833420c1d68e81a40db1bd833616a2390c2e40507f417c1d50724580d25ce98b419bb9d1160e381e8217066c3deafd83ab6e49664a4c48068ee96b53c46c1fd64688338a4710e2883557e9b693b0c770fd46e88fca095173c243e049979026f068647e63b868c33988d4ec07a16445fe22652626384994ec07dc3e0b2336a0d0c63e5d15a48d0ce38737782ac14b565db41a9c50830737632470290030b1011c8e8e91da38a17471235db4d30bd88c0833425976c87419837b10e834871238006608e46f663b9638bb631f2d5868c33706423f1610af84601770bd85dc5ab3841b550be16b23d96105dd1bb24ca2045c81b6184bc1cdac47e1721c205ec8308e08c750bb60b83f968c6131da
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x661a2086883420f78d18e267091a31d7145e3a42348d1068c60245d3d5d6442020f212610f24b31a31809372f483c1b8c9bcc2fa17c1770eb860a30128645f11c379037e8618c7943cd1e48d045f37fa69df24a2f4e74ca170436c30116403ca46917d3c3d3768368331c04e2630aaf23c143949b22e286b9e1f5f42479c4c35a60a2ee0d197043683015cfd164f45c4f3d42ba874c25f98ea17060a63aa209068441596cc8aba246823411f8406a1b1012262648f06369a0d264460aaee269d1047131b40d60af084c576070664884c50d9c72bc06f538932c46c07097a80dd2678358184861437e2e422a8eb0313487ae91d71e0c1bfa42a0d1c646ff57912408f670978791ee8fb5dea43aba85c8708b9b9809e8b0881724c70b5630979a96ac6135d136b4c908830641a74d80e00315a4186b10f44b330127393735dc4dca19e0cc47e3898d0cdfe60124c2d70bb85e48329c4c3925dc4e7316864e47e19391f89582dc36b213089b5d14e707e46ac3463055778bb8e462ee5ccebb8713b99c2e139c9bb99e11368ed47625087953769b92ee0d3868c3562f217705ed88c78311edc64cb245d12cce743581ab33a868d07c0e01c4ebc11c96e123631310b84f5579211087938e2e086d860a198a6a46768674dd9260404e470e48c3145e88242628bc96ca23483091d9864be7adae7c7586021d24700c154872d023916b8f0f1aa88789b27951ac9dbc3f47603b787e4c125e45c624685342937a3a3d84d23b87ca23146f6a6710138cceba73a2598c2868c2213052e307588f4277c2d890c3a41d213bc74884cc485208c74cea50da78e650327110dcc043a9e38e007246190805159c06678f5b2ee33cc6623273053362934a247a4437a0fc6027bf98286d8dfa1231dc042c7955b7c7986847954ff3e49456cf34f18d804041ca42e33aa63830c7bfe2313c71c01b04c6970436c3010968a043b885c1da04427994eb9d813be5e3234abc85b89d7393879c394a103b04774b909fe28e9dec97e5021dc42e21102213cca8bc930f5b46823d8b4063a33419a06e8a082521260c255f4334198290e8363802100b564432f18728b904981ba1e661a8b8a3aa19d0e98b8a3cc9e64f0c772a5699c044389e1ba1e656f2b513a11e6442c36c3093d6d23460a
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_3 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [126,260,202,60,298,251,232,134,0,348],0x37f7e0fcfc1f9fd3fff77e7f5fffc9fdff3f3f77efe5fdfc7fdf83f3f5fe7e6fdfe1f9f83f7f07f7e1fcfc2),(pack [135,260,202,60,298,251,232,134,0,348],0x37f7e0fcfc1f9fd3fbf77e7f5fffc9fdfe7f3f67efe5fcfc7fdf93f7f1fe7e6fdfe1f9f83f3f07f7e0fcfc0),(pack [210,60,298,251,232,134,0,348],0x27e7e0fcfc1f9fc7fbf57e7e1fefc1fbfe3f7f47efe5fcfc5fdf8bf3f1fe7e6fdfe1f9f87f3f07f7e0fcfc0),(pack [326,251,232,134,0,348],0x7e7e0fcfc1fdfc3fbf57e7e0fefc5f9fe3f3f07eff5fcfc5f9fc3f3f1fe7e4fdfe1f9f83f3f07e7e0fcfc0),(pack [336,232,134,0,348],0x7e7e1fcfc1f9fc3f3f17e7e8fefc1f9fc3f3f07efe4fcfc1f9f83f3f1fe7e4fcfe1f9f83f3f07e7e0fcfc0),(pack [250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [259,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e4fefd1f9fc3f3f07e7e4fcfc1f9f83f3f0fe7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f07e7e0fcfc3f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [127,81,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfedf9f83f3f67e7e7fefe9f9fbff3f37fff6fcfd7f9f9bfbf87eff4fcfc0),(pack [88,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfe5f9f83f3f67e7f5fdfc9f9fb7f3f37ffe4fcff7f9fbffff07eff5fcfc0),(pack [165,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fefe5f9f9bf3f67e7f5fcfc9f9fb7fbf37ffe4fdff7fdf9bfbf07eff4fefc0),(pack [51,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfe5f9f83f3f67e7e5fcfc9f9fb7fbf37ffe4fcfd7fdf9bf3f07eff4fffc0),(pack [164,119,260,89,118,154,0,348],0x7e7f0fcfd1f9f83f3f07e7e8fcfe1f9f97f3f07e7e5fcfd1f9f97f3f37ffe4fcfc7f9f9bf3f07e7f0fcfc0),(pack [176,119,260,89,118,154,0,348],0x17e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83f3f07e7e5fffd1f9f97f3f37ffe4fdfc7f9fdbf3f07e7f0fcfd4),(pack [137,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83f3f07e7e5fcfd1f9f97f3f97efecfcfc7f9f9bf3f27e7f0fcfc0),(pack [146,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83fbf07e7e5fcfc1f9ff7f3f97efe4fcfc7f9f9bf3f07f7f0fcfc0),(pack [98,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f87f3f07e7e4fcfc1f9fd7f7f07f7e0fefc7f9f8bf3f47e7e0fcfc0),(pack [107,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9fc3f3f07e7e4fcfc1f9f97f3f07e7e5fefc7f9f9bf3f07e7e0fcfc0),(pack [116,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcff1f9f83f3f17e7e4fcfc1f9f9ff3f27efe4fefc7f9f8ff3f07e7e0fcfc0),(pack [126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f47e7e4fcfc7f9f83f3f07e7e0fcfc0),(pack [214,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07f7e4fcfc1f9f87f7f47efe0fcfd7f9f83f3f07e7e0fcfc0),(pack [222,154,0,348],0x7e7e0fcfd1f9fc3f3f07e7e8fcfc1f9fc3f3f07e7e4fcfc1f9f87f7f47e7e1fcfc7f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [51,213,156,136,249,89,79,250,134,0,348],0x97e7e0fcfc1f9fcbf3f57e7f9feff9fbfc3fbf37eff4fdfc1fffcbfbf1fffe8fcfd5fffcbf7f4fe7fcfefc4),(pack [60,213,156,136,249,89,79,250,134,0,348],0x97e7e0fcfc1f9fcbf3f57e7f9feff9f9fd3fbf37eff4fdfc9fffcbf3f5ff7eefcfd5fbfcbfff6feffcfcfc4),(pack [165,136,249,89,79,250,134,0,348],0x7efe0fcfc1f9f83f3f17e7e9fefd1f9fc3f3f77efe4fdfd1f9fcbfbf0fffe8fcff1fbf83f7f4fe7fcfefc0),(pack [279,89,79,250,134,0,348],0x7e7e0fcfd1f9f83f3f17e7e2fefd1fbfc7f3f17f7e4fcfc1f9f83f3f0fe7e8fcfc1fbf83f7f0fe7f0fcfc0),(pack [154,79,250,134,0,348],0x47e7e0fcfd1f9f83f3f17e7e8fefd3f9fc3f7f17e7e4fcfc1f9f83f3f0fe7e0fefc3f9f87f7f07e7f0fcfd0),(pack [193,79,250,134,0,348],0x7e7e0fcfc9f9f83f3f17e7f0fefd1f9fc3f3f17e7e4fcfc5f9f93f3f0fe7e0fefc1f9f83f7f07e7f0fcfc0),(pack [88,250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f17e7f4fcfc1f9f83f3f0fe7e0fcfc9f9f83f3f47e7e0fcfc0),(pack [97,250,134,0,348],0x7e7e0fcfc1f9f83f3f17e7e0fefd1f9fc3f3f57e7e4fcfc1f9f83f3f0fe7e0fdfc9f9f93f3f07e7e0fcfc0)] ++ s0.drop 6
  let c1 : ℕ := 0x2179e0d8c70dc31218508d22e639187bdbf298cb9b96305a42e663b92d4dd483736920dc62ac6e628bc3ce2484937f0b918c69fe4cb058c3850b87b12d2062b5d84ff219d06e2db164a0c42fc84941bdcea640b4917186dc8623270e4a742ba25e344c432614ab7646842499f4188234ac6a3826d6ae8c7e56b7480462a38e1935d14c952f03941c9a569dea19275c3c713b1164f353da27f84d82333d52ec49302582761ea8caaf5b11d8e388f64691864c716a075c0e14702bb120226951f1e104bf7b1d1f08e44694caa73531c8318e0bcd18b471c9901bb43822c936926388987011861c9110244c391a6c48983024c911a46b044c181264abb0f081a22251e1e1c023d07248d2b040cc064083a5a00e0a0c86c10605821bb45dc6ed43ca12d0706ed38087043801bf0df8704604afc3769680e105980df47119288c612714046f8a37101d7d0758b8c7bfa738ce83583b838cabe87951103e48c7464a1e00ee0a04a2f25f89acf06b2c0d69284c743569b02d71448a2f7a827fa0cc2f838086b6956f508442c40e263560fcc8a6e7a9065aa1260bc935e5841c4c68c8be3300e916348362c257520c85d83898dd0bb90c84c799c16b86e20f7dcca378f4645f07bd6b871350408583deb2b7c9cdd139a5d05ae1c4e0c8258715177117d31a45919826405845a9989e90f5d423407091045d08de22f96b931a2ee212a6351bc389c1913fc8f44680ed448f1c94f55744c7747f101a90695a8987a207904072133090e9093219c67f299cf2a2753df998123891c1e00ed29573603df99a048e257384c7158cb31a12b86b435732822086b88d173f441432e92f0cb1d2990cc971d2220d1e5068f0b18a420089af0f105a1331201c218a0df10bcb828492178c158a00d5a47039389c4834c8997420b38e091e6bc3140e49e6441a9cf9944ca10985c80d6d2a60e83a41b626f0392314b9f96d510460a1be17215e884c38e091e6bd328787bd40dfef0622fd78074836044147c1e0c1a32c8212843d31c234a17133e24e8f80be263860223da468cc0b1a44c41f87583a45ce4701e9060a1ba1808c2436c8ee99a0748b8aaf1574843ab82a568c30e26e46b9d2c890e07132ff2c896327100d697f8e023449a2219c5f25a2425226035cf5059123409baa2f
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [116,184,108,203,97,250,134,0,348],0x7e7e0fdfe1fffc3f3f97f7f0fefd1fdfc3f3f57eff4fefd1fdfbbf7fcfe7f5fdfcdf9f97f3f07f7e1fefc0),(pack [138,203,97,250,134,0,348],0x7e7e0fcfe1fbf83f3f17e7e0fefd1f9fc3f3f57e7e4fcfd1f9fb3f7f0ff7e1fdfc9fbf97f3f07e7e0fcfc0)] ++ s1.drop 8
  let c2 : ℕ := 0x393c6e943236cafc52b4b195d836d90e6e615f82c852020c09e3247dd493fc5b318f96306882fa9a2123d680b76292be4a90ea3711808ce688612b9857606ad3441b057e2e828828338d143957300b5a1002e61c125208749a51c438485ac5906e32d11c045a441c20cc18c63a41b4190b202d699498d16ac3948400b98b00590b0f2ed8c750802d299415e13fc7131850bea6517300d18b99c186da4c786ac5cd31a2221bae6502f60d1c7108f647b1850c09630db83053c0839446b5914240e110dc0fdbdb8eb820ba56931c43a36825f4859128de9313b3a9412a3710b1e1ae60a418fc1d709a42291c3880dedc8a066c08a120e47e455082c6b106c66f9bb509531c455117c38035858d62510b95ec1c74c9a6395de4504242388a091862208392a0918657626484a41b5cd10c048407192d005de8671a2c1f4dac1915879b54b444263719b69b4e2ef83e934a3897340cd8b718b6b8c7191d7314070123d1c9890c1ca31431b6bb05844680db2638670334623291e84aae957e2bb03681b61809e7a77333862326c55ec99c22626c5338515b8c99bf4bf9a252b63bc75c3093c3d4201fb10198506ad8948323709b703466e11d7d65673a0fd62508fc7275c607e0ebe1f74e6cd883f651da50dce043a77379e8874ee75ec5168d19b851c02ee52fd1741fb46818c11a07b345d5cdc9481c939d07ec68d8949148d091652291a131403f6f6c26927f8eb83681e50dfa97e1c15752d2311d4bf45922820c55e02508dfabc0a1883219a09a532423f07c0ce89cd23e8724e4e6305a8bdb09a4b9c86e4350c9864c4ef87283850883aa0f78c98f2ab9c5751140a184ff391a0c47273180e38c487732520d649a4f29a50d1fce948341602d216ec3dc3b9c350ee636045f5801750358a3fa281164b400f7cc70406f357191d708fc346a438d80ebf362aef2d211a060a2ff1d7117c4ec3b9cd889d820346818286fa3589b04d1040731c5ae1e5448823c3b9a261ed89fe1b00d5a4524f71cc93ba8f030d0c490e9e695d1852923c3f62291019dc18ea9fe4592954c2437445f2954c255d81b4576238131c9ba48a49a5496122574a3de3683ae2341ec71d345f28f946ee32831228196531a4e8576139a7a9631a2c85a10b61b6113438173a6f3267d1e6f47
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [252,97,100,62,107,118,78,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe5f9febfbf47e7f4feff1f9fdffff37f7e5fffe3fdf9bf7f1feff0fcfc4),(pack [99,100,62,107,118,78,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe5f9fe3f3f07e7e4fcfd1f9ff7fbf1ff7e7ffff3fdf9bf7f0feff0fcfc4),(pack [80,107,118,78,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe5f9fe3f3f07e7e4fcfd1f9f97f3f37e7edfefcbf9fdbf7f5fe7e0fcfc4),(pack [126,78,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc5f9fa3f3f07e7e4fcfd1f9f87f3f57e7e4fcfc3f9f83f3f0fe7e0fcfc4),(pack [214,78,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc5f9fa3f3f07f7e4fcfd1fdf87f7f57efe0fcfd3f9f83f3f0fe7e0fcfc4),(pack [222,78,154,0,348],0x7e7e0fcfd1f9fc3f3f07e7e8fcfc5f9fe3f3f07e7e4fcfd1f9f87f7f57e7e1fcfc3f9f83f3f0fe7e0fcfc4),(pack [118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83f3f07e7e4fcfc1f9f97f3f07e7e0fcfc7f9f8bf3f07e7e0fcfc0),(pack [126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f47e7e4fcfc7f9f83f3f07e7e0fcfc0),(pack [214,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07f7e4fcfc1f9f87f7f47efe0fcfd7f9f83f3f07e7e0fcfc0),(pack [222,154,0,348],0x7e7e0fcfd1f9fc3f3f07e7e8fcfc1f9fc3f3f07e7e4fcfc1f9f87f7f47e7e1fcfc7f9f83f3f07e7e0fcfc0)] ++ s2.drop 4
  let c3 : ℕ := 0x4e7a20a3961ae23587551047272e44181c8d5e4c491791e021752c7a73cddd5d42f21c9c35e8662e8110c70c37e8361dcd12931857a17220c07004e60d8212106c8303c15bad72f2f2176237c2d3375bc04e10486780877263547d82f20c90cc854830263c3305d01ab32005a0dd459692183225d05b31c9cb90ca764f2cf966c4b31ba2474346f483c308868fa21e3090bd86e860a309180919cf6311e0db2bb475c4551828c054aa84838cce7573711407e0c023550fd33f99b0c756fd072a42a4b33da52aa120a1b4f1cca132a1a30e49c92388aea1683cccee10b651f8b9857c5a20e148a5c8c2dc3842c60e02b1a17320da38885c41c1c045cc70138096890947089a2136d1d90cc1ac0eb048ee321ac2c42bb075c72358211c0e323ae57e2ba4b40aec4d1291e47b3ae126619948023f3cf443d217c460df06f83745c523386b0b4085c5202bb15f81d60e8940eb9cc45c1b1174358aec4332651344a47936e3886ed9985d54c84386a4111eceb849986652008fd0921ba0e1870c2293768dd266060a30123fb1348ec3120e414361fb86e0eb0c2864a90bc33075834e114cd79c68e3e3971d708f61e75bc8eb07443a2b9d99f21983acb9bb8d2bbc3ac1d10e396f026dba00912678bb013a0e411045d0ba011f51293222ee0e41c1933c9981928bb83ac134c3713fc2215b2383075870837f38119004b599e326d4362698444c820c97551d123806f8b8110fa8607583ac1be18286e87725c61808f2cddf3b421c0f2c37e7070dfa393201a512860ee507e3b9d7686fc2213c298e86d62023b409154a28ceaf02e3068c5d03de09117191be7841809b858960fcb200e4f32498e18e8ebe60a30152606d0e461d61e6447837e852a2c86e8f812ff1c9c9b24c77c088f24527991d10df96908ce85b0e18cd034e30a4371c8d8907ba88a474475c50c2d221990cc30a0d6242f0cc30a383abd85dc1ed0d38ed03f045f19c16c83ac45f1284392314a4112ce16c8f470c2280c4820d4501d7069c20d1a72d213fc2298310eb07443a21140984a147b43b40eb0c288ba51b8f78e2461c30a4330eb834e2478d39104b4886e39186ac7275a43168eb84ac30a8d584c24b34413d1973864226da3f993a9e3a56984abd8832376a7146045c85a04c73128cd8
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x38a26e42d419c36b068ce291d28e28660dac19b38021510911c54ca8b985ec19b3801bd8bb84730df06443362e642da2c8c391bc0c8bc30dec9a916e26553289a90c49bd8ded06a82f10ba63e59f0df327e6766f60c3a6a53281901770be833819b41917205f4f01c48312d0682dc0cddcd0580b404191bae3868320ee163c88a2dc4193c0506471324341826349c471505d537a4184e23c04330c4b17b16305ed06a8e2862083c1910c80c090bc9a80ee0c0889a2e60cd8bda6469c442f0c08336f0642a20d832019b63c2655081062420329d93d89c57e2d5064031e82f07460e82c82d05748e4e87137b52d6e6c1d30ea9d26e5e830624521c65060159aa73c651479856c19696ac5162d123d1047270e88c790706f616e1bb0b08866799880dbd04558e5c2d912931c1944c720bc839afb4c7138a70098e4178e002d44421bb265147e2daa0d53990a524887e4b925bd119278ce485dc4f187060bc700a3aa0cc8d51c90d62ba8ee62311853ccd16420b58c27cebad362aee070637c9954f9273e3e3361830a0cd35487244217708d45bd4e7c72cee630c5aa11608aa30a57e0c2909098f98d42e09ca37e1c72db8cc0af4afc4c726c46684cb88a4e491caaee41806acdccc4b2d511ed0b81bf336071cb6e330472d8c71caafc4c71e2e2309b119a071c2217a3c82deb30883342d709cb5ec9063c888861ac0bf278e650a553b98c304629e342a417a6350600ee107ebf131c1189370bc8b5447b3c048d331b424263e42a4dc5b7178c3b89e052092fd3c49e20ee3d6ce48f058400c3116457520c8afc2bc3601ab2d002c29cf0ee2150619896418c71537615e20c9b4d8a29cf1b65748618590aea219909131a16e57518eec8b98e314638a42620ea63d3c61dc3a096f50be5bd7871610dac83830907720d8af40ee1bb8b7a1af4e68771ea0724782910e38705e2e4a17de0a5c937716f50e2854234cc6909088457551e088734442a314483a98faeb3c06e6d0602f21762be95e45ae06dc61462815e1dce3e230a424318cdecb358df419506f0602c641798ee8388e5b1463ba42686422c95e83923b9c1b15f8c6357e1760ba0848c460b20ba03562f221c8618f0164f3c2035c1871640b705ce84941885f835cf225750b70ddc99736d06b48d01d5
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_4 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [127,81,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfedf9f83f3f67e7e7fefe9f9fbff3f37fff6fcfd7f9f9bfbf87eff4fcfc0),(pack [88,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfe5f9f83f3f67e7f5fdfc9f9fb7f3f37ffe4fcff7f9fbffff07eff5fcfc0),(pack [165,259,12,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fefe5f9f9bf3f67e7f5fcfc9f9fb7fbf37ffe4fdff7fdf9bfbf07eff4fefc0),(pack [51,115,156,119,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfe5f9f83f3f67e7e5fcfc9f9fb7fbf37ffe4fcfd7fdf9bf3f07eff4fffc0),(pack [164,119,260,89,118,154,0,348],0x7e7f0fcfd1f9f83f3f07e7e8fcfe1f9f97f3f07e7e5fcfd1f9f97f3f37ffe4fcfc7f9f9bf3f07e7f0fcfc0),(pack [176,119,260,89,118,154,0,348],0x17e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83f3f07e7e5fffd1f9f97f3f37ffe4fdfc7f9fdbf3f07e7f0fcfd4),(pack [137,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83f3f07e7e5fcfd1f9f97f3f97efecfcfc7f9f9bf3f27e7f0fcfc0),(pack [146,260,89,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f83fbf07e7e5fcfc1f9ff7f3f97efe4fcfc7f9f9bf3f07f7f0fcfc0),(pack [98,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9f87f3f07e7e4fcfc1f9fd7f7f07f7e0fefc7f9f8bf3f47e7e0fcfc0),(pack [107,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfe1f9fc3f3f07e7e4fcfc1f9f97f3f07e7e5fefc7f9f9bf3f07e7e0fcfc0),(pack [116,118,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcff1f9f83f3f17e7e4fcfc1f9f9ff3f27efe4fefc7f9f8ff3f07e7e0fcfc0),(pack [126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f47e7e4fcfc7f9f83f3f07e7e0fcfc0),(pack [214,154,0,348],0x7e7e0fcfd1f9f83f3f07e7e8fcfc1f9f83f3f07f7e4fcfc1f9f87f7f47efe0fcfd7f9f83f3f07e7e0fcfc0),(pack [222,154,0,348],0x7e7e0fcfd1f9fc3f3f07e7e8fcfc1f9fc3f3f07e7e4fcfc1f9f87f7f47e7e1fcfc7f9f83f3f07e7e0fcfc0),(pack [164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [127,157,192,175,202,156,43,89,138,164,0,348],0x7e7f0fcfc9f9f83f3fe7e7f1fdfe3f9f9bf3f67fff7fefcffbfbff7f97f7f7fcfcdfbfc7fbf17e7e6fcfdc),(pack [193,192,175,202,156,43,89,138,164,0,348],0xfe7f0fcfc9fbf83f3f67e7f1fdfe7fdf9bf3f4fffe7fefe7fbfbff7fc7e7e1fcfcdfbf87f3f17e7e4fcfdc),(pack [232,175,202,156,43,89,138,164,0,348],0x7e7f4fcfd9f9fe3f3f27e7f1fdfe3f9f93f3f57ffe7fcfc7fbfaff7f57e7e1fcfddfbf87f3f17e7e4fcfdc),(pack [176,202,156,43,89,138,164,0,348],0x7e7f0fcfe1f9f83f3f27e7f1fdfe1f9fc3f3f07ffeffcfe5fbf9ff7f07e7f0fdfcdfbf87f3f17e7e4fcfd4),(pack [211,43,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfe1f9f83f3f07e7e4fcfd5fbf8ffbf27e7e0fcfc9fbf83f3f17e7e0fcfd0),(pack [222,43,89,138,164,0,348],0x7e7f0fcfc5f9f83f3f07e7e0fcfe1f9f8bf3f27e7e4fcfd5fbf8ff3f07e7e1fcfc9fbf83f3f17e7e0fcfd0),(pack [108,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f97fbf07e7e0fcfcdfff83f3f97e7e0fcfd0),(pack [173,89,138,164,0,348],0x47e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9f87f3f07f7e0fcfc9fbf83f3f97e7e0fcff0),(pack [212,89,138,164,0,348],0x7eff0fcfc1f9f87f3f07f7e0fcfc1f9f83f3f07e7eefcfc5f9f87f3f17f7e0fcfc9fbf83f3f97e7e0fcfd0),(pack [99,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc3f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fefc9fbf93f3f07e7e0fcfc0),(pack [119,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfe5f9f87f3f07e7f8fefc9fbf83f3f07e7e0fcfc0),(pack [146,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9fc7f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [194,164,0,348],0x7e7f0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07e7e4fcfc5fdfc7f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [202,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fdfc1f9f83f3f47efe4fcfc5fdfc7f7f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [12,80,115,146,156,62,260,88,126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7fcfdfd5f9fd3fbf27e7f5fdfc9f9ff7f3f77fff5fcfcffbfa7f7f17fff5fcfd0),(pack [24,80,115,146,156,62,260,88,126,154,0,348],0x7e7e0fcfd1f9f93f3f17e7fcfcfd5f9fd3fbf27e7f5fdfc9f9ff7f3f77fff5fefc7f9fa7f7f97ffe5fdfd0),(pack [212,115,146,156,62,260,88,126,154,0,348],0x7f7e0fcff1fdf83f7f57e7fcfcfd5f9f83fbf27fff5fdfc9f9ff7f3f77fff5fcfd7f9fa7f7f17ffe5fcfc0),(pack [194,156,62,260,88,126,154,0,348],0x7e7e4fcfd1f9f83f3f87e7fcfcfd1f9f83f3f27e7fdfdfc9fdf97f3f57ffe7fcfc7f9f87f7f17efe5fcfc0),(pack [70,260,88,126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfd1f9f83f3f27e7f5fffc1f9f87f3f47efe4fcfcff9fc7f7f07e7e4fcfc0),(pack [108,126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc1f9f83f3f07e7e4fcfc1f9f87f3f67e7e4fdfc7f9fc7f3f07e7e0fcfc0),(pack [138,126,154,0,348],0x7e7e0fcfd1f9f83f3f07e7f8fcfc1f9f83f3f07e7e4fcfc1fdf87f3f47f7e4fdfc7fbf87f3f07e7e0fcfc0)] ++ s0.drop 12
  let c1 : ℕ := 0x15f419137a2c88320705108aec1ab18510e4f2146743006b0356840482c3ba73a0fdad0450e1fb0ee2db937b5d63b99850bb85a270223416dd064106a31a90e44364620d86ac7002d12210bc85dc4394c78bb01c1830267db7131c85187e833331a0e120e48d41f84c606666350605aa2d7193d05e2399c415f830c6f307090ccde63881dcc618773186426a0d589242410b843adb88300d805f173c625a67937b1dd9a24179bcc71042a2844942374afc19a0c607731864d89bcc83679110e8e101dc78b9bb08aa4310d1d1fc336f6a37b5cc5e7b31a4c9dcbd38906083606645f06db2f20d6263d33010f06df1309bd8320b203849bd0cca120bb8c9e653b1dce20884380a6a4dec1870c48b41b5c47a42d9bf50966fdb9c48310668be78b9b890641b66dc313938a9a92c711e83a89f6a40a12c6041b622b3c208d69aa18ea0e461a6fd4ca86706025770b5909c2e616a1779b8e63e9aa3afcc81e2ef17503068c5de43041938f89b238e99e3c8a6ad89ab978e1917c61c30a18907444dc9ab3c8a1b877321306188361a41778692baa1d51778692394f0257689143aae2a127a7113522c04e285d460218522fa6a45a09958df20cd0ba44c17cbc2035c6fd0c4861c5a81ae2e4113435e44137e8b708fa71357606905de19c4caa6a83ba5c818121023941dc0eac72932a9a84ca86b4348832213972106884c1811136e701d44541244348b182c621985ec3022c80bd88649cf24c2678ddc30242011ac89af483b9c1b08d684041a4200b90302a4091046acf003a60d143ba8712c7bc00ddc41d0c82130882834235bc0a394afd8dfad0432241e0c8bc25e006fd22691ac68a9c420dbc245f2f0f7801bb8daa2ef63c06bc88673737fa6790ba1d542621c20c4b5338a3dac686e4538e06fc63e71c0df9bb02e821e5121370e98b073800770c6f60b18fd76cbb89b91ab41fc37f5d25aa21515d520339b17720c05d830aa8218b45970fc1218bc93315bcb13941107f42f07e56a85d80db8bba0feafd78197715fa57d79a16ad09105e5aa17603b81d58361dcd12872730e2179c185c838998eb12c3861bf172070c3745b322f912920b57a0e1cc2a98e4e21bd90a91f97a3c7293ec1630ce1b583381a338a1c503466ff173b1dd0e51c219d8b9565a1fa
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [31,230,203,32,107,42,39,79,138,164,0,348],0x7e7f8fcfc1fbfa7f3f17e7e2fcfc1fbfc3f3f87fffdfcfcdf9f9ffffbfe7e4fefd5fbfcffff07e7fffcfe0),(pack [108,230,203,32,107,42,39,79,138,164,0,348],0x7e7f8fcfc1fdfa7f3f17e7e2fcfc1fbfc3f3f87f7fdfcfcdf9fbff7f9fe7e4fefd5fff8ffff07eff7fefe0),(pack [260,203,32,107,42,39,79,138,164,0,348],0x7e7f8fefc1f9fa7f3f17e7e2fcfc5fbfd3f3f87e7edfcfcdfdf8ff7f97e7e4fefd5fbf8ffff07e7f7fcfe0),(pack [210,32,107,42,39,79,138,164,0,348],0x7e7f0fcfc1f9fa7fbf07e7e2fcfc1fbfc3fbf87e7edfcfc5f9f8ff7fd7e7e4fefd5fbf8bfff07e7f7fcff0),(pack [62,107,42,39,79,138,164,0,348],0x7e7f0fcfc1f9fa7f3f07e7e2fcfc1fbfc3f3f87e7edfcfc5f9f8ff3f97e7f5fefd5fbf8bfff07fff7fcfe0),(pack [51,39,79,138,164,0,348],0x7e7f0fcfc1f9fa3f3f07e7e2fcfc1f9f83f3f07e7e4fcfc5f9f87f3f87efe0fcfc5fbf8bf3f47e7f9fcfc0),(pack [60,39,79,138,164,0,348],0x7e7f0fcfc1f9fa3f3f17e7e2fcfc1f9f83f3f07e7e4fcfc5f9f87f3f87e7ecfcfe5fbf8bfbf67e7f1fcfc0),(pack [96,39,79,138,164,0,348],0x7e7f0fcfc1f9fa3f3f07e7e2fcfd1fdf83f3f17e7e4fcfc7f9f87f3fa7e7e0fcfc5fbfdbfbf47e7f1fcfc0),(pack [99,79,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e2fcfc3f9f83f3f07e7e4fcfc5f9f87f3f87e7e0fefc1fbf9bf3f0fe7f1fcfc0),(pack [279,79,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e2fcfc1f9f87f3f07e7e4fcfc5f9f87f3f07e7e8fcfc1fbf83f3f0fe7f1fcfc0),(pack [89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fcfc9fbf83f3f17e7e0fcfc0),(pack [99,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc3f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fefc9fbf93f3f07e7e0fcfc0),(pack [119,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfe5f9f87f3f07e7f8fefc9fbf83f3f07e7e0fcfc0),(pack [146,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9fc7f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [194,164,0,348],0x7e7f0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07e7e4fcfc5fdfc7f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [202,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fdfc1f9f83f3f47efe4fcfc5fdfc7f7f07e7e0fcfc1f9f83f3f07e7e0fcfc0)] ++ s1.drop 10
  let c2 : ℕ := 0x4cad1e13be836583419965c2ee2bca644dad8994e71610dda5a218e2cb45c75d5576a0d83a29a836b9b590a85840c88640dac9950e8858565d5d838491f26c49d0b9b8af88cec4b23e0d3468a9bd0e0124062a9a83c12342386af34dd9158616afd193874960a85d2c291a83106e30c41c99e013290f41714b6a5a14338c546166d41719687132b1b23e481097f4a9468115a8fe8372c82170da418837196d593caf40c84c6c5b65c58e310c83121870c486208d573e7b5a7cc8f84271861662386f6b6d72bb83222d498f20c15d8199aef16885cd33a57a51fc8ac85b83526a13508304c81bac8d431d4d437e4e287230db26e48e64442339c24b40b2e0e8a642bf06d64cb1dcc32218941b4c795e97545d40e49740773a3fd7788648be418910d5e884922b0be02ec2fa85146f5b48dcb0bea0da3ca2f88e5acb862873a991913637cb2e4efa6f106d31a1854d3a64907da3e1c44bed31c1ab074d88e1d2786d1d4dc531c37e96863e248e4cf9c010a89bb1813c2c3a49bd1ab2d013e6b4898f074d0803149ab27d6e68afd0c80bdde048400e9bc005f21af710164133e44c0e8a382ba8e46830428cddcb2d2352bd593c8840e9a6ec62905e39396408361d14cf8b40e4e58c98d312cda69bd3938c78b1a44d4204c690989bb0d21bb0b189c54d49b885a06d8990074d0803282df2cbb11c31c84921008d661430e4c80c3835616826f4e6f31e4e28c8064070122a8c710a83560e9267c416f0d0e9a1986c01d378116cc3a445518e41793766ec16a271491e32843811f063c6ec0e9a714dec8405881c9c3f67271b426ee0c45be44a0c72124f211b41850c393204de87558b69c51900c80e025b644a21c0b7cb064dea6ec5f08545088e3ac107734e222f83489bb42511a50e486642a0691918f0d2d141b1e3cf084ddd74931ef22aee22f989642f0c81bf489a9d041c0c08dda77b82f267caf106098d0b5132e2f782f4c685a886f41b968434844343321988aa58410e85ac83699f15f11a88aa88410ebc2c8c05846dc1dccb2131c4c89b606d046098e0bb90945a242a1791e2f1f14fa8d5a8ea83024887e618173d25b9e0c4163581ab12906663310ee387cee69bd30a07ef13d88c62da74036e1dd23992450e5733a42a33a18099722b109c70c2c8
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [12,43,99,13,4,89,138,164,0,348],0x7e7f1fdfc1f9f83f3f07e7e0fcfe3f9f83f3f47e7f4fefcdf9f8ff3f07e7e0fdfcbfbf93fbf17e7f5fcfc4),(pack [116,43,99,13,4,89,138,164,0,348],0x7e7f1fcfc1f9f83f3f07e7e0fcff3f9f93f3f47e7f4fefcdf9f8ffbf07e7e0fdfcbfbfd7fbf17e7e4fdfc4),(pack [59,99,13,4,89,138,164,0,348],0x7e7f1fcfc1f9f83f3f27e7e0fcfc3f9f83f3f47e7f4fefc5f9f87f3fc7e7e0fdfcbfbf93fbf97e7e4fcfc4),(pack [61,99,13,4,89,138,164,0,348],0x7e7f1fcfc1f9f83f3f0fe7e0fcfc3f9f83f3f47e7f4fefc5f9fa7f3f67e7e0fdfdbfbf9bfbf97e7ecfcfc4),(pack [24,4,89,138,164,0,348],0x7e7f1fcfc1f9f83f3f07e7f0fcfc1f9f83f3f07e7f4fcfc5f9f87f3f07e7e0fcfe9fbf83f3f17e7e0fffc4),(pack [145,4,89,138,164,0,348],0x7e7f1fcfc1f9fc7f3f07e7e0fcfc1f9f83f3f07eff4fcfc5f9f87f7f27e7e0fcfc9fbf83f3f17e7f0fefc4),(pack [156,4,89,138,164,0,348],0x7e7f1fcfd1f9f83f3f07e7f0fcfc1f9f83f3f07e7f5fcfc5fbf87f3f07e7e0fcfddfbf83f3f17e7f4fefc4),(pack [43,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfe1f9f83f3f07e7e4fcfc5f9f8ff3f07e7e0fcfc9fbf83f3f17e7e0fcfd0),(pack [108,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f97fbf07e7e0fcfcdfff83f3f97e7e0fcfd0),(pack [173,89,138,164,0,348],0x47e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9f87f3f07f7e0fcfc9fbf83f3f97e7e0fcff0),(pack [212,89,138,164,0,348],0x7eff0fcfc1f9f87f3f07f7e0fcfc1f9f83f3f07e7eefcfc5f9f87f3f17f7e0fcfc9fbf83f3f97e7e0fcfd0)] ++ s2.drop 11
  let c3 : ℕ := 0x8e28b943a219036985cc3302e518e0704b1e1d2a3d11c938905e0e9264c8fc47b7832cb8b641c90cd06706381c982f11f93264724fa96aa3941d20e88b9c71cb361bf22a891a1d25974708c021894f55d5566c2028e50cee0ea77318e0624b441c022b225c96c71c3b9dd58daca2459b16606c0f34783375a0bd06c4dec330ee6b404c9a2303a29bd588312cc391f1220909cb1e5764c991ed0915e02390c508e75d258426342e416b63c319906edc0aea8b40b9030a6d20b502ea426a411660966189627b70062830a4c685f88f61d18e5428e8fc4730bb212484c1734d9329e63e57b4c6cc79e14f018dea0d8614426a3c91110622c90d7cc7239099f2262151e0499f226267c8742c982f9bb0862af52bc8b260d430d8e415e45b641a2bcc26837e85442a22326c4602576d2f86d06845bd2740c0589942a0581322aed2bc9c0063909a42a15dc5926d64cfa7403844555758af60be4260b526f48988334cfbc2d33e9936ea15d9364191185dcdd3265b242a107c2c69bd4ca8c09060f0b18106d93241b62d520c089857842e4cea63431e173064588c5840ba37e55e86db0c886fc36e6db2d94c902e85842be15f02e82bd23986d857f32457831342d6cc11c80e193be1d49921934489324a55277f116b6659f33349b531e64ebc202fd3245b305f95d2c4636d9b6c8749a820fa645e102c830511f135030b43391589677541acd2d536446a0db26f539c86f59691a08ad497259c72e64907d83a1680b30f20a4120c02ea18621d05f885f32116406d936499336da2ecbb33234d3cc902fc17db9720de37874a6fc87523884690e12100bb6881198aba483846a8de419caf01912c24c6c2d6f0857e8af50721c242e07048d506739d07048f87260f438326c31c659b0c788f8e0c4fa47bd3a131b3012640dac4670e8a658e2707483457550966fe4c710ea37883036a0b4931e5c5235217485e4260c3a7603a2dccc4910c5e6573caef0640dc61be0c30b208629a70c31bac64e85b30a91cde1cf082c6a69c5c641f2352630da816a4d39610af86d617d163934e41c16426f43809a836a22043a85db0e12204b8e5c798c91f063e85d83386623781c00c8bc010725750b1963934e41f7842cb857c6d798d05ad3b01c959712dc3a2b36786b14965c5e3
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0xea17b4c510601d118a2e764441d118a174132457711050809c41018c703a631e6ef1c488e43020ea313c64e832aef1135b5c991b970585b4831c1813c28b082be5970c7061947a0e9313e0ccf0d62312360fe5db4dc870861830217d32c66764dc19dad4c6628cf99dcc7e0fea245048c714564dc19997b46764a2239cc7cdc457d3710b9d5da70015f05a9b5a47317395f663419a653e238882c7842a221509220b583072463cb2e58316a937631e781915e3e231e2f791a1e0c4415773914ec0f0d4d48c7166cb2e577168861846018f17bc8d11c78dd1c9cb9072716e41829048409a7866138819c4d392fc9662c80bac181b484266d21c4c88284099da16c85e4417832e08c0438618537ca0c060a4de87520bd88e4192715bbcdc07834c903a4f222c2058c2d49bd82f2bb532a47318e05a98966db42a0f786c077358818705908484de92345a0b2e1b00c50604c4f42a20e165c5b25974d3931ac4b17d4c783224560e9070a90e9a959b3c1960c70018e51d5c40b6644b92fd3224bf51595e66bd1f1660987070c9e34e21c2489a60a99215e43a84bf59f0c7166d5de5780b010805b29a72cbb13989c48957826bc2c81e93df6648af016905d60e83140e8a101c40b2e57721503a231e9940bd8322b060ba85d265031e0ba85d15e04c71e42d9abbccb10e92698afa61c2c608360cae2043387493ea736b9fa6343106eb20f1bac320b103c122306c09d84d921208e65b25881266bf020a59b20dd67d1c73c120e05b8f0f18a57706188492c7a6f509217622b4d891305b24464d89620441b9fcc613225aa59716ca63c9ce0e88724b6431c2cb85f906e9bd20ca64deae85ba3f91590931da18a8e4917cf0659b1dce63caf4afc4c6107031c4c89b4c83c6eb2cc111057e19c4c6858906019b4c88b04dea1c90e9d1e48888d042dbc1966c77398f31e106e4414de866513086eaee3c2a64819859716c85f06ea1734c71b488984370be88602f61be23609b22faafc0b0457f3240c8acb83382e74c69b8c338c6e4c6bc18dc619b4c6861caf65a2220861531a6f62301bb4b6431c0e8a261620c4f4374c726505848e2cd893775f84ec20e0e7432f0e910b96103020cda6a60bc6d30bab12c59133b3014c79364dad4dcc749896c4b21326a60bc584
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_5 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [127,157,192,175,202,156,43,89,138,164,0,348],0x7e7f0fcfc9f9f83f3fe7e7f1fdfe3f9f9bf3f67fff7fefcffbfbff7f97f7f7fcfcdfbfc7fbf17e7e6fcfdc),(pack [193,192,175,202,156,43,89,138,164,0,348],0xfe7f0fcfc9fbf83f3f67e7f1fdfe7fdf9bf3f4fffe7fefe7fbfbff7fc7e7e1fcfcdfbf87f3f17e7e4fcfdc),(pack [232,175,202,156,43,89,138,164,0,348],0x7e7f4fcfd9f9fe3f3f27e7f1fdfe3f9f93f3f57ffe7fcfc7fbfaff7f57e7e1fcfddfbf87f3f17e7e4fcfdc),(pack [176,202,156,43,89,138,164,0,348],0x7e7f0fcfe1f9f83f3f27e7f1fdfe1f9fc3f3f07ffeffcfe5fbf9ff7f07e7f0fdfcdfbf87f3f17e7e4fcfd4),(pack [211,43,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfe1f9f83f3f07e7e4fcfd5fbf8ffbf27e7e0fcfc9fbf83f3f17e7e0fcfd0),(pack [222,43,89,138,164,0,348],0x7e7f0fcfc5f9f83f3f07e7e0fcfe1f9f8bf3f27e7e4fcfd5fbf8ff3f07e7e1fcfc9fbf83f3f17e7e0fcfd0),(pack [108,89,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc5f9f97fbf07e7e0fcfcdfff83f3f97e7e0fcfd0),(pack [173,89,138,164,0,348],0x47e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9f87f3f07f7e0fcfc9fbf83f3f97e7e0fcff0),(pack [212,89,138,164,0,348],0x7eff0fcfc1f9f87f3f07f7e0fcfc1f9f83f3f07e7eefcfc5f9f87f3f17f7e0fcfc9fbf83f3f97e7e0fcfd0),(pack [99,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc3f9f83f3f07e7e4fcfc5f9f87f3f07e7e0fefc9fbf93f3f07e7e0fcfc0),(pack [119,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfe5f9f87f3f07e7f8fefc9fbf83f3f07e7e0fcfc0),(pack [146,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfcdf9fc7f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [194,164,0,348],0x7e7f0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07e7e4fcfc5fdfc7f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [202,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fdfc1f9f83f3f47efe4fcfc5fdfc7f7f07e7e0fcfc1f9f83f3f07e7e0fcfc0),(pack [184,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fcfc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [96,248,176,126,146,89,184,0,348],0x7e7e0fcfc1fdf83fbf07e7f0fcfc1fdf93fbf17e7e5fffddf9fd7f3f57f7e0fdfd1f9f83f3f07f7f1fcfd4),(pack [100,248,176,126,146,89,184,0,348],0x7e7e0fcfc1fdf83fbf17e7f0fcfc1fdf93fbf17e7e4fffcdf9fd7f3f57f7e1fdfd5f9f83f7f07f7f1fcfd4),(pack [212,126,146,89,184,0,348],0x7efe0fcfc1fdf83fff07e7f0fdfc1fdf83fbf07e7f4fffddf9fd7f3f57f7e0fcfd1f9f83f3f17f7e1fcfc0),(pack [156,89,184,0,348],0x7e7e0fcfc1f9f83fbf07e7f0fcfc1f9f93f3f07e7e4fdfc5fdfd7f3f07e7e0fcfc5f9f83f3f07e7e5fcfc0),(pack [99,184,0,348],0x7e7e0fcfc1f9f83f3f27e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fefc1f9f83f3f07e7e1fcfc0),(pack [119,184,0,348],0x7e7e0fcfc1f9f83f3f07e7e2fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e8fefc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [116,194,32,77,107,118,184,99,138,164,0,348],0x7f7f0fcfc1f9fa3f3fe7e7fcfcff7fbfd7f3f07e7e4fcfddfdfa7fbf2ff7e7fffd9fbfdff7f57e7e1fcfd4),(pack [116,118,184,99,138,164,0,348],0x7e7f0fcfc1f9f83f3f27e7f4fcff7f9f97f3f07e7e4fcfc5f9fa7fbf27efe4fefd9fbf9ff3f07e7e1fcfc0),(pack [126,184,99,138,164,0,348],0x7e7f0fcfc1f9f83f3f27e7f0fcfc7f9f83f7f07e7e4fcfcffbf87f3f47e7e0fffc9fbf93f3f07e7e1fcfc0),(pack [214,184,99,138,164,0,348],0x7e7f0fcfc1f9fc3f3f27e7e0fcfc7f9f83f3f07e7f4fcfc5f9f87f7f47efe0fefd9fbfd3f3f07e7e1fcfc0),(pack [222,184,99,138,164,0,348],0x27e7f0fcfc5f9f83f3f27f7e0fcfc7f9fc3fbf27e7e4fcfc5fdf87f7f47e7e1fefc9fbf93f3f07e7e1fcfc0),(pack [214,99,138,164,0,348],0x7e7f0fcfc1f9fc3f3f07e7e0fcfc3f9f83f3f07f7f4fcfc5f9f87f3f07efe0fefd9fbfd3f3f07e7e0fcfc0),(pack [259,99,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc3f9fc3f3f07f7e4fcfc5f9f87f3f07e7e0fefc9fbf93f3f07e7e0fcfc0),(pack [289,99,138,164,0,348],0x7e7f0fcfc1f9f83f3f07efe0fcfc7f9fc3f3f47f7e4fcfc5f9f87f3f07e7e0fefc9fbf93f3f0fe7e0fcfc0)] ++ s0.drop 10
  let c1 : ℕ := 0x42a471035748782f521c45023117b20c1e1f487790b20616af166ea110d918b3ea434c783835f84191bb56dd8929b10c30872b2d66c08090a830a10157d532b8920dfa2a86050684c99720614aec653a120e4f5ec8404c790a88be25facfa63c2e698f0b5167d5f69b10c70b1e19a2181111092f17259a8402fc1852cfbc82bc68d042d915a63460221cacb86e89d84f5623c5c773e99d623c5c64410bf087843a6e34cfc179c181c90c4087843a2e316d8724dda419aeac7b430b08083a22a96903680c285f965cb362481234c38b487b6b3f532a99542a2122bab1ed0c2a1510902e6a3b9b58e4e17657606446282dc3050c331345c83c18c7106499f82f10645929a641ba63c6382db2cb87002fc5b40db85f9e189e08df163db809a82da42b83d04a41c957e0ee630c4d48615064c4faea92348f6f0d0e908d098e8d8627e2388f69f578406688826ff7851bb50909bb42d9159c40f340e905793b01852d14c683926f50e8cc68b6499f23986642fc5b282f21510906ed4d40c78dea2e3198d754c48368105e239620f5b37f87513fa60a25fc71e0c075fa3c2d98720aec2c23c356dd5f82cf8b94b2e1872cb861c91a30c0e88640ddb0ae3af8c313261b731d0e4037e5c818e20ca38ef0118e0c3135189a18626a31341b74c6d200b3175558321288f6b08301123433706a44c0bd93505a243721510909939a7623a18134e9934180e9237e17d1c503a89cc420b77833731a83051ecc049c438a1bd934e19c4190c74ded47d4e21b66bb619b0c8b29db80b2e177066a63889817c36b857a44d17b4d3960c8542e41104b90854389a124dd73242cc4200676f292228c30b3149742496ca14486e24696c84502f616e0bd82bc8956d711360c132444a8c9c8f67088f29c205dc98d20c95d42c24418df3c786e63330ea31e03a64688e5c20114e6ff3a4937240320066c2d25062dd54c78cc5b96dc119db1e08824568e591110929a90f4417d656b49193d74c6f64a24dd8b202ea4264cfd1f20d53310f41bb2baa1b7380074a37cc7839d525de1973b653bdd94aa4904fe875162e32723f11ee8ee9f63a4bc0d0e347718ea77d3ec15f0cc216ebaa8850f4216de02b170e9387c8f67492480ccce9233370f9c990ce32f24c96a9e0c31e597471c320314
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [98,165,51,13,70,50,39,81,119,138,164,0,348],0x7e7f0fefc1f9fa3fff07f7e2fcfd5f9f8bf3f97efe4fcfe5fff87fff6ffff8fefdffbffff3fc7fff2fcfd4),(pack [127,39,81,119,138,164,0,348],0x7e7f0fcfc1f9fa3f3f07e7e0fcfc1f9f83f3f87e7e6fcfe5f9f8ff3f17e7f8fefcffbf93f7f87e7f0fcfc0),(pack [155,39,81,119,138,164,0,348],0x7e7f0fcfc1f9fa3f3f87e7e0fcfc3f9f83f3f8fe7e7fcfe5fdfa7fbf47e7fafefcffbf93f7f87e7f0fcfc0),(pack [59,81,119,138,164,0,348],0x7e7f0fcfc1f9f83f3f27e7e0fcfc1f9f83f3f87e7e4fcfe5f9f87f3f47e7f8fefcbfff83f3f8fe7f0fcfc0),(pack [97,119,138,164,0,348],0x7e7f0fcfc1f9f83f3f07e7e0fcfc9f9f83f3f47e7e4fcfe5f9f87f3f07f7f8fefebfbf83f3f07e7e0fcfc0)] ++ s1.drop 9
  let c2 : ℕ := 0xb9887028ea16b6dc210057844c57e8b955eaf1778531e165c57c10ab311901063ba10f2538883357eabb53c62164202db95fa1b60df90c05ca1994d41b6862830c626a6a4e4cb3618486fc36cf00371a6a0db51ca22b5760c9471c25b1c9910a9944d40c24e3837423da64cdc6832786a71037c1b62e40c313263022e411588ae1e818e21e8b9360864a20dcdb46ed230217097c8cf4f51c9c62870922b52ad91547ea3f42d5e16b3698c47c46388378404c910926da4de86bd93c2f945e085610061598c07249db07e1bdd7d9e0087ac4c22618cc9f5264c711e0e7275972360b41487b0441986c09bb44c0df08601911b4180a0da20ac4d896443b1da4fa8e1b12305e16d86ac5df1c46462cf8ef5477220a760e4e4997c09a1059105e627cd7877188eaec1632c10f2198c1c9d1302f7af01c4d0903142da9c2435684057e89844d2f078f6a1ea670e206332cbac106ed42a11ec3d09d067ea7cc3570661771bb537689883618a115531845546ede422ee86018a1154dde98c1870348f2122651e430cc652da86716202f622197bc6b298e63c1b56388c8178b06ad918c4f2da8bdd378f3418f2c40b3098f37a86b214531839387486295f55a841a2bb070036da1bd32289818f080a19089811096d638b0808f89240406f22722a2f237b0660d62c40b3091aafc263e648cb142a0c283594975762de072160884057711786028f88829eb660a8514178638af11019d8040660244c20c0614b107a80da20bc30c0d62bd2c115dc627bdac9490c882f0c78c0430a1b44dc96217432350da20bc5c8b0422a8b3071464627d46d09c542fd7543221904d546ed130f0136aacd962061cb04375963058c30e5821bacb1817747c68eb06138e176db4eceb10526985dcc764e2acb50f53188f891326523601019bb033287a4e2b1361010743d411a8e4e31483f426a0bd5d518f1c9df021756230b4a95ae20625874533eb2e7c0b881e68c4d4ddcc723884604201bdabbc99fa3aa6355fa30223dd7943a41ab2301bb133ec4d5830d0ce7433b1a2e241068b6e119a1715e94878dea640356c81aee3c5c65f478623313c8f6c4f4370c30466b6e9b121726388be3c106b0daa1918e21b55be423b8e042690605840c80bb8b305906f91809be43861bf11306fd1de
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [155,298,126,118,194,164,0,348],0x7e7f0fcfc1f9f83f3fc7e7f5fcfe9f9f97f7f17f7e6fcfd7fffc7f3f17e7e2fdfe1f9f8ff3f57e7e0fdfc0),(pack [136,118,194,164,0,348],0x7e7f0fcfc1f9f83f3fc7e7f0fcfe1f9f87f3f17e7e4fefd5fdfc7fff07f7f2fcfc5f9f8bf3f57e7e0fcfc0),(pack [126,194,164,0,348],0x7e7f0fcfc1f9f83f3f87e7f0fcfc1f9f83f7f07e7e4fcfc5fffc7f3f47e7e2fdfc1f9f87f3f17e7e0fcfc0)] ++ s2.drop 7
  let c3 : ℕ := 0x16816405a84391691c508e61dd4190df836ef0eafc623a8faaf20f3a2ab11ccc479131b43cf890459625abb43322ed1cb863875523eac1967c89444119c0ee6836c4c5780e207014680dd11a10ae626e24a90edfa5841dccce066886641a131e1a33808be2148c4dc47576a38699e83f51e2389068852273ce03074834521c357892233abc16310ccc492db894289845918c07250c8459318d1644a1b041dce650dfa6fd313d0dc8982da472d5e830a99242d90e10621da0e8941290a992319537b3600eacd3a1245b4aee2c618eb06817b068ce824991ba0db0eaa8b23b9b1d5631080b041dcd8ea8b22e42251e524beb05a8196a6db939c11e8e990cc1b01dcec14cfd22fa2aa18106c7b58da4942ba88492c19e4421e4252d98ee661c10127d54206ed98f3c28dc64568491cb88f5092831316894245f99241896107014261c04b30c5a39d0cecc02b4030e5820c488aaa429dce0c4894250a1c264c61c3124c9a19188e1bf576a6e48bc62d2710c485b63809d7c91eb364383c884891c0380d820724c9d121cc9115460a99118926e48bc83f41888f434384927adeaef33503a7ad21424310e887d7050ae9b918911788e083f2260e035f879121299fa782503a23264485e628d7787246247abd82abb4a1122b868cb6c9e0105115c8e4b3e79108286ab0a283f2260bde48f59742da1248a0453bc386aaf223a4b29d3ec9bc247874e96b204c4b31d49568fe24831b45f07672c606af12d34e9924248dfe48d43748118a34b562d41f88fc48d44621ba38e6ea23dacf98b48a02db419842af03b042c61130c7531d0db13ed896c4927f48fd0604550db113071223508753d64901a1a17c6c15f8b043c0c88a46710e9cddc1adf9782c1f83467144539235e1c47e0ee075464083322686710ce333596c71d66c60a1c80692388456437067165c1bf0ce2cd834947f0dfa12506245636d10e433844d785b13966c6020f41d7d66c1a422b0bbc3369f33768c3035e21d42e20e08aa63a25f86bd17cb2d18e115d65c19b1aa8d0d65cb05719a29ce921b638a26a063c9d01ab8d348aeb2da3e2d9c6ae48d4e821b90b8b2e0cdb7513a08384371d243d0f1778b320593cc5b16e2714590b2e2188b4059098e21d3d11896b631b98dad65b1c457a9bf93e647b
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x2da2bb0b6932099806dc59030c702113436e2c85760c30ee6b5483247046f67555c11dce6415d45764190e821dc63aa17c5a42c80fbcc813509e20ea8bd85ccdc2250cdd31342d45c11e098ea42f1738b205a532041b26f51645dca43a6e60c899599020da3b6afc369a2c893047d8341c06bb933016408a2eaac5a78505a931c85c4d4a0c1e2ec484f59dcc3a933c3b9bc193889f225a87e60feb5378b923e0d0701aee2841646369a4708cdb713743b42d4e38c9f54d4adb9e2ec514680e48ebac9b9ba4c88b542e64de8b205cc57c2d106245a8b36380ac20ee6894901931c3ee91a441339d20d0c862d31445a83a2181117ebb50dc0c8864139a44d380c705eaeafd62d480c98e47d59aa846675320508b7c8c708c61c92caebb448f508a7361b88940f83d4139ac89508a2c8724b9c6f918e0f051db9b907ec640e2a5bd180a6e439a3aa22f868c7543cce27a1b8f4462397ac9671ca5bbbc09388866786a1c933e4910f7a8447343924c9abbaeab3750fd13709229bb4cf8c3036eaec4e2479aba906418f4c7068d88c18e0c313c6a055b74cf071c75f2ec21b8b085d8248075140aafc0fc87debaf371502a0ca0bd09a433121644f4ad376d1f188e99f82f2cfa0e81ef2cc1bd83de1b70f7c17885e9e24c686426386db1773c3664084a41957506f845617d0672bb947f8641158864760300b20489a773aee3d40b681f08323c5c3eec4f9941dcc71c58418507c20c82c816016d05902d4832370ae7863a5b31e387a53741ba4288bb07732c222f89668493698b515e8af4220a16d06044118622f896747f16457589a477311dc37a6e839086423f84765dc2ec0e420e84d999e0e389b2cd83052cf917c4d142526f45dc584587a6c43225aa17320c05cc57c5844190ba019b226a0c05cc57c8322c22678b6e45412cd88e1e839b87e468899f22286dcbdc8402f716610e458444b17b8b215e457e27103a29e325b21c9e155e4aea07ed12d08066c2bf167c8942508c7ce395d7247b18d0e083017c0c085a81f757e41910e0b661a30ce8e4a5ee1641b6c84e2d26ef1c0637e1e7aed06bf11c7014252bc83ce8b258807983855f8636a75e6381c10db86bf11c46941c5745c66dfa39d20e0fa360a4ebe2815e536244a4810c501ae90257e0943896
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_12350_6 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [96,248,176,126,146,89,184,0,348],0x7e7e0fcfc1fdf83fbf07e7f0fcfc1fdf93fbf17e7e5fffddf9fd7f3f57f7e0fdfd1f9f83f3f07f7f1fcfd4),(pack [100,248,176,126,146,89,184,0,348],0x7e7e0fcfc1fdf83fbf17e7f0fcfc1fdf93fbf17e7e4fffcdf9fd7f3f57f7e1fdfd5f9f83f7f07f7f1fcfd4),(pack [212,126,146,89,184,0,348],0x7efe0fcfc1fdf83fff07e7f0fdfc1fdf83fbf07e7f4fffddf9fd7f3f57f7e0fcfd1f9f83f3f17f7e1fcfc0),(pack [156,89,184,0,348],0x7e7e0fcfc1f9f83fbf07e7f0fcfc1f9f93f3f07e7e4fdfc5fdfd7f3f07e7e0fcfc5f9f83f3f07e7e5fcfc0),(pack [99,184,0,348],0x7e7e0fcfc1f9f83f3f27e7e0fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e0fefc1f9f83f3f07e7e1fcfc0),(pack [119,184,0,348],0x7e7e0fcfc1f9f83f3f07e7e2fcfc1f9f83f3f07e7e4fdfc5f9f87f3f07e7e8fefc1f9f83f3f07e7e1fcfc0),(pack [194,0,348],0x7e7e0fcfc1f9f83f3f87e7e0fcfc1f9f83f3f07f7e4fdfc5f9f87f3f07e7e2fcfc1f9f83f3f17e7e0fcfc0),(pack [214,0,348],0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f47f7e4fdfc5f9f87f3f07efe0fcfd1f9f83f3f07e7e0fcfc0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := []
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [146,115,126,59,344,99,184,0,348],0x47e7e0fcfe1f9f83f3f27e7f0fcfe5fdf83f3f67e7e5fffcff9fb7f3fc7ffe0fefc9f9f83f7f07e7f1fcfcc),(pack [232,126,59,344,99,184,0,348],0x47e7e0fcfe1f9fd3f3f27e7f0fcfc1f9f83f3f67e7e5fdfcff9f97f3fdfe7e0fefc9f9f83f7f07e7f1fcfc0),(pack [138,59,344,99,184,0,348],0x47e7e0fcfe1f9f83f3f27e7e0fefc5f9f83f3f47e7e5fdfc5f9f87f7fc7e7e0fefc9fbf93f3f07e7f1fcfc0),(pack [146,59,344,99,184,0,348],0x47e7e0fcfe1f9f83f3f27e7e0fcfe1fdf83f3f67e7e5fffc5f9fc7f7fc7f7e0fefc9f9f83f3f07e7f1fcfc0)] ++ s0.drop 5
  let c1 : ℕ := 0x43707ec8d447c62397d890a5db23022048ceb82c4a17d890ac464374710bb548141916a890a3304331b61c5433a623906c84f5d46d707453a0330623909c91c4852c20b2057c8b22ec12603e10b625987c238e8948e596d83a7482459126091e1f719041fcbfecb2645a6f188e1d15971c9c3a675d1cd48a8e6c99f1a32cfa90f1ba0fb874c8cef354fad20917c8a9baa87c167c9d0628a6eebbe1ab233acda638b0619d11a83844984f1bc886409e257e26edc555d459f121690e4851a320d8bb8afc19d275cbb4c4716e2bc864e1dd1a22152638b064cfabc86749bb62397688ce2d20fba0c28f01d22d12890ece1fb4fadcf90de85d79aacf88d574a24c07c0daaaf20d6910d5d81d4623919e638f46233d7503a347f631a846bb8aec628b11934e1904c806b188c6d515e20c95d833a16d86613205784dd8744decc46666a8bc33388b4cb9685e011de78447963ca854798a0c8db6af244b265d0951de98e1182bb484a57917d860472366286acbec1e52f70cc16a85dc99051fde2e5d0459273835706526e87c0e705b50d63c883561d54d896d53625bdb9cc2459194ac27613bd45a79631ba634ed11f878ba81a6787731811c0663d1f1a3b27c896a1f98e231456cc2328ef0d158a33200d5b168e02f001aa8d5c3aaa1199d3914c2b5da63a92846fd3204590e49738df231c1e0a6e41fb19062419189b118e5752bc906444b2bb0daa1e8419cc6d320b3e1bf98460bc19b4cfcc726c347823db11a63819b6ef37520cd2030f82e083f51f11ab98e068d88c42007be8f46ed1810b498961f059b4c71c401ef1a347c46041f0901d2b49581fa4545cc50b86e30d22c143381887811130b3030238a26c491a9bb4cfa19a37ee2a59b11060ca58417722a13a09d017ba17de1ab6659b37e4e467148ee07bd1515d457e313435634d0fd128ce6e1fa4dd9768bb247d0fc87c03df06a0f7acf8618af45761c903589e357e0e8a110afc85c42226e4f22251a21112c1fbb9c0cea97af7e0ee264c8e44574ded759bccf470ee0c7438478d23e4d320bcf3144b2c6994c83857909a5c3147d13657595e49bd380c1986042fa2c20b985f487217326f4e02af28f317d88f82e636b21505ec47c44b2c68bec5ee19838126408b22ee41a0e027103808af15e0b54
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [270,222,202,126,118,156,119,184,0,348],0x7e7e6fcfe1f9f97f7f17f7f7fcfe1f9fb3fbf77e7e4fdfcdfdffff3f27e7edfefd5f9f8bf7f47e7e1fcfc0),(pack [306,202,126,118,156,119,184,0,348],0x7e7e8fcfc1f9f87f7f07e7f7fcfe9fdf93f3f67e7e4fdfcffdff7f3f27e7edfefd5f9fcbf7f07e7e1fcfc0),(pack [126,156,119,184,0,348],0x7e7e0fcfc1f9f83f3f07e7f2fcfc1f9f93f3f27e7e4fdfcdfdfd7f3f47e7e9fefc5f9f83f3f07e7e1fcfc0)] ++ s1.drop 5
  let c2 : ℕ := 0x99d225875934c2fb17b86608b243391e893072479111e864073a4e707ea640b542ec22c988cf173b9c3226410688e23c5ebb889423d11a1e405dc4f1bd8939a46b0db47119189951812818640b3699e27c8ee69cf0fc974241622926ea2c932e1ad4e7d21e3888d0aea5750b403740d68c2b124dfa5760c2a8f0c4d990323035645f63197408f41f044a3230380c63250a7c939f0c81d11375ec575586e13b237a9c4508a8448f4b2d78011e8dc6c5a4e22845e4133a99013bc6fc638256087842ca114e6b1d5eb0b821c70dfa6791db9b90c803f660a0f7c77538886721911583e0849226d1fcc74b66389911165c2db0bf26c489a17d4c9a6c4b422ef433bd189222f90db06b88ac8495b751f15faafd439219ae6c42f16d91590b844c43706bcb42b052220b6c35e85c2d086da64030b43920d9e0506a16426ee8f01bf4c99b5c2d699f1643361092b361600af917cb6622b26c50955d61be32311081b64de8c326405d82e808c8c22f210d70be50b875d9b0b1188f62d20baa12906ef570fbbc851504917b146f63e248d71505d42d68a84ddb8a917cb360d78af82d61754542cd836cdd4785a67d3a031e3848c790dc4909130e3d3fd753424acd90941f91a34c9036c1ae424a0dcba098c17c90c906e1ae0dfc19a3e24722e82cbabad33c1c322fa642afda3f982889a6fe0d726c836c86716e0644e12491226a6ca0ca5c54cb20c1ba899317ca125e166da8e206fde0044d6460c7189cc8c18e219c3e01ef22b27403f486eaeaa64c91b5d48dec6f55f82c87902c150e46fe0cd9b6d10885c59706653a021d48487bd1d74a9317b33539a3469901bb457cf024202d9a95373c172abd43e01ef625acb83322e557ea6a1646867226a170dc6f008ef06f9e1a1ef4e80c2436c5c817d0c313506e322b07c03d0b3639307e9e009bd4422cd90ce70978026f5e8c4915b306bc37e2f9a4d2c1960c9f383e9cdc3de3440e006fd3a0b2b2ed079cbb44a12f707bcbda1a4baabc290e47104e83c8112c48f0fc97648f41f01a30ce939c1c90fcdcd0e461d22db07e43f6b3e1900d1a0e81f998e277c8c048d0d5a67c3a686e4540d183561d2233dcd160cb3e4dca78c3854870f79c41e0aaf20f3bc5c3ce7105aa0b208cef35242a1bc3f6f0539c0bdd0dc46a
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c3 : ℕ := 0x1b6073924787e50ce5d10f80d120c0ba01d12382bf020a7adb18c943485130cd5a64cc515089742be8ca7aea329d0e21dc4f031d6be8ca7aea27803de20b4190bb93c0457424a0c538899317c271036c1b74e657503e03020dba1c03e04a119d21c8956c5b4dd86d86287092ed2cb8e021b730a28409455f899d31905cc1ad18121e835d5f63a49ce913133a3808be83563024eba1e937ac6d59b0d386042f81a207e60c147d10557d1e6a7a93382281bd0e041da140a14888245931d5eb75f8afc0771422a057a83d6c4170b61348ed1423372993174312c91245f42026bc3b4844238c4522218572cfa1708721d20e885cc19b84019c2be95f46f9624a6749925d95cf9b814790ce5785e8b3724392cd8dea7099a72c42e729df0f828404170dc4194d790655f4aea28446042f88446248c710dc17716a90cc33a86021e9118b1025bbc2096e2dc4cfc6f15d8cb2afc185142088c70222305b8c4f2db18503f70ae110a77d0f588eafc08290cc1fb44621e8eba30217d2825e54f1f101b118416b3d0e511c96ce4608dd082945aa118600cc141287a0fda23215c2214efa1eb11d5f89ab4ce869c72f86e4cf21115f84e221318b4a117be86babe90dc58827803df3187abcc61e1a7364f03d5c4161f017d07c094233a22b868de1487243d12650e55d84deacd8e741e60fd8774e74f332df32c91304ab4465cec944b101a71cbdb4cf7e0f2a6a137a1af0d73799e8e1dc64f3cc512cb1a180879435c9a8afb41f8dac5a24dea12835f1de2fb2c690a878d
  have e3 : run 346 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 346 c3 s2 h2)
  exact h3

/-- The physical board with interior residue mask 12350 has no avoiding colouring. -/
theorem board_12350 {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → (12350 : ℕ).testBit (x%19)=true) : False := by
  apply certificate_sound no3 hit19 first last 12350 support 0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0 (by decide +kernel)
  intro bit plant exclude children step run P firstState keep
  have stage1 := trace_12350_1 P firstState keep
  have stage2 := trace_12350_2 P stage1 keep
  have stage3 := trace_12350_3 P stage2 keep
  have stage4 := trace_12350_4 P stage3 keep
  have stage5 := trace_12350_5 P stage4 keep
  have stage6 := trace_12350_6 P stage5 keep
  exact stage6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_1 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [195,252,36,84,62,39,179,150,0,348],0x6ff72dfee5bfd837ff07ff62dfec1bfd8f7ff16ff64dfef1bfdc37fb26ff60ffec5bfd937ff56ff70dfec0),(pack [207,252,36,84,62,39,179,150,0,348],0x6ff62dfec1bfd837ff07ff62dfec1bfd877ffb6ff64dfef1bfd837fb26ff60ffec5bfd937ff56ff70dfec0),(pack [270,36,84,62,39,179,150,0,348],0x6ff60dfee1bfd837ff07ff72dfec1bfd877ff16ff64dfec3bfd8b7fb26ff60ffec5bfd937ff56ff70dfec0),(pack [58,84,62,39,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb36ff60dfec7bfd937ff57ff71dfec0),(pack [60,84,62,39,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfee5bfda77ff57ff70dfec0),(pack [99,62,39,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd937fb06ff60dffc5bfd837ff06ff60dfec0),(pack [264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc5bfd837ff07ff60dfec0),(pack [309,62,39,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc5bfd837ff06ff60dfec0),(pack [324,62,39,179,150,0,348],0x6ff60dfee1bfd837fb07ff62dfec1bfd837fb26ff64dfec1bfd837fb06ff68dffc5bfd837ff06ff60dfec0),(pack [270,39,179,150,0,348],0x6ff60dfee1bfd837fb06ff62dfec1bfd877fb16ff64dfec1bfd8b7fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec1ffd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfec1bfd837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [65,192,80,103,17,24,74,173,43,46,39,179,150,0,348],0x66ff60dffc9bff83ffb46ffe2dfec1ffdcb7fb06ff74dffc5bffd3fffafff65dffc7bfdfb7fb37ffebdfff4),(pack [232,80,103,17,24,74,173,43,46,39,179,150,0,348],0x46ff60dffc9bfdc3ffb06ffe2dfec1ffdcb7fb1eff74dffd3bffd3ffb3fff65dfec7bfdf37fb36ffe9dfff4),(pack [136,103,17,24,74,173,43,46,39,179,150,0,348],0x46ff60dffc9bfd83ffb06ffe3dfee3ffd8f7ff06ff74fffc1bffc3fff07ff6dffed5bfdf37fb36ffe9dfff4),(pack [117,17,24,74,173,43,46,39,179,150,0,348],0x46ff60dffc9bfd83ffb06ff62dfec3fff8f7fb8fff74dffc1bfd83ffb07ffe5dffd5bfdf3ffb36ff69dfff4),(pack [36,74,173,43,46,39,179,150,0,348],0x46ff60dffc9bfd837fb07ff62dfec1ffd8b7fb16ff74dfec1bfd837fb07ff64ffec5bfd93ffb76ff79dffd0),(pack [193,173,43,46,39,179,150,0,348],0xcfff60dffc9bfd837fb06ff62dffc1bfda3ffb06ff74dfec3bfd837fb56ff64dfec5ffd837fb36ff68dffc0),(pack [210,173,43,46,39,179,150,0,348],0x46ff60dffc9bfd837fb46ff62dfec1bfd837fb26ff74dfec1bfd937fb06ff64dfec5ffd837fb36ff68dffc0),(pack [188,43,46,39,179,150,0,348],0x6ff60dffc1bfd837fb16ff62dfec1ffd837fb06ff66ffec1bfd837fb27ff64dfec5bfd837fb36ff68dffc0),(pack [233,43,46,39,179,150,0,348],0x6ff60dffc1bfd8b7fb06ff62dfec1bfd837fb07ff66dfec1bfdd37fb46ff64dfec5bfd837fb36ff68dffc0),(pack [248,43,46,39,179,150,0,348],0x46ff60dffc1bfd837fb06ff62dfee1bfd837fb07ff66dfec1bfd837fb06ff64dfec5bfd837fb36ff68dffc0),(pack [58,46,39,179,150,0,348],0x6ff60dffc1bfd837fb06ff62dfec1bfd837fb06ff64dfec1bfd837fb16ff64dfec7bfd837fb86ff69dffc0),(pack [93,46,39,179,150,0,348],0x6ff60dffc1bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd937fb06ff64dfec5bfd877fb87ff68dffc0),(pack [62,39,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec5bfd837ff06ff60dfec0),(pack [270,39,179,150,0,348],0x6ff60dfee1bfd837fb06ff62dfec1bfd877fb16ff64dfec1bfd8b7fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec1ffd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfec1bfd837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
  let c1 : ℕ := 0x3822115680b087821bb1e6af4b576a644ebcf046d3a6b5b847204c91b58e2099020cd1f86404c926311f838347e1181c053ea4818301d2a8fcf7119046e9bb48344de95d58954ad63227d464131e380c8a4ec675e3b19d790d6c498dd115eba43b698c31255e098d183232a63cb401c137696105c50d73d6ceb2c6458427d537a2f3173a11561030699d2c22e5cc530dfa2b87423826ed287c4887635a8b921b54578b99d1ed8941ce18e16ca63030c8302bb1b6819a83527bc37e38e2e420d088306037e96d833f31c6da3131e121be184a0bd39286217c0ba83348340df867c3841bf2f427cde2416f5791c050c41c15790be88fd1ed44c2188768e0c662b89a6484810b7abc833e1fb0fd07045f4f0b58a418132a30c4c6c6fdb682fa17b22602de9d041a41a0618aec0cf969abd10606fb31e4e208984c905bd5d89a823d9b793221a843137083181c21902bac5c71bc0d43139b68991b9a05bd5d81bf0eab6d2378f0f4d30708e021d26d1c7263781a844c218838a1c24d3b13913048d7802189e006ec0e127248a2db48dd16010c430c63cad0037e7334f9c181c4cdb4b9a27420d134e57586ad8990636eb2c602df7348340c18b181a86da38ca6bcc753885811c64a190e0b1d6e6988e78787063925dc79c368c2cc9d08329c043509a64e99204dbc2e318e2c50618df67878c183829d34310c18aea5756d7425863988e0b30aed3a63064e807149026de782269c88283417d21309674799925cc5bed33a23f33559630805841c80b5edda3ac870838adb458436916107014c921303562f85a80c806b07330fd87146388620d42634686333b97b69ce40c4e8e39c05b6898d18e269c3511db4c6972435099a2e2b6d0dbcf044d3371033f1c92e2e23a630aea4c69b7a648253439119e0c098d0cf9c446b0f4b830418037e99a36f2328bb0b1436f2c115d82e719006a033e83c0cda6485c631c9a937d88b64586e2116c336b144d3b1d4350aec1752bb16a15d22e457e0f125b20cca3ea92f737a3aac163aec894e98c313eac794de87623e2e46624b6d139230c6fb322c3333181ab1699154c8b9a92ba932eb1a4c69105098db457646fcbb88aa3882725bec35890027246a45dc4552d0312cdf61ac1b4d8f2f0f8300c19b4c6d9aef5268efe346
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [81,36,2,80,176,153,118,248,43,46,39,179,150,0,348],0x4eff60dffe5bfd837fbcfff62dffe1ffdd37fb37ff6edffd9bfd877fbbeff6dfffcfffddf7fb76ff78dfff2),(pack [100,80,176,153,118,248,43,46,39,179,150,0,348],0x4eff60dffe5bfd837fb0eff72dffe1ffdd37fb27ff66dfff5bfdd77fb2eff6ddfec5ffd9f7fb76ff7adffd4),(pack [198,80,176,153,118,248,43,46,39,179,150,0,348],0x4eff60dffe5bfd837fb0eff62dffe1fffd37fb27ff66dffd5bfd877ff2eff7ddfec5ffd9f7fb76ff68dffd4),(pack [84,176,153,118,248,43,46,39,179,150,0,348],0x4eff60dffe5bfd837ff1eff62dffe1bfd937fb27ff66dfed1bfd877ff26ff65dfed5fff9f7fb76ff68dffd4),(pack [100,176,153,118,248,43,46,39,179,150,0,348],0x4eff60dffe5bfd837fb0eff72dffe1bfd937fb27ff66dfef5bfdd77fb06ff65dffd5ffd9f7fb36ff7adffd0),(pack [210,153,118,248,43,46,39,179,150,0,348],0x4eff60dffc5ffd877fb4eff62dffe3bfd837fb27ff77dfed1bfd877fb06ff65dfec5ffd8f7fb36ff68dffc0),(pack [198,118,248,43,46,39,179,150,0,348],0x46ff60dffc1bfd837fb06ff62dffe1bff837fb27ff66dffc3bfd877ff06ff6cdfec5bfd8f7fb36ff68dffc0),(pack [213,118,248,43,46,39,179,150,0,348],0x46ff60dffd1bfd83ffb06ff62dffe1bfd837ff27ff66dfec3bfd877fb06ff64dfec5bfd8f7fb36ff68dffc0),(pack [138,248,43,46,39,179,150,0,348],0x46ff60dffc1bfd837fb06ff62dfee5bfd837fb27ff66dfec1bfd837fb46ff66dfec5bfd877fb36ff68dffc0)] ++ s1.drop 10
  let c2 : ℕ := 0x220a0d26302fa913930d732b4050f8e09e16234183312499244118326495e0dda2e43ce2e667608321848856991c490b0057c6db0ce0c4035057c4e4c7c4b9837c5a24c78dfa1984228660dd8c4e160107d8d22c08e491908b61a843f15f312473d43f08919c86155a8b6b95e083662507385802be62511916f25d82e62740ca22408325d3de109f33999d81b5435210f92c076eb9fba7bc213e673d399a0c238231022d8739e0e5b61903799b54f38300b8256a289726d0d0c376e0070007d1916a1925807e468a6012ecbce16f29e1300b288e215f8264ad4485632057531d54325d80fc96d9c26e092ec07e4b6cb795a892c148a21a0fa4c9a3b69f25c4a29e0d2b0824087d264c9f90e1478496734f50c22ecc031e1259a64269ea181a28d0ee781d88301d8d3f25d818e1730638306a3c2bb0af06db18e06b8de25d899307e5e0e33f0e0c1e48ac4411798b9c85c83943786703504573762115324aea623c1e560a2f317390b9072c8b0ce12043a46ea575263433698d43791903381c5422c1811951c423ddd5937a1be79c2d450c46011a187d112af382ea92048fd3264d3c1803f448d584418161106022d87160d8c8f1979714bb35d91a1d27496c4dd38811b83648d06ebb2c468a1fb90397626390602f40670bb189a2f405bd324c5322c20da6a5740ba041b264c8a41a91204ebeb861ac314d32906c4551ebdf26b86380ad8263d3604ca8654b4c19b98f1861bb48ae83236a85f03581ab2d411507731a907d0768253864263832a5a66d306715e42ea2be32c4f78b5011a0d587423915bcc8a45204b03e5b6aa0c949d98f066d090aea2d310b83362f817520c15e01ce4ca867189a8360d58ed06a50cc45541826904f31dc0ed121435c30a47109148981a91e60c2906c4552bc115c2112f421c915c2114424d8033845b83221c8e6d47e7b89698616aea4c916c988e1c59a9070885641921715d49022ea4c686554c25e8c492648da642e98f16990615d8522870a38e38f1be9369176de34f9870a0f8daa832225cee62214570708e6ccb122d916039c30c7b8916c8b01c5a3f2305b46c492c4858cdac9943c4dcd4466daa7002d416801bf8303c3c38a5b5792dcd2e6247e6d1a6548821c54c91b6c8ce3062222c208dc39136b4704e4ec4a
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [176,116,154,62,138,93,46,39,179,150,0,348],0x6ff60dffd5bfdc37fb26ff6adffd5bfdc3fff36ff66dffe1bfd9b7ffc7ff77dfee7bfd877fb87ff68dffd0),(pack [160,62,138,93,46,39,179,150,0,348],0x6ff60dffc1bfd837ff06ff62dfec5bfdc3fff06ff64dfecdbff937fb57fff6dfed5bfd877fb87ff68dffc0),(pack [74,138,93,46,39,179,150,0,348],0x6ff60dffc1bfd837fb06ff62dfec5ffd8bffb06ff64dfec1bfd937fb47ff66dfec5bfdd7ffb87ff68dffd0),(pack [122,138,93,46,39,179,150,0,348],0x6ff60dffc1bfd837fb06ff62dffc5bfd83fff06ff64dfec5bfd937fb46ff66dffc5fffe77fb87ff68dffc0),(pack [188,93,46,39,179,150,0,348],0x6ff60dffc1bfd83ffb16ff62dfec1ffd83ffb06ff64ffec1bfdd37fb67ff64dfec5bfd877fb87ff68dffc0)] ++ s2.drop 11
  let c3 : ℕ := 0x5a046fc3f41be0e2ad40ebec6918e0c4114848a0cfa6a13a06fd4c9c728890c4c4c98bea8f099378fa915e00746785d275e3e1d28f0c6fd0c45a617d0631e067272f421c9ee22fa2668845ee2f0918321f9bb54973a646f4db018c624dce1b4c9955781ba860c2fa2c60af060c48ec49322d3ecf38258225c67ec492ecd7668f731e3a80d49becc693a337e43a91d770023ea446f1e86442f13f21f93301755b8edd5a3d87626a4a459a90c650602448e2dcccaf015f419bc243185752c620d105e19f578369989459f83006ed89457515d9c00890f0e172967c838da60ce1632e668727b8b76b124da60cfa0d2e7041c1bc32c4f2edda79c08856106d61bc0da2e6706457826a1326daa3802ca862131c21586603346ec37e86fd350c4a4d39bf4330578215a64cb65317780119038ac4d5761bc46189922bc1bc45ca1a84c911913241a8171a64cdd89b618326488c91c11883c2464084c4c9071532e9935799bc55d8578c49107d3241c270607145fa1be65117705805782be312839c3105760c406181bf8e08af13181af0cfa1c88b6c4a4c91160dac2e3172973038a1ce0e28b9509882f0cf967e38230c4db312835f47817986fd098f094392bb28f057c782264065e5c94d40bf43655db0d936955da6d64c98af15d830c785873838a5cc57620e68fa993160311d0726db0b19b6c350464188211507231c41c8b8d3246db5760af02deaf41602bb0638306576269c8b64584c6058caea1a80b1bc008b68720d7b1283502e320e1190af041941b107c31842b4c8e24a6c51c54e83c0148ab86580933637ef0b4e4cd893a0f0b4e4871531a5a60d70be03a24cd5b246fe92f49d5841d648aeb080d5e249e001bb228b1260c045726488d0eb21c298e0c31e70f073b02d45e0041c63ce2499b025a4c90cbe6470a97802c051228854deb2890b61f91a297b4b6a2f32580845b82990c491064857756ba01ebd45c21142608453f373470012c1e3cc6484f8d4a3bc4cd2bc1715b466fd233b13ae62f006299631b4d8a162521156f287e1123390c0a6155a8a73c376c492172117142c4a6d72bcb124da324890646a505e5842bc161058c57515e1e00c535bcaba85f0af05c322b9060f001a93881b4c4cd7800671688aea39188c43f24cd57536995d46fd
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x2598d709e63b47191e246b890a86c4331bd4b641da4d206b83b8233a65d0e532822d87150e4f0110892c0e6c3562db2d52650f0c7861e24422e007864ca15e0db42db16da644f4b5a236d09022111ac3c0ce0287222da6543389b983047c61708e012e8844f12e008f0b799e8ee468e48616bd0af83c4c331064f0c98d57610b6da737d061d5da16336da6a510af2538a21283647140d936a46168320e2c6e861af042dcb7e567a6143afbc848cf5d879a9c4c3643090d916242c698d17caba8db230d57c2bc83f4b2d0fc1c055f04585791c9cb981d118f0c409df322651273cb924300c2cc5d89430d3882731e190b942dd7446122fd17bc6e8bb059f36d8b9430e82f0c2c1f63741f42350739e083438dd2cb560a5c944291b91a07270e70c4106699a2daa0e4b3e1c54cb9bac3821ce171916d0e41c10df4c69e00c4a62526303803100e086fd0e4c6537d06c8b3e7364393196bb373c785c18c8b647c8dec1c08b645b0e731966341c10e01060db69940df4785e1683836ca2104221be5173c8848ae4626b2d11c0106020e1b508326d920ccc790641f95793c01e1298da3b9c9cbd09f278f36a9350af14d43355e16c4c9b121c839c9d0a4ed1e68fef4b20e4c796889a824746f515cdb436f071448d733723475dc0087222d86fd0e445b0e08670bb01c12dc8c713724904c651e0364da922a47143821c0576a0e4af2af5197c78588e1d16d49c41e12f000dfd7648f81d56d792c28ecda94e9cce9b5eca26d4a74e6748392bcb6949614854d4265c8b099018821c90665c9af02c148b66eb4251079c8cb601ab106d5d484a36d90c071e31c36cbc2e0c09a8228a6402c0451439391ae6e9948decc68da8c774c82bad35131899d4c78db216236a20c9e10f004ca26368ee8a70fa3d2de10daa4d426a1b52c4e7a5d1fc9604d94e78d0d15cda9579b6d0dbc84a0c386145a54a990391f83829ba78f8b9464149d78fabc86409a70e1476c4b0f477b897619ce2479932d0189c31c4d41732120a4559d12cd916f3444c481cc5675944c36f4902862a4010ac32aae94d3313105e18c6d310ac32a2f84c606683824480c61c00eb21c299c4c71b8e36f1bea33692e7631b78df50c4b400b08c303197384dd8c4060c9a80dd91a4e28c8b38a074de68469
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_2 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [195,252,36,84,62,39,179,150,0,348],0x6ff72dfee5bfd837ff07ff62dfec1bfd8f7ff16ff64dfef1bfdc37fb26ff60ffec5bfd937ff56ff70dfec0),(pack [207,252,36,84,62,39,179,150,0,348],0x6ff62dfec1bfd837ff07ff62dfec1bfd877ffb6ff64dfef1bfd837fb26ff60ffec5bfd937ff56ff70dfec0),(pack [270,36,84,62,39,179,150,0,348],0x6ff60dfee1bfd837ff07ff72dfec1bfd877ff16ff64dfec3bfd8b7fb26ff60ffec5bfd937ff56ff70dfec0),(pack [58,84,62,39,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb36ff60dfec7bfd937ff57ff71dfec0),(pack [60,84,62,39,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfee5bfda77ff57ff70dfec0),(pack [99,62,39,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd937fb06ff60dffc5bfd837ff06ff60dfec0),(pack [264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc5bfd837ff07ff60dfec0),(pack [309,62,39,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc5bfd837ff06ff60dfec0),(pack [324,62,39,179,150,0,348],0x6ff60dfee1bfd837fb07ff62dfec1bfd837fb26ff64dfec1bfd837fb06ff68dffc5bfd837ff06ff60dfec0),(pack [270,39,179,150,0,348],0x6ff60dfee1bfd837fb06ff62dfec1bfd877fb16ff64dfec1bfd8b7fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec1ffd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfec1bfd837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [207,27,271,122,74,58,286,39,179,150,0,348],0x7ffe0dfec1bfd837fb47ff62dffc1fff8b7fb66ff65dfec9bfd937fb37ffe4ffec7bfff37ff46ff65dfed2),(pack [233,27,271,122,74,58,286,39,179,150,0,348],0x16ffe0dfee1bfd8b7fb46ff72dffc1fff8bffbc6ff65dfec9bfd937fb57ffe4dfec7bfff37ff46ff65dfed2),(pack [97,271,122,74,58,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dffc1ffd8b7fb46ff65dfec9bfdd37fb17ff64dfec7bfff37ff46ffe5dfed2),(pack [192,74,58,286,39,179,150,0,348],0x26ff64dfec1bfd837fb46ff62dfec1ffd8b7fb06ff65dfec1bfd837ff17ff65dfec7bfdd37ff47ff65dfed0),(pack [214,58,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff66dfec1bfd837fb06ff65dfec1bfd937fb16ff60dfed7ffdd37ff46ff61dfec0),(pack [74,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1ffd8b7fb06ff64dfec1bfd837fb07ff60dfec5bfdc77ff46ff60dfed0),(pack [98,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1bfd837fb16ff64dfee1bfd837fb06ff60dfec5ffdc77ff46ff60ffec0),(pack [302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec1ffd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfec1bfd837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [112,80,20,8,81,42,264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec5bfdc3ffb87ff65dffc7bfd93ffb5eff7ddffcfffdb77ffb7ff76dfeda),(pack [134,81,42,264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb16ff62dfec3ffd83ffb86ff64dfec3bfd837fb46ff7ddffc5bfdb37ffa7ff76dffd8),(pack [60,264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffe5bfda77ff47ff70dfec0),(pack [96,264,62,39,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb16ff64dfec3bfd837fb06ff68dffcdbfd937ff47ff70dfec0)] ++ s0.drop 7
  let c1 : ℕ := 0x18616315d8993190070932a19f0d5c1a02ccaec0b196326345800b7906d3262be36bd200ddb1c16458c190641ae0d446fdb543190ce06ec884f08576263060c2fa8402bb0b2173337eabd15d8da90eabc7c33eaeb36a21b86390645763c10db241c0c3861483815f0c31b50dd66d74264180b6819f388cc6960931a2c81061064aec4c9a0d16329d037fb13083c6eb41c4200dd64420c30c185f4590220a0d08842bc3769724db21878dfa74131af0041906145a4dc498f41906d035c5761151130aed4c91c41b4c18738085995e46d2169311835084a0d41b49b5483841906702de41e36b9bfd8984186da1b485f4aec834058cb184180cfc1a057c6d72e4369833e16117d067d91e8321832171e44f0c6e208453e68322c80af9e0e16336babc060c9d0645b6aa63cda8b998be8ddab18274b70c9bb0b99a606ace0348525b41968ec44146520e188c1a84e811a4c242117929ba863d31a1bc42413a0b142e49104966c752289c04e02c460d410c08fd1ba0d452168ed07d78610c1e18da662306a0e02451787867e3784b0792ac61070306121c708da823458a17214cc2373382418422390119370e1734766721d809606189af274d3a62434e81ce0b926d90c3ac51e4508c99316d860c83842e084483c6d999436c189e48a2db0c7962885c36c861cddb73c4c907503501ad0d421288841a80d6a17132a1850d436d08841a838091051a084c78631383769904251c04338aeb8dd5cdc6122fd6271bacaf26eb20ca0ccdbc1853690b40dac48d22c21b86a445b57c0c80b6c19c6d42d807511f13c49cf4e66e00723265506a3194ca86ed8ca6d22cf9731e12aed0eabc24dfe4544199bac5ee6d26261b58382af80e29939e822f90e00bf45e62f31718c80da46d783017303826d71883c32634b2a1ab3c05b5057c2bc0b10cc83687b7470932e9904c69114e02af88e5c2e5194af85783798e0287e1ab1860f242435bca86468af218f7c7c46d0b891202d444897461858844830714780abe18c87100d917248d2f0f5040db20d8f0c1bc4ca06f02117929848422f0f2348de13a0c4657a97258c82448f0c8686d8871222b80264706557a97253a61b266c32888fc1c23809c40c3033385c8d5a97830d18fa74c6d0b513882254e201d238a0c7de18ca2
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [255,173,3,288,207,96,210,309,62,39,179,150,0,348],0x4effe1ffec9bfd837fb4fff76dfec9bffe37ffb6ff7cdfed3bfdd37fb06ffe8fffcdbfd977ff46ff62dfec0),(pack [188,3,288,207,96,210,309,62,39,179,150,0,348],0x6ff61dfec1bfd837fb5fff62dfed1ffda37ffb6ff6effed3bfdd37fb07ff68fffcdbfd937ff46ff62dfed0),(pack [252,210,309,62,39,179,150,0,348],0x6ff62dfec1bfd837fb47ff62dfec9bfd837fb96ff64dfef1bfdd37fb06ff69dffc5bfd937ff06ff60dfec0)] ++ s1.drop 5
  let c2 : ℕ := 0x36c861d352c6444286a0422506281a6f5efcf577a0a25510a2562761d328ed48544c0d596a8daa1903c3dc8c9d08e0c240bb92070df476ce40b505b03711f266fd4f9d215e443a81d23c8a6c47111a9067e3b6cd5a42b1c89dec7227786a0dfa710184c1f693b0c825806ac8605c70ec3c38da81a80d73c050946de18491090b61a84cb9078dfe36f6d40df68fe6d7a3fa33692e9f31ab0dec6de773258525d152c4e22b423237906022b1c0589e99736bd1e5e1299722b1078dd689139c273c57898c2e4264d5e03066d54c79b51479575a65d5d883257a16408ac84c47d2ec0750f5739e89a91ec5155d8299ccc82793e599c08ceb8611a2d45c852021352e18c74e42266a82071f4765cf8a994d03ee2748ed04a69068e28e91e8cdf699116bc35e1ad6d2a2b96a219f8dfcca08ae309787abad36c5904684c88f121a86fb2cc43b0b272cf9d4148af1e426527589c8912cf8c6468a1fa6441ccd4123916e3b6c0e70de96fc8c64e663450cf91f937a9a88662e804682114f999c295899737587ea3789ba26d2d4515cf33438a74139e21e8e096302c66d74cb86fcb20aec4c993690988d046811f83f49d00fd273dbf34ac67233551768bb64f9c4293b1cb33213c269889166194051f4a6850abdaa646e095d8ae8e93ac727a58cc5c124c31b7bcd11238938e2130c33eda690109651badf612b24189def2145e15d45f499022b20cc5e619c6d311166518945760c320fcf223888c3532b1bf2ce2655e4a8340d411043812033b91bfa69a714504221565a5c9582a2163ae88542da64837c1a8439116d0645c818327bc466c9d522c24063c9938482c61e431d75b04c798946fd222a8205a4185222bc010955e457a21c95d91bf0d7dcd437c1a842e31185f2f0f2e2861a0ca5c51849bb637e3450fd3c7837c3065760c3237e1af6fb6258ee636c467322de1835698d0b10b006d920c90642bc6fe2228b9d31a15e3690618db241c4c60619e186fd632a654da42bc632a64833f0660fa2ce95e41a84de876189cf030d4264833e6d24c9867d5d82d215e36990b84510cf8af0dd685c4c95750dd61a815e067cda415e0c28cfc3768452228b9c30c4568de10715d683336f20cc5e62e70c31bacdae18536c86a03381bf4c9106430c6d21680af13189f3
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [188,172,176,93,267,84,252,195,255,270,39,179,150,0,348],0x76fff2dfee7bfd93fff17ff6adfedbfffdffff56ff66ffef3bfddf7fb27fff2dfec7ffdc37ff47ff60dfed0),(pack [212,176,93,267,84,252,195,255,270,39,179,150,0,348],0x27fff2dfee5bfd937ff17ff63ffedbbffcffff56ff67ffef7bfddf7fb26fff2dfec5bfdc37ff47ff60dfed0),(pack [213,267,84,252,195,255,270,39,179,150,0,348],0x26ffeaffee5bfd937ff07ff62dfed9bff8f7ff16ff64dfed3bfdcb7fb26ffe0ffec5bfdc37ff46ff60dfec0),(pack [302,84,252,195,255,270,39,179,150,0,348],0x26ffe2dfee5bfd977ff0eff62dfed1fff8f7ff36ff64dfed1bfdcb7fb26ffe0dfec5bfdc37ff46ff60dfec0),(pack [264,252,195,255,270,39,179,150,0,348],0x26ffe2dfee5bfd937fb0eff62dfec1bff8ffff16ff64dfed1bfdcb7fb26ffe0dffc5bfdc37ff47ff60dfec0),(pack [264,195,255,270,39,179,150,0,348],0x26ffe0dfee5bfd837fb0eff72dfec1bff8ffff16ff64dfed1bfd8b7fb26ffe0dfec5bfdc37ff47ff60dfec0),(pack [198,255,270,39,179,150,0,348],0x6ffe0dffe1bfd837fb06ff62dfec1bff877fb96ff64dffd1bff8b7fb06ffe8dfec5bfdc37ff06ff60dfec0),(pack [207,255,270,39,179,150,0,348],0x6ffe0dfee1bfd837fb07ff62dfec9bff877ffb6ff64dfed1bfd8b7fb06ffe0ffec5bfdc37ff06ff60dfec0),(pack [264,270,39,179,150,0,348],0x6ff60dfee5bfd837fb0effe2dfec1bfd87ffb16ff64dfed1bfd8b7fb06ff60dfec5bfdc37ff07ff60dfec0)] ++ s2.drop 5
  let c3 : ℕ := 0x1b61d7dc1c89511a1ce098d33aa428de06d83685c5290b12c1f478f216ce0246e4d6a254384b3f85ce25a62e9bda3c91b8ea04cd791272466709f2cf9638af42e418e8d58b3e3199a7a3289664e03881814e70dc330708b498660e1bc0da2eaadd737e967e3909bd1988cfc6667104ddd2a510b1f15b00dfc67ea09112431693b0b945493763bc77646e8de145e25646e8ec4462a2f12b41968eccea8628c243511c88318c2435071022b264837d32416a473833e7330cc11f033eaec1722d46ba48301ac3125e1c57a3881159098c4e86ec88de3c4ed1ac47156f09bb86ea2459d489142dd2a51baa2f336895923707da4e92d89d2cd80d590c15e01d4392b6c43501ae15e0b40da441e375d2b083616f36bd1fc9df4aca4b915a118c6931d8d48920af339e972035e441235a13096148547ba42690ac4e42611ad15c35c7bf38387704ff1dc0974b9147a6e84d3096148562721308d64b028c945a1488919911bf5e186d74c9c704b90f47799c705b546d72c6264db51479575a65d5d883257a164088884c90107edc847734680ed0ee6b512768dec96c4e047d0beaeaaa088e721319d42531238de0c243436fb12e99d2a151da3d6cee74bc7aa47c55d884ca56b27ded4710b99930c2cc1c01903126e66df629dcdb99ee3a41ae0d613e6f573b98ed0974df67b5dccd1224b61122914e201a836907020c8624248a25a6445af1088760e991f14572d44e70b5123f4d3e698b3a9920c18e222fa1830bea6487256d821b8e7b8946d31204e469dfbaaacc4a03894598940712848138a4d3aeaa72599206ba39d3240c40b482cc43036ba26033e8341862170e20df612b37d8b186db186a65531a1874cabc950681ab2222bcc61ac8b4e9c2e4b92af54429b7830e3091868bf50b6af5222972510a8d067523e8b3e30d16805bd1a04b66e1b1399d48fa46813a6172cd80fd0d158c86fd98f20c860cc766458e0aba83450fd3c2037cdf6183212a6305d883007dc6a48aa59642406acb6098f4c7a3e2c4a37e91154102d20c29115e0084aaf237da64887217d2bd15d91bf0d7e25860cdaa6da265c618590576264e0d0f0f1a912405f4af32e406bd88c6ed3a6168030f47625852148d64414263c9591619f6d34194e02f0c9af13b46ac356108ad819c9899
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x8e29b9cb464220e126482c61612be87082c6aec6d3c6f20c64220df9b6c350aec1798b9c5e62e70e116bd3241bf369d1d189441c57816731289bb4d39bc5376f2244c3cc56746ff7860c80de27203789b5caf0dc2455130ce20f313788bcd3246ec5769b5a0c0dae2c6a1145e6f0321110c4da42bc6d76250638f0378026a189442b418070437e1c222d8bcc8562e34d39b48588c4d2dc857cda699122d86b48d45b518586b88c82fd18307edb5c3106d2312a3786ec17e908883e2c418e0c188b61a8375cca20cc9c96d34c6a6345a2419264060c9a64c895d6374c494c89108eb21c263b13b0e669baa3a2c60e02f220e111f860c430624a0c82bc160625058060c9902358c3463aba31ca9724b5e30d7820c8c60c2bb576a260e017348340c1ae69738108c6e8422720a3a2bd4e6eb0857a9c05e44c75235abb4e024812c81630da818917b41988fc9ad4cadcd02cd0680b1ccb06f6700624906ceb21c520fac616106de20d8874e0099a36a106137ac533800aed892c4a15dc71ce02db44e78709b5416020fac2189a1ab2c641a0b183064d33c3033e99541986b43562f6240a7cdb4c6d920c470490289883f4198b444814f9c1a26345a22bc31245f041b0cf906c3344811860af10641ab98d1688db24810d59b5086018836a057c8362e62c61b5cb1d08f1b41e5d6a490a521088594549db03aecc742b67516870910737331dd2768ff6094fb5d3c742b5725d286068ab795b398ed94490947b92cd4049d363b06f8b66b18392a6f4b8e37e1bc38d8a0c9f67a0c7bc61a9e12c00b10e464511722bd23902d2786062534c6ed4c90c1937698e22a274d0784554c90b920d14a91b43e123df740378a72596436c7073e119642443ddae806a50d88f6a1288f64574d4870537a1d157a9cd84221c24e9dd198ea8ca5a0876167e33339b4d3e38a33f4dda24692e84c454b1d512285b448a2160d0885a3ca245123068a3cd2a510b1c52c717303f02e46d437e458934f3899c9c3b031923707606acdf9903b3915da2c40d947205a50bca3c91ba93a891c4b0de14829f67c0a824f044dda3fd27543e1f46e10b508b619b4c92bd05c8c690fc8886e70a426d41bfc382df92c715ea378da862721318ea8e0116932697e8e01168da145ae391f08fbdc00378
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_3 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [207,27,271,122,74,58,286,39,179,150,0,348],0x7ffe0dfec1bfd837fb47ff62dffc1fff8b7fb66ff65dfec9bfd937fb37ffe4ffec7bfff37ff46ff65dfed2),(pack [233,27,271,122,74,58,286,39,179,150,0,348],0x16ffe0dfee1bfd8b7fb46ff72dffc1fff8bffbc6ff65dfec9bfd937fb57ffe4dfec7bfff37ff46ff65dfed2),(pack [97,271,122,74,58,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dffc1ffd8b7fb46ff65dfec9bfdd37fb17ff64dfec7bfff37ff46ffe5dfed2),(pack [192,74,58,286,39,179,150,0,348],0x26ff64dfec1bfd837fb46ff62dfec1ffd8b7fb06ff65dfec1bfd837ff17ff65dfec7bfdd37ff47ff65dfed0),(pack [214,58,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff66dfec1bfd837fb06ff65dfec1bfd937fb16ff60dfed7ffdd37ff46ff61dfec0),(pack [74,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1ffd8b7fb06ff64dfec1bfd837fb07ff60dfec5bfdc77ff46ff60dfed0),(pack [98,286,39,179,150,0,348],0x6ff60dfec1bfd837fb46ff62dfec1bfd837fb16ff64dfee1bfd837fb06ff60dfec5ffdc77ff46ff60ffec0),(pack [302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec1ffd837fb06ff64dfec1bfd837fb06ff60dfec5bfdc37ff06ff60dfec0),(pack [84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb06ff64dfec1bfd837fb26ff60dfec1bfd837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [195,81,198,207,156,84,179,150,0,348],0x6ff60dffe5bfd837ff07ff72dfec9bff8b7fb36ff64dffc3bffcb7fb26ff68ffec5bff837fb4eff60dfec0),(pack [135,198,207,156,84,179,150,0,348],0x6ff60dffc1bfd837ff47ff72dfec1bff837fb36ff64dffe3bff837fb26ff68ffee5bff837fb4eff60dfec0),(pack [210,207,156,84,179,150,0,348],0x6ff60dffc1bfd837ff47ff72dfec1bfda37ff36ff64dfec3bfd837fb26ff60ffec5bff837fb4eff60dfec0),(pack [270,207,156,84,179,150,0,348],0x6ff60dffe1bfd837ff07ff72dfec1bfda77ff36ff64dfec3bfd8b7fb26ff60ffec5bff837fb4eff60dfec0),(pack [267,156,84,179,150,0,348],0x6ff60dffc1bfd837ff06ff72dfec1bfd83ffb16ff64dfec3bfd837fb26ff60dfec5bff837fb4eff60dfec0),(pack [169,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb07ff64dfed1bfd83ffb26ff60dfec5bff837fb4eff60dfec0),(pack [195,84,179,150,0,348],0x6ff60dfec5bfd837ff06ff62dfec1bfd8b7fb06ff64ffed1bfd837fb26ff60dfec5bff837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [60,77,100,103,79,74,118,302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ffe2dffe1ffd8f7fb07ff74dfee5bff977fb8fff67dfff5bfdcfffff7ffe7fffd6),(pack [156,74,118,302,39,179,150,0,348],0x6ff62dffc1bfd877fb46ff72dffe3ffd8f7fb47ff64dfec3bfda77fb0fff61dfeddbfdcf7ff46ff64dfed0),(pack [160,302,39,179,150,0,348],0x6ff62dfec1bfd877fb46ff62dfec9ffd837ff06ff64dfec9bff837fb46ff60dfed5bfdc37ff06ff60dfec0),(pack [188,302,39,179,150,0,348],0x6ff62dfec1bfd877fb56ff62ffec1ffd837fb06ff64fffc1bfd837fb47ff60dfec5ffdc37ff06ff60dfec0),(pack [230,302,39,179,150,0,348],0x6ff62dfec1bfda77fb46ff62dfec1ffd837fb07ff64dffc1bfd837fb4fff60dfec5bfdc37ff06ff60dfec0)] ++ s0.drop 8
  let c1 : ℕ := 0x16a1b9d064c497912ce8de26eb43f6249e182451220756908c6559d1bc50fcf0c41e066c6f0f0c2d04c68c1ce0c7061c954392078e42be1b4c9959911bc55f083c0cdc7bd1a135e48e0ee143290a41e066de4531a8e42bb18ca83c218a471214cd51db57651a0aec8384c690786f18e4383058931e30c21f932a6d48e406ac312b523070c18836189624bc8843c19f4cd1b5c2deaf80cfbc071242f80d58bd943237e71018485a8a5150cd20dc18e206e142a612250071037086f060e26b08c5c84382276ccea4014b95ccae25c404c945e1936e723585a8b831e028302634705c189f4a5ce268c7c63a2bd4ce0af42e436f106e0ccb3d4cd1060db0c49162279909498d2ba8bdd3286d936f26b460cf006251bc488a2f74c821148a2dc12111b4830a83218e3c896a51be8335cc4eb247e263130e0fcc7642e5cc4384c758e411083ee7377861bc488484c39991fa90131c42e3c20dda99136a0715e1841f4c69bc510a46b42e26a03506d939b907cdb373436b963431299143f0c1932ab18a3a9bac312f0c38092350b86eb6512d483e8b3a44b2d4aba885c8edc76cc509e15a83df96a42e70c4a648da485c6e13d1d35adc16da0c18de306618e4c996a507e8332d4967431c99341f8de2e003070af060cf0c42e057c60c2e736babb060c74a23f31d90b8daa4c8dd583a81d28df1b5e8e81d24c6b78ce461d48e09bc4e021a8373b128da54780c4b1d8da499220c8b9c350c4a1798b9c38485c6d51bb189499220e0582e681864e986adb6885c4c8dcc5e8f1c863a9108e6ef0c376861534c99136c3126e71734780a63931c1a80b0057ee60b18b9c3c309606f1781968d3257340b3108931c41f4193c0038b735425312931a4191832d49e4507e79137d90b815e6d741f88ac84a4d3a0c907248e2c6a6483508320e286ad324db442e3c3de197340b33c102c0dae380c6f906484a380a69932218936a061c83618616a06656285d857a36a0bb86f10cc9cdc5ec83c98f2bb0de2da43690b9ce2041815e3704dac418579870837e9974d39d8d32e6d620c2131ba147e1621bfd5d86db25a0d609683580b7abd63924c36441b48b130603699e58bb01c15761c405e62e79a78878e66f08798a64990aaec20c16245e66d620c3740aea2e34cb9c405885a1
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [137,115,195,156,61,20,58,27,43,62,65,84,179,150,0,348],0x86fff2dffc5bff837ff26ff7edfecdbfdbf7fb06ff6dffecbbff837fff6ffebffefdffd9bfff7fff72dfec6),(pack [231,61,20,58,27,43,62,65,84,179,150,0,348],0x6ffe0dffc1bff83fff06ff62dfec1bfd837fb06ff64dfed1bffa37ff36ffe3dfee9bfd9bfff7fff72dfec4),(pack [22,58,27,43,62,65,84,179,150,0,348],0x6ffe0dfec1bff837ff06ff62dfec1bfd837fb06ff64dfec1bff837ff36ffe2dfee1bfd9b7ff7fff73ffec6),(pack [60,27,43,62,65,84,179,150,0,348],0x6ffe0dfec1bff837ff06ff62dfec1bfd837fb06ff64dfec1bff837ff26ffe2ffee3bfdaffff7fff72dfec4),(pack [77,65,84,179,150,0,348],0x6ff60dfec1bff837ff06ff62dfec1bfd837fb06ff64dfec5bfd837ff26ffe0dfec1bfdc37ff4eff60dfed0),(pack [97,65,84,179,150,0,348],0x6ff60dfec1bff837ff06ff62dfec1bfd837fb46ff64dfec1bfdc37ff26ffe0dfee3bfdc37ff4eff60dfec0),(pack [112,65,84,179,150,0,348],0x6ff60dfec1bff837ff06ff62dfec5bfd837fb07ff64dfec1bfd83fff26ffe6dfec3ffdc37ff4eff60dfec0),(pack [78,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfda37fb06ff64dfed1bfd837fb26ff60dfee1bff837fb4eff60dfec0),(pack [156,84,179,150,0,348],0x6ff60dffc1bfd837ff06ff72dfec1bfd837fb06ff64dfec3bfd837fb26ff60dfec5bff837fb4eff60dfec0),(pack [169,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb07ff64dfed1bfd83ffb26ff60dfec5bff837fb4eff60dfec0),(pack [195,84,179,150,0,348],0x6ff60dfec5bfd837ff06ff62dfec1bfd8b7fb06ff64ffed1bfd837fb26ff60dfec5bff837fb4eff60dfec0)] ++ s1.drop 6
  let c2 : ℕ := 0x4cb265931c5a399fd1e4dae2c416905d483c86b18cb6a95e4aea419265c8a21b2781a63d0644320c3a63caf05a30df0708af082f4c795f085edb47801b508a21bf0df07389144692f41761b52aeb575a1266324320c38b485887104179cdc83035c4ca90606b01b220c0d70364af04c7164c30431d0ea1bb593acb12dc8c2d916f4bb9a06c9e06af242486fa390e00781a12a14d1ef5bc2655c004b317ea1295e53224252bc9194f214191c508a288338a26408b61d44192bc96823a126b2bc9e44f250d91b7abb44574cb914532a83222d9150364da938a116c3aa9970d938008b630d38821c932b31a376875036430d424aba90929966d4b195b5298e376ac155e630b186a780e281b2228a12932c3104392ba98ee98f38a0da13a050212eade5efca0850407d0e6f7464ca8db08d2f581089849e1eca22edd74845a31fafbd79663a45b57536a6378ca225987e06acb86aec2ba9064c49380a129e02b405780c8063d5d81ae263e90a8a88533d2d93a4698e59c055f106546511443a21b217e8c2d31e47e62316e48a8f4b0e9176d5da44537fbc0dc0099557a971509e8370c385e4de31c631447b8b98e2064e8c185f0e203b787ee0fc1fb0fc1bb11066f11ab41986202c46d420cae72f7e2408b9a6c11bd5a00db20fcb8a1b4084713949826496896583564f7cc60eb23681ab0d48b445dc90146f5b6932667d484ca28b54190172134e1850d58715ba0f944372daa6488986e10845bac73d1088da17147725a00db06b0f2141c370890284c280d7706414aa780484dc18f7e4e492045cd06698d0b985c857a41e16348561980cd070867edd099412343f09ba2ecac15376caf4854ca0de248d0cf9205e8e5b22d151e60cc57a1731bc462107c8321d6438a85c83e0da06b94830e2a1f9ba099242e0c706b907c0e2a170de2306c4951e438b3264fa8d706402d4378bdb467e33319f8749068f0c39bdcde0ccc4916846fcb2047e83f41985a875e6da1154af843117b1bc63b66f1378867c5ecaec0cf8bd864019b2c02bb0b434838381bb20c83b86e1242ae8073d1b40c411a084c1b6087ce7ade68380c80de283c2d14c78c310705a8906d1a02d418306a06d06eb179ace8c1d3245040dbcc9ab516588d0d6a35d211b8c1aeac21e0c34721064185
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [172,96,264,267,195,252,93,78,84,179,150,0,348],0x16ff62dffe5bfd837ff46ffebdfec9bfdbfffb56ff64dfed9bfdd77fb26ff68dfef3bff937fb4fff61dfec0),(pack [308,96,264,267,195,252,93,78,84,179,150,0,348],0x6ff72dffe5bfd877ff56ffe2dfecbffdafffb36ff65dfeddbfdd37fb26ff68dfee1bff937fb4fff60dfec0),(pack [141,264,267,195,252,93,78,84,179,150,0,348],0x6ff62dffe5bfd837ff46ffe2dfec9bffaffff16ff64dffd1bfdd37fb26ffe1dfee1bff837fb4fffe0dfec0),(pack [198,252,93,78,84,179,150,0,348],0x6ff62dffc5bfd837ff06ff62dfec1bffa3ffb96ff64dffd1bffd37fb26ff68dfee1bff837fb4fff60dfec0),(pack [210,252,93,78,84,179,150,0,348],0x6ff6adfec1bfd837ff46ff62dfec9bfda3fff96ff64dfed1bfd937fb26ff60dfee1bff837fb4fff60dfec0),(pack [267,93,78,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff72dfec1bfda3ffb16ff64dfed1bfd937fb26ff60dfee1bff837fb4fff60dfec0),(pack [312,93,78,84,179,150,0,348],0x6ff60dfec1bfd837ff0eff72dfec9bfda3fff96ff64dfed1bfd937fb26ff60dfee1bff837ff4fff60dfec0),(pack [141,78,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bffa37ff06ff64dffd1bfd837fb26ffe0ffee1bff837fb4effe0dfec0),(pack [153,78,84,179,150,0,348],0x6ff60dfec5bfd837ff06ff62dfec1bfda37fb06ff64dfed1bff837fb26ff60ffee1bff837fb4eff60dfec8)] ++ s2.drop 8
  let c3 : ℕ := 0x4550892e814976e38660b263331ab0762beec4e2eab7a4bb2de9784dd0239cc69a4b9d7d73e3dc1ed2e7defc2831bf906975e37f1479494524c4e862b2ac8fc9cf110984514e221afa88c86d035658c437115047e86e273de8a9efba008846fe47e7c237a44d6333862b1a44482321223e117149e018ec7c6e803330ec3df8e94c4e862b1a444837fa4b8da0f24a2f5a00d599fa221ba04771174b507bf1e720f86247105cc1c12f842649894448cab47b92cce997403c95ce16335f5110c3158d2cb144ba2b8bd01f4302dce148ab790ea919db509cf4cbbd1589c37b1b79116396af24cb8b41b508cd672417c8fc45824538348fcb86119291548a4dd266ae1ae802833cb27d86fe4da658d25e93b07d8e48b815e458e98d0b806a43194e4a12068a1b27859c4cb1caf22c7116d1491e16f34ce1078c4f1702bc8b1c1ce4e4c1a98ee1c241b91b863b2160ea31943a4c890dfc1f437eb51791212238ada4a4b91b93df1cb6d73c84b1c7240e111b8eb21c2399d21132c32041bbc0de1c71022d8626e7046e8e28c416543524c7c179130e3259d36b863885c41c0c80b6498f18e1bb430e32083541795e42e0835370939e47b0e1213d09230d577aca946464a9132985674f0398d91ede0673385aa1b9e1906a44c273c96c46e9a78e843aa9ba781b87c65eb1818fbc311304b326e9c4e8ee4ef2ec32c519547f3923d60384f580e04c682f305e7002654944b3f70fb1d964ec882c986cae62f8d23f48999883b61da3801eb01f77829770bb098f0e08c410b88caa4e9cddb5c1791a9136c91a31086f3d1d39f2295a90b510783200e1263cb989ef279bc0132f1c1b98cc6a634af80af4c6931c179aed472c3a2f1b2e60d4a1441d118826eae5e4184c805cd05e723389964c85e98e20c0b526342e46d4273ebbcf1b4c63c88e2106341786ed64e21e6d4273d67483c0bcb6905c82d42bb0c7c63a2e40e90c8038573c8515779e454774240b905c09952bd074939e995190273d32b32c23da1f85a949d42e374038431c3a606fcc502d479091ed0fcf22786212106470142e1ccc384dd00e12ce9078c9b4ddbc20dfe9cf0e10c41c0041b0bc8b826342d41a92725090af241b4c720d4dc23690b40af01be4ca8700620f014c795f0da47141883c0532d065
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x67513be17248d0fd2741b5ec986eba1748f989539c1205e6a3580fd1764b92885427a341eaee460ba1c402e4dc320e9068c2460e520ad456103b40babc14e21485424dcbd4106255a891502e4710217d21617347623722448dc6642778a7c7e08fa3380ea115c89699d3d1c4661bb4dd963de6a9f45b518f9482f6b4d42808920b7926b2905ed71ef5042915176cd51db10bc9de29f1f80ed07508ae44b4ce8ce0b3d4c9c6f45a06d816205ccf7aa3f3759bb29066ebaf12ce9078e460baacf53271bd1681b60588173373bc6d67461279acc7242683caf105d4c7c63e246a74091a1fa4e80d0c3f446a1a1bc1539edbd4d40d0c91a9bd266a7cd410a4545db3551f49cf1a19714b8a9bd1a1a65ce20af238a217d32cf1e5788709e6a47e1a28d0d39e5d583e90c996349d6251160b122f959eacb4616831a4ed2989ba3201b427845ef1c5110d7d4b6b1bca53328a93b497259a13cb424585a8c714384464179c180bb8832392370c9b42206ebc7263784b310d0869e068484e623dc4424da110abbdb509cca3fa2b86f821f67213699624b020d3d144228ca799dcc6bcb34c1bdd1fd4c8a41583a17dc1a7927b6b75cc4a9cc7a2b8006a45b522c16d48446d8179a63c3822f71799b6cb9973822c273135284941bd25c9664b0a3fa94c750a081ab0ed99570bc47d4850768253655c31619089145daebca78a537bf0a0c6fe41a66ab2c49ba7381ab1d646fea090fa089189c4dd6e38660b267460bc8c743b15f762728a048f7423d415f43e9319b9f46f175e53c529bdf850637f20d4314ebeb9f522a914e957421bfb3558d24e0a4b93809aca681f0943d4a66721f794ea38ab601ab41e4c726391da0ea28f2de91b787e148238f7870df68f28fa20d38003f6b0890a5cc0b984484389229b8e997389c2f1e101f97873310ee64226e39d40ed87500ec3d1692f05f655ad40e947591bfbd146fe224a4b93809ba4b32581d8c48836f78707e5c1a37d20d0dec6de36f11915d98f2df916836a19c905f466d25c960f8031f08916c0f45704a820448b4d90a32ad12334c3d63d15b8e997389c851956f6b0fcbc220bef0878729160da36f1a92d3490276c1ab076242949745d8da06acb187c207e46ff5f51108d4948a63e710476c442f7e4f03d6690e224
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_4 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [195,81,198,207,156,84,179,150,0,348],0x6ff60dffe5bfd837ff07ff72dfec9bff8b7fb36ff64dffc3bffcb7fb26ff68ffec5bff837fb4eff60dfec0),(pack [135,198,207,156,84,179,150,0,348],0x6ff60dffc1bfd837ff47ff72dfec1bff837fb36ff64dffe3bff837fb26ff68ffee5bff837fb4eff60dfec0),(pack [210,207,156,84,179,150,0,348],0x6ff60dffc1bfd837ff47ff72dfec1bfda37ff36ff64dfec3bfd837fb26ff60ffec5bff837fb4eff60dfec0),(pack [270,207,156,84,179,150,0,348],0x6ff60dffe1bfd837ff07ff72dfec1bfda77ff36ff64dfec3bfd8b7fb26ff60ffec5bff837fb4eff60dfec0),(pack [267,156,84,179,150,0,348],0x6ff60dffc1bfd837ff06ff72dfec1bfd83ffb16ff64dfec3bfd837fb26ff60dfec5bff837fb4eff60dfec0),(pack [169,84,179,150,0,348],0x6ff60dfec1bfd837ff06ff62dfec1bfd837fb07ff64dfed1bfd83ffb26ff60dfec5bff837fb4eff60dfec0),(pack [195,84,179,150,0,348],0x6ff60dfec5bfd837ff06ff62dfec1bfd8b7fb06ff64ffed1bfd837fb26ff60dfec5bff837fb4eff60dfec0),(pack [99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff60dffc1bfd837fb0eff60dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [137,217,251,210,65,207,36,81,138,99,179,150,0,348],0x6ff60ffec1bff83fff47ffe2dfec3bfdbb7fff6ff6dffef7bff937ff66ff62fffc5bfdbb7fb4eff7adfec0),(pack [307,210,65,207,36,81,138,99,179,150,0,348],0x6ff60ffec1bff837fb47ff6adfec1bfdab7fff6ff64dfed3bfd937ff26ff62fffc5bfd937fb4eff72dfec0),(pack [252,65,207,36,81,138,99,179,150,0,348],0x6ff62dfec1bff837fb07ff62dfec1bfd8f7ffb6ff64dfed3bfd937ff26ff62fffc5bfd937fb4eff72dfec0),(pack [169,207,36,81,138,99,179,150,0,348],0x6ff60dfec1ffd837fb07ff62ffec1bfd837ffb7ff64dfed3bfd87ffb26ff62fffc5bff937fb4eff72dfec0),(pack [96,81,138,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff96ff64dfec1bfd837fb26ff62fffc5bfd937fb4fff72dfec0),(pack [156,99,179,150,0,348],0x6ff60dffc1bfd837fb06ff72dfec1bfda37ff06ff64dfec3bfdc37fb06ff60fffc5bfd837fb4eff62dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [77,20,23,41,60,264,172,169,84,179,150,0,348],0x16ff61ffec5bfd837ff0eff62dfec1bfdc3ffb47ff6cdffd5bfd87ffb36ff73dfeddfffcb7ffdffff4ffef0),(pack [324,172,169,84,179,150,0,348],0x16ff60dfec1bfd837ff07ff63dfec1bfdc37fb47ff6cdffd1bfd83ffb26ff60dfec5bff837fb4eff61dfec0),(pack [176,169,84,179,150,0,348],0x6ff60dfec1bfd837ff16ff62dfec1bfd837fb07ff67dffd1bfd83ffb26ff60dfec5bff837fb4eff60dfed0),(pack [192,169,84,179,150,0,348],0x6ff60dfec1bfd837ff46ff62dfec1bfd837fb07ff75dffd1bfdc3ffb26ff61dfec5bff837fb4fff60dfec0)] ++ s0.drop 6
  let c1 : ℕ := 0xcd8b102e64552bb3c7d5d641a0cd85d444822141e20d90604cd2219d283b0f1f418273ce4e19b2bd20d960e713909a73de162d23751c9d5f0f084e7a12063e48e186bc78b92b2a9139078ddb33a123578899a84a36d85e439c990233a63c8aa8360bc924548a176784bc020bc8300cda121e1658e217b1d96a089683e189115021199c1d784688dd6641894468cb59b10744e9575598e4784e6c771312dd0d15c9f365aa2eaeaadda8382c221b873d0ea87453e69f21f7087a6c53621362da8e7a2115ce38894569f91b4391919507c393884519436c1b42d11e16f0c4dd0c7a0cc42f18827e4ede2113899c9e650896723091943373c78f86715d4f225793c88af448e98f36a96893290e08c7ae795da5752d11bd274a5c3091d70c2451cab7f532a1766d210bde70af01e4133448cb4418f1bab12531878062488cf48738987396a90646d51c9c39cde6578070886472743f3c846ac4dd25b37a5baa31d23f0c75e3e47e98b8c755de19c2d18cbd350c4e1348891bfaa6426d88c075022467f0a0c6ff0b9af143716d47735163e0537a1d8b97dd52bc43c811a1318518a2c4de8cfc3b175423723e85a02c40b9920438b05e4d43c202eab51197a6a05a42d00e01c4085e2d00b9a6555df05e4d43c202ea4c95332905ed628f23f2261910f6b8ed8c7619972f197a6a0a7442f237149618a84f448ae8076c8a830c185115c67046841b1bd4f3565a891843e7370fd2821ed621d4f90db06d099a294bdade6a84bb97a6a23786d816246e82e64b439b8da0c24a411b457482ea9f21b60da1334cbe6f48a0ee5ef6b4d446f085e41a26e92d87e03b428321bdc6486e6f538c9e6a3b41d41eed1a0b7726312353a0f3544c1d41b8e3451a1c76c3a231e1a1a7e53e4f1e7843c6ce8c5d51a19d4068a3432ea8d0d37af353c318a1ed6a08522b35596286e1169c40e70dc3307128845a60e1bc0da2eaadd746e8ec4462a2f12b21259d44e985cb75db86a281d40845c5ecbe59e90bcb92ba01db22a1f1a8ae33824199c8885a3b41f499a246312ad44c2886e782b800e2147665f185214a8961d42c604223585b02de4c4a8963c188446b0b606ebb70e90b0b9504a74091a5a1266b800e71895782ac146865c583eb3aa3769a81690b40380710277a3e88dd0b9
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [169,309,135,213,252,210,153,138,36,81,21,99,179,150,0,348],0x26ff6affec5ffd937fb4fffeadfec9bfd83fff9fff64dfef1bffa7ffb26ff73fffc5bff937fb4efff0dfec0),(pack [156,138,36,81,21,99,179,150,0,348],0x6ff60dffc1bfd837fb07fff2dfec9bfda37ff96ff64dfec3bff837fb26ff73fffc5bfd937fb4eff70dfec0),(pack [207,138,36,81,21,99,179,150,0,348],0x6ff60dfec1bfd837fb07ffe2dfec1bfd837ffb6ff64dfed3bff837fb26ff72fffc5bfd937fb4eff70dfec0),(pack [156,36,81,21,99,179,150,0,348],0x6ff60dffc1bfd837fb07ff72dfec9bfda37ff16ff64dfec3bffc37fb26ff71fffc5bfd937fb4eff60dfec0),(pack [96,81,21,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff16ff64dfec1bff837fb26ff70fffc5bfd937fb4fff60dfec0),(pack [138,81,21,99,179,150,0,348],0x6ff60dfec1bfd837fb06ffe2dfec1bfd837ff86ff64dfec1bff837fb26ff73dffc5bfd937fb4fff70dfec0),(pack [93,21,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd83fff06ff64dfec1bfd937fb06ff71dffe5bfd937fb4fff60dfec0),(pack [93,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd83fff06ff64dfec1bfd937fb06ff61dffc1bfd837fb0fff62dfec0),(pack [138,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff06ff64dfec1bfd837fb06ff62fffc1bfd937fb0eff62dfec0),(pack [156,99,179,150,0,348],0x6ff60dffc1bfd837fb06ff72dfec1bfda37ff06ff64dfec3bfdc37fb06ff60fffc5bfd837fb4eff62dfec0)] ++ s1.drop 6
  let c2 : ℕ := 0x391b2f8e8c21a31bc718a2d0cb466c2309664b0631a1313521764e996d4dacda94e985da0fa580631914663844543131e4b2031f6f6a74d6283317210df90711c89af9dd93c2cd8259884498638bb9acca312f7384f0a334960e329af1d4197c3560e90c7cde29d3719274c97535e5c30b820d8b144f0c2e496107d84623298c68aa0fc8d4a0d8b04631b2bc6f85c8afa3919b888a463ca189608f251a94ce1628dae787860a37e6d54195ce1c8c36858a0c293529d363196415e843e62887dd08a42bb9c0aedb7b05d0fb8b34aee2cd7100d583ee8aa0bb5cbd91731d0cc8b042ec6dea3c575c83af0c1688b34b1d73498c0668844419b9c2c606ad73862685d82ea4329964240bb8b401b413343e83685b00d5a6749f64fb07dc3e875e28a89f1c1d0b81e23c846ad5da6da0d70e4e3686d43d1588cdaa2c717a1edc3430fc2e25c690b86f3189046e8622ee1d8072ab5164487d06a4daa83e0e3995e2443b1a7d4bb860e7a3931912cb7a1a91d7a38b2031ab2864746f711335274c4a8967c9169a6389c965a95e9b848f641b1155090da839b17a0a06cd13288d49e0a35685c52184a75f732693bd9ae64d3289eb0f30cd7123c2e147ecfd85c143c6d14961b40d4a0f8503134c2957124ba67ebdc665078932f1d8c73c3781b64d30cc06011108d146868a744aa1bee74c98302bdadc8cb2d24727310e286b79c133491442f626a6a18c547779086654322441181e198c419a8f8a8659aee000fa123a62ec50582b800e6ee0026b326071c37864c318936c746110980560ae2f1331e48442b2d1a2ac1468ae2f1a29e48442f6b596d1dc6861f80fc9d8c6464b45bbacb5e8e48a582b2f99448955b508906f09f93b18c7c38a1c27863db131a63b18ebc7c64689b0fda87d3741ce2f40d4a0d41b2391a73e1b07234e79a0071c8ce8482d120da443a4516ca6387380e012060da42e22186fde365d82d94c71b4886f45222608c89f359d2ca939333898e074439d0900e29c403847016e1120436486f3254c983648a483020c857c31038085d45885d86d52d906207332d926ec2ec17522436aa67106098e5771c6cbb08f8894c63e1d439b2d4096086f1238db1c443a486e28ae44ecab4e7c855392f354e80b00e215d88f0cc70f12e004ca963d3202d0
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [55,141,213,252,264,60,24,195,93,99,179,150,0,348],0x6ff6adfee5bfd837fb06ff62ffec9bff9ffff16ff64dffd3bfdd7ffb26ffe5dffe7fff837fb4fffe2ffec8),(pack [172,141,213,252,264,60,24,195,93,99,179,150,0,348],0x16ff6adfee5bfd837fb06ff6affec9bff9ffff56ff64dffd3bfdd3ffb36ffe5dfff5bfd83ffb4fffe2dfec8),(pack [214,252,264,60,24,195,93,99,179,150,0,348],0x6ff62dfee5bfdc37fb06ff62dfee1bfdbffff16ff74dfed3bfdf37fba6ff61dffd1bfd837fb4fffe2dfec8),(pack [267,264,60,24,195,93,99,179,150,0,348],0x6ff60dfec5bfd837fb46ff72dfec9bfd8ffff16ff64dfed3bfdd37fb26ff61dffc1bfd837fb4fffe2dfec8),(pack [252,24,195,93,99,179,150,0,348],0x6ff62dfee1bfd837fb06ff62dfec1bfd8bfff16ff64dfed3bfdd37fb06ff61dffc1bfd937fb4fff62dfec8),(pack [27,195,93,99,179,150,0,348],0x6ffe0dfec1bfd837fb06ff62dfec1bfd8bfff16ff64dfed3bfd937fb06ffe1dffc1bfd937fb4fff72dfec8)] ++ s2.drop 8
  let c3 : ℕ := 0x8de114509430617d5768e7a36c30c2cb26755e26d40be0b914795a027e4e7a1f91ab0885b503681851c4e37947f5d7a3756ce28f9149f40770a4514814e8e7a5c84191cf51a8db499636a05244422bb910e97eb8658c521d39e997afba425963896840106a6c0b2c0ec1cf466641a389a73d4105c83ac8b9932e352584225ee702d42c632bdbec89883f32bdbf49f3240ac21154dc439ea0c9bc61d85190be0c570cb36b8b4ee637388e30be85f0f1e3acd76883574044b8d48b209bba5505c9e708622e40b34b901f4197a18860c992a3ca6f2bae2cd19f87d08fc18c4dd075063e2cd0fa0cbebae9df2e42724e009cf6e3cc7463f1c7160d8282e41ce78285ca8f25db7848cbd5deda820e90d48a230683036a137499715e85d9b5499717d106c2ec6ec6d40be0b909f910f93fc43c2203a62740e94df93938d48742ddab979cf5b5019a4cb9144334992ba113689b46d55751116e717428e3106932edb43938af43182d36d4bcd1b522e54c8265de12af14f98be8b909cf4e81144902306435a17c33e9f317d172238c84cafdac1de1c5c84c90b5188c2d2b9c1c4d91ec8f529a91459a992b9c484ce271bc20d10d68f2cb141a10d68fe3451a1888044021e3c294e996241a66a92d8834cb126ea1306f636f1bd8dbc99a37b1ab0844f04b406d423371324cd4fb0dec6de78229d146523641a83452b19c906878f27d4f247591b40da163174057616406ad4bf1108fb46fe3e147b8a48a458964263c793ea7923ac8da06d0b185a00dfd3f31bcaf2923997c36851798949f84dd110a255c1b22a1f7b8e47c237f47bd1ff12d08020d0dec6dea1945522a84cc7966d42337132ce4b97a29044373057a1631068f71141b23df087634fca77de3c4cd1419d65ed68f7a3c8dfd9301f91bfa915e3d1bcaf288848351bc1d0c6f0c764eca3ca255c1b22a1460dfca44834a3ca255c1a2460ea2cfdc6a4ba59fb8e46fe41a47b93749b44b325810d506947685c8ccc65e1871692bd135232f4e9915065e211261ac1cb9290685c93b09d289725992c085ec63a3b42e5b4e75999f8cbc30e1c11830c7238c5d884827416285c94f0994667e32fae90704bb0b79ba1c2413a0b142e4a3299b10b95d00846ea830617d2742e7867048322ee1724ec274c6e8422dbd
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x2e49e483a89f6aeaa29e6b68ca8e3185491b1cb1b60da16829d027492da1722115d6180446235c5c338984235e88e5cc8cdaacbe45da4195eb0b92e4b2c59c88d0425264993021a7841b548aedbd8658c18daaaf56fcbc7919a84b0ea3c115f01fb25a086a38cdf9865e2661184b325820d0b4059c4e83c1065eaed627dcc8daa9a657a9725630dd7302b6a56307605a0a742172c794e806b4ec62441b78e3c422db11c7a7d86face4466e2649664b07820cbd34c4420c4861d34caf52e4c194c244576d49bb13763681ab1d816829d085c92ce1209bb598989448ca08598a741e0832f169860831218757aa698b9290d517c8504b221112b43231334bc4dd9bb26bc62512328216829d085cc1953a631f1ab0d582cd734787c6f16630c8658c1949608ca846074c3a445442fb1e50fc4676ed20c15e858c1620b003a21c241e2bd293a4dd259c1963784b383291546a46f1577a6505a45805a01c9de4a1984caa740b90b401b41c9c6ac7832e4375db8789946692cc960b144c94c98c744544390704f0b35e99328648a88720e09e15baedc35a08cbd5ea44823226ed60e5c985cc1959b04b31ae0844986df69af0d704224c36fb4d79baedc3c46c7c44ad1bc598c321963065258232a1190685761641becb044d49b5c3a6c790d6d2749664dda4e92cc9ba3561231d8197c3564e9a7255e84424ddacc59628ca8328d5848c76065f0d593a69c94e9a0bd376b31658c1961188ca84010751306d51860739bec9d015f31e43a21c56ed20d95e858c64597203845796261c50e005a118f0714e281f95a04719376b2d17d1c9c3a2dda0e29c9c6141ad5769c0065e3681ab1d80422b412e486b53a0b7710895e4646df932e8869e68f54516b7e44baa186d85d50c6f1c6a532334ec62441b78e3c422db11c7a7d86fac8b0fc274c63e6d517d4c76beece4865e2649664b08462bb03586d718fd1e53a04810e2abb42c2c790d6c23210106821f41a1e3c356ba7ade54323685a027e46ad1bcaf2888591037f3e819b47706742928a423e237f991273d48a3ed1f094891ee292862e259098b180cfa73d32ef0917c46f28f24d9125265de122f88de4d843f063a5d78da11cf74f2321d1948b47929d33549bacb178f0d5ae9eb5150c8da16303684e78be132e2fa
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_5 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [137,217,251,210,65,207,36,81,138,99,179,150,0,348],0x6ff60ffec1bff83fff47ffe2dfec3bfdbb7fff6ff6dffef7bff937ff66ff62fffc5bfdbb7fb4eff7adfec0),(pack [307,210,65,207,36,81,138,99,179,150,0,348],0x6ff60ffec1bff837fb47ff6adfec1bfdab7fff6ff64dfed3bfd937ff26ff62fffc5bfd937fb4eff72dfec0),(pack [252,65,207,36,81,138,99,179,150,0,348],0x6ff62dfec1bff837fb07ff62dfec1bfd8f7ffb6ff64dfed3bfd937ff26ff62fffc5bfd937fb4eff72dfec0),(pack [169,207,36,81,138,99,179,150,0,348],0x6ff60dfec1ffd837fb07ff62ffec1bfd837ffb7ff64dfed3bfd87ffb26ff62fffc5bff937fb4eff72dfec0),(pack [96,81,138,99,179,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837ff96ff64dfec1bfd837fb26ff62fffc5bfd937fb4fff72dfec0),(pack [156,99,179,150,0,348],0x6ff60dffc1bfd837fb06ff72dfec1bfda37ff06ff64dfec3bfdc37fb06ff60fffc5bfd837fb4eff62dfec0),(pack [264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0fff60dfec0),(pack [309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd837fb06ff64dfec1bfd837fb06ff68dffc1bfd837fb0eff60dfec0),(pack [194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd837fb06ffe5dfec1bfd837fb06ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [252,137,231,160,198,193,173,194,150,0,348],0x56ffe2dffc5ffda37ffb7ff6adffc1ffdb7ffb97ffe5dfefbbfd977ff0eff6adfef1bfd837fb96ff64dfec0),(pack [255,160,198,193,173,194,150,0,348],0x46ff60dffc1bfd837fb86ff62dffc9ffde3ffb97ffe5dfedbbff83fff06ff6adfed1bff837fb16ff60dfec0),(pack [176,198,193,173,194,150,0,348],0x46ff60dfec1bfd837fb86ff62dffc1bfdb77fb97ffe5dffd7bfd837fb06ff6adfec1bfd837fb16ff60dfed0),(pack [207,193,173,194,150,0,348],0x46ff60dfec1bfd837fb87ff62dffc1bfda37ff96ffe5dfed3bfd837fb06ff62ffec1bfd837fb16ff60dfec0),(pack [207,173,194,150,0,348],0x46ff60dfec1bfd837fb87ff62dfec1bfd837fb26ffe5dfec1bfd837fb06ff62ffec1bfd837fb16ff60dfec0),(pack [214,173,194,150,0,348],0x46ff60dfec1bfd837fb86ffe2dfec1bfd83ffb26ffe5dfec1bfd837fb06ff62dfed1bfd837fb16ff60dfec0),(pack [270,173,194,150,0,348],0x46ff60dfee1bfd837fb86ff62dfed1bfdc7ffb36ffe5dfec1bfd8b7fb46ff62dfec1bfd837fb16ff60dfec0),(pack [175,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfda37fb06ffe7dfed1bfd837fb06ff62dfec1bfd837fb16ff60dfec4),(pack [176,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd937fb06ffefdfec1bfd837fb06ff62dfec1bfd837fb16ff60dfed0),(pack [188,194,150,0,348],0x6ff60dfec1bfd837fb96ff62dfec1ffd837fb0effffffec1bfd837fb07ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [115,112,141,134,59,41,24,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb16ff62dfec5bff83ffb07ff6cdffd3bfdb3ffbe6fffbdffdfffda77fb5fffeddfff8),(pack [154,59,41,24,93,60,264,179,150,0,348],0x6ff60dfed5bfd837fb0eff6bdfec1bfd83ffb06ff64dfec1bfd977fbc6ff69dffcbffda77fb5fffecdfec0),(pack [74,41,24,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1ffd8bffb06ff64ffec1bfd937fb07ff69dffc9bfd8ffff5fffe4dffc0),(pack [119,41,24,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfdc3ffb06ff64dfec1bfd937fb06ff69dffd9ffd8f7fb5fffe4dfec2),(pack [43,24,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd937fb06ff69dffc3bfdc37fb7fffe0dfee0),(pack [40,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb46ff64dfec1bfd937fb06ff68dffd1bfd837fb4ffff1dfec0),(pack [41,93,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd937fb06ff68dffc9bfd837fb5ffff4dfec0),(pack [138,60,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff6afffc1bfd837fb4fff60dfec0),(pack [156,60,264,179,150,0,348],0x6ff60dffc5bfd837fb06ff72dfec1bfd87ffb06ff64dfec3bfdc37fb06ff68fffc5bfd837fb4fff60dfec0),(pack [192,60,264,179,150,0,348],0x6ff61dfec5bfd837fb46ff62dfec1bfd83ffb06ff64dfed1bfdc37fb06ff69fffc1bfd837fb4fff60dfec0),(pack [78,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfda3ffb06ff64dfed1bfd837fb06ff68dffc1bfd937fb4fff60dfec0),(pack [81,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec1bfd83ffb06ff64dfec1bfd837fb06ff68dffc5bfd937fb4fff60dfec0)] ++ s0.drop 7
  let c1 : ℕ := 0x18c91448906d87842bbcdce8383889bb8da61614c98c1932641f2bd1160ddd31caea20c1b502fa66aa64a6488306d41336638b182da05d82eac63aeb910835e9bb624164cb2098c20c06243115d784031220d105f454a2468f286b4e81b5c60c2f836b85d02e4b182ee07d139eb403b607d14111ce84041a18a28c13af07d0bdac794e85cde38e4816d407d05f0172435a74238c30617c2698b441740b923058908bb7998d491482fa4cd0bd89021f839387d05a61bbb9f36a0b901f43b607d14111ce460a2ee100c4883451e6107083266a72461a1afa4007d2e70a08392b769b5046b6f686bcf0a4cd4f98c76428c9f841c17d8d217217c4719b504810d786bc2e4af52e4915932edb4393c7148b05902668bd9b60f050e70be939e9d0228920460caeb18c867d3e62fa2e447198a28917c0dd01efce263b89dcd41036c1a287e9e967461830be8b6c21f18326a0e4a9f38e4327c43a4fc10f2915f1a4cd7099b68440f348e2b6c0db4f3325a06ed0957557b5c7f44804d610f136919c83210fb22132edbd10f1b5460c21f17c0bd93e62f81830be2e6e17226d115993e4b650112416a2de96d6ade54822f67999754686895baabdad412490721433060ca085042914b924814dd87086189f32409c944669f45a88be057a9c93772de5482f6b4d433fa1982f81832d4499a9f350429148acb4125a1161b88b4139c21746869d03af9d40ea04cd4f9a82148a9bb4dda2616117334fa1c9567e1af2c98b5ebee59336bd75dbaa19f2452d44968de950426ecebe75050429146121ab2c986a238a1ae222420e0d689126328248326eebaaa740914f47315a82619271011a2905c8424a3cb282148a4e0841a2ed9aa4b021a9144338dd750426493241a857c0c19b601740b936a4e98b4122290fa8fa9bb38810fa173485a3b36bd3c35d7577a175e125801624c990b931e36aa741b871ef6ebabd05a51c625b42e49d257c0b19b6505e17916921acdbd89fc46c2e520c1d40cd8c7ebeedc367223419624b3258107465f34839b0d716285c94e61725e1285d4e8481cc242111bc172465e7361ab3708c743451a1b1313762e463c871532a9927861e143e87146d712d1682714378a822e8cb414e8336167a8dd1ae1814c02c65378b2d4f245c982eccfc422cbe
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [131,41,8,24,96,119,46,116,78,264,179,150,0,348],0x6ff60dffc5bfd837fb06ff62dfed5bfde3ffb1eff64fffddbfd937ff0fff7edfff9ffdff7fbdfffe9dfed4),(pack [74,24,96,119,46,116,78,264,179,150,0,348],0x6ff60dffc5bfd837fb06ff62dfed1ffdebffb16ff64fffddbfd937ff47ff7edfff1bfddf7fb5fff69dffc4),(pack [141,46,116,78,264,179,150,0,348],0x6ff60dffc5bfd837fb06ff62dffd1bffa3ffb06ff64dffddbfd837fb86fffedffe1bfdd77fb5fff69dfec0),(pack [62,116,78,264,179,150,0,348],0x6ff60dfec5bfd837fb06ff62dfed1bfda3ffb06ff64dfed5bfd837fb06ff7adffc1bfd977ff5fff61dffc0)] ++ s1.drop 11
  let c2 : ℕ := 0x57985d906058083622a8db4c8b2c83c205a82c416026ec30e9bb0c3a649bb41c2392a0f0b001896268bf4616c690d71075e105930fcbc20db46ff0cab1945782bc190376a3966f10e106185783208341b68b002d42ee1bc46408360bc9bc438a3202ee20c05a88aa2ee0d49eb61f77101d65674aef378bc22382f083772ba82ec8306d410758a25904251c80e229a7631bc7abb43522580880ee61f957507e4e4ac633afcc6237e618836322d15506c2c836a2670c8978f1bc4ddc6f13901c445a82d257787e42f26da2d9963091c3195790654318dae16941a1b50720388a649610dc45950d486a41ce6449c45e3c6ee6d20b5083ac515822bd2638f082da47082f271141936a26385e82e406b167a1f8183211560a9a822b0c195d430a221b6a131b5d7a4b86a1b828454e63694aee46b0d7b14593f1c51b40be899b3248302638db42d038857906d08366d50b40589324a4eb2d4c1d7373809b6948a42e1a1ac153505c922b327c83498c36d05cc5f499217c0c182ea4dd22b527593f47664f92da17284f45dd75c83c5a30d4164ce2105f442dcce3762d01621c410937338ddcc90db4b2a392bc202ea2d01621c41762bb1278290637630d3883dac51f7338ddbc202ea1d20ba9b6a6482d01621c40a74525427d2748d71c56e22d454823a17b5a6f48d573e5209e59154f053883d1e6489f35951334ea04cd4f9ad447224cd50429161064e066acc71060b272c98c34e406d54c906b5e1044578426545a06ff16820e035858e0bc9b6837c4570df2630616f0c20d0668dce6ed36d10702e86ed0bca64c3504b325841ad0922d00b985d5e1030d0d78b402e6da822c0be90602d10c33c0460c2e73764242bc8c463929b9d0b85b42c79b6a63831918cc7160d7061583963c89086f64f9bb28fe4b3835b139e106d30b7c6fd06099263c8c64da42d32bad1d0db4f083760878da4c4678651d0e4adb06de9068db09900ddbc20db06d841991546191c7389c715e10aef4c906ecddcc4a3761bb9320f6b224168d34c991b999bad37a9a678190ac6186ec8dd3c3a0bc6d237610b932105f3928afe8fe4b362741ad334356266abcd6111ba6e21b4c8866d80cf963d8929bd78d8c8263c832373963d32ec796270c743b01d32bd15da0c019f18620e238e990
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [153,141,192,78,138,93,24,309,179,150,0,348],0x6ff60dfec5bfd837fb47ff72dfec9bffa3fff06ff64dffd1bfd9b7fb26ffebdffe1bfd937fb4fff62dfec8),(pack [231,192,78,138,93,24,309,179,150,0,348],0x6ff61dffc5bfd83ffb47ff72dfec1bfda3fff06ff64dfed3bff9b7fb06ff6bdffe1bfd937fb4fff62dfec0),(pack [156,93,24,309,179,150,0,348],0x6ff60dffc1bfd937fb47ff72dfec1bfd83ffb06ff64dfec3bfdd37fb06ff68dffc5bfd837fb0fff62dfec8),(pack [192,93,24,309,179,150,0,348],0x6ff60dfec1bfd837fb47ff62dfec1bfd83ffb06ff64dfed1bfdd37fb06ff69dffc1bfd837fb0fff62dfec0),(pack [210,93,24,309,179,150,0,348],0x6ff68dfec1bfd837fb47ff62dfec1bfd83ffb16ff64dfed1bfdd37fb26ff68dffc1bfd837fb0fff62dfec0),(pack [138,24,309,179,150,0,348],0x6ff60dfec1bfd837fb47ff72dfec1bfd837fb06ff64dfec1bfd837fb06ff6afffe1bfd837fb0eff62dfec0),(pack [156,24,309,179,150,0,348],0x6ff60dffc1bfd937fb47ff72dfec1bfd837fb06ff64dfec3bfdc37fb06ff68fffc5bfd837fb0eff62dfec8)] ++ s2.drop 6
  let c3 : ℕ := 0x634d1e693b0c8258232a1010a471a8a587503a49150dfd9ce4ec26ed1fe0d74798523c20b911ba0bb0d4a3741f4389d1fd39219f37385d9e109d017d46e888a1bb522bc7ae666d71253c2297e3f15d7a915e3c4e0277a2ed1f547978417221202d38dfa6ece268fa45dd1e589d1c62e437d8c709c924087d1319738389a2460d6c9d1d42cc5bec638909a74189cc69841d1e4e082fa17b37a5baa3b44d41204e0933a2eaa246106c4e45da41a106c4e48311f83f49d06fcb3545f42f638237a5ea83b499d175520c8bb448a3ea100435c4b3c15b5099a4cd1b6084499a393a73e38c1af4261159b504451699b4c31830a183110e0c258f0d791ac91a1fabaa0846e5f47f483234035e84ca3b27413502fa4261bb9e08aeb78d9cf438a6ee39c2cf468a5d92e4c7bde0a44538821311f48bb274d1d910b1ef62786ace208bba3b13a536c6d857586bc5f41c50e8b69642c5c98f7a8b0986f0538851d91764e923591588d68fa21f115887c4450d721268ff0c84cd061de1075f5822bd117689125823e9eaec855d062511515f4b9e19c09024572c79db1b884815040b5038a4814dea6a11a0906a3fa24517789642646f0442c4e44aa65c9d91cb26eb13a92eaf42c8313989c8cac4b420312c4dd454a2a5122c4e82fc1806185b441906ed064f081831b4d32630683051e02ecaf321885da38441f20e26313e619a221c6fcaec42e2c7c1a82ec6eb632b7105f4176425a6406331bf4c81b608906d80bb3c20ddc5c8219318d8a347c41a1b551303562bc1bc48d285c786115c5786d51722639b5c7204c926488b62ea57a21fa63caec36d0ba88b099336d06fc3367202d9a6496082d22c013761728bb1e72906e6adc4b9a9c40992773520bdf8e211ef792c7bd48aa2c4e81205e363ce52088cde1eb8a3afa7ce3dea08522c20d10b05f29293814824cd7a3c258f04a4114191f13e71ce8f7a17ce2188d292948a3dec79388420e0d71ef42f9c4313f08327022ee93acd59920d6267506457626ecde285c16a33549bb31884836a95e41d53a31bb830e993172116c3362ea44c1bb8b467594ef9c805d49920bc93760c0f0b66a8ba8e407114c92c105a8af463190bd09841b18c86f96a0352645bc2030ec8b4554180b20179169269c37731c37706f90c4c4c
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x5b21d2d628e0c6319e5446820b59641f0f0c23744297260fac754608d5896c39231a287c9d223791488dc9e6772105b898960a1b10388b45f49a8832c7bd4827a54de922845af05388213d17747621a96d93be5c90e29bb89df07e388b7d9b887110e70714e2072323487005f4aeb90b5790dbd1ef2180b51e0a71084193bce218952e4dd093e63b6575a7cd8c817690b22151a046b22b13a68ec4d69a651e9e0a99738833549de444235c739eae73d529d1d846e4cd4f999c1becb514e78d0c8fcb794cb9c409de444b9fc73876cba0b9a9c41eaf49d529a6a28ec237266a7ccce0435235a4191f4c7937fabd48d04440d64d7939241f6390bf461706546510f835d0c8a56420d176da81864c88902a080fa07e45f499738896dae851c642623053247335798d5848c481504136cebeaf23a336a6e851c645dd2761908c121ac2011230c8a4eb13886a8835798701e1d1c664e8c6571236f308a73dbf237b0ec164ebf73250ec0c76bef479c4cc1ae0d7080a3fc20119a4b03999c4ec115f8aea27ce3aeb049b11720e943524571d286a459064c1c96644f581a90b9833e9a84552d90eb28d4b9c32c9094f22388a13237e590418164191f5f83774c8a0fcdf64c911545f42f86e246f46a51bd86e277dbed72f1608afe38271138226e88b61d13771720618862584164ceb29df4de3d5c7688981863ccd634db4393bc266713528dfa77dc410605b25ccc5f42f817d0be1bb534c991116c33edda9a64c8948a6ee392b6a189c43545d93757412235bca90476826b27688cebbcf673c49326eaaa459119992958c4e1d44c889f8daa4efd2b47e0bb083257d0ce105f841b27d73e78533227ccb202fa4f9a6685ed1ce6fc89754123915a8ad44f30a411db38d45f42f6ba1488d39ea45277a2450988d0270220d3a0f54706b7e5098891280b356958c4e21ab13886b0834489850ea03b65d03d5ce7aa5311b93353e6670a3f90d639c4cd11baebd73e6704609d4076cba0119ae194a6234266a7ccce0df912e91f937a2a353219c1c6a48e399bd50bb29cf522b7e44ba4ed5c327ccce0e3517d0af4b462f61833d51c1af414e7a9151774ac277a13193e90647d0f787b8b042669ebc9025c88e5a3d18d23190ea57de3fa5907871ef90d71cb6fcc17c9d84dd
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_6 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [252,137,231,160,198,193,173,194,150,0,348],0x56ffe2dffc5ffda37ffb7ff6adffc1ffdb7ffb97ffe5dfefbbfd977ff0eff6adfef1bfd837fb96ff64dfec0),(pack [255,160,198,193,173,194,150,0,348],0x46ff60dffc1bfd837fb86ff62dffc9ffde3ffb97ffe5dfedbbff83fff06ff6adfed1bff837fb16ff60dfec0),(pack [176,198,193,173,194,150,0,348],0x46ff60dfec1bfd837fb86ff62dffc1bfdb77fb97ffe5dffd7bfd837fb06ff6adfec1bfd837fb16ff60dfed0),(pack [207,193,173,194,150,0,348],0x46ff60dfec1bfd837fb87ff62dffc1bfda37ff96ffe5dfed3bfd837fb06ff62ffec1bfd837fb16ff60dfec0),(pack [207,173,194,150,0,348],0x46ff60dfec1bfd837fb87ff62dfec1bfd837fb26ffe5dfec1bfd837fb06ff62ffec1bfd837fb16ff60dfec0),(pack [214,173,194,150,0,348],0x46ff60dfec1bfd837fb86ffe2dfec1bfd83ffb26ffe5dfec1bfd837fb06ff62dfed1bfd837fb16ff60dfec0),(pack [270,173,194,150,0,348],0x46ff60dfee1bfd837fb86ff62dfed1bfdc7ffb36ffe5dfec1bfd8b7fb46ff62dfec1bfd837fb16ff60dfec0),(pack [175,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfda37fb06ffe7dfed1bfd837fb06ff62dfec1bfd837fb16ff60dfec4),(pack [176,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd937fb06ffefdfec1bfd837fb06ff62dfec1bfd837fb16ff60dfed0),(pack [188,194,150,0,348],0x6ff60dfec1bfd837fb96ff62dfec1ffd837fb0effffffec1bfd837fb07ff62dfec1bfd837fb16ff60dfec0),(pack [214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb46ffe4dfec1bfd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [112,122,96,62,81,39,134,119,214,150,0,348],0x86ff60dfee5bfd837fb16ff62dfec7bfd837fb57fff5dfefbbfdd3ffb7eff74dffdfffdb77ffd6ff70dfee4),(pack [99,134,119,214,150,0,348],0x6ff60dfee1bfd837fb16ff62dfec1bfd837ff46ffe4ffec1bfd837fb46ff60dffd9ffd837fb0eff70dfec0),(pack [264,134,119,214,150,0,348],0x6ff60dfee5bfd837fb16ff62dfec1bfd83ffb46ffe4dfec1bfd837fb46ff68dffd1ffd837fb0fff70dfed0),(pack [154,119,214,150,0,348],0x6ff60dfef1bfd837ff06ff6adfec1bfd837fb46ffe4dfec1bfd877fb06ff60dffd3ffd837fb06ff70dfec0),(pack [134,214,150,0,348],0x6ff60dfec1bfd837fb16ff62dfec1bfd837fb46ffe4dfec1bfd837fbc6ff60dfed1bfd837fb06ff60dfec0),(pack [154,214,150,0,348],0x6ff60dfed1bfd837ff06ff6adfec1bfd837fb46ffe4dfec1bfd877fb86ff60dfed3bfd837fb06ff60dfec0),(pack [169,214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb47ffe4dfec5bfd87ffb86ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [211,96,137,176,207,173,194,150,0,348],0x46ff64dfec1bfd837ff87ff6edfec1bfd937ff36ffe5dfec9bff9b7fb16ff66ffff1ffd83ffb56ff60dfed0),(pack [210,207,173,194,150,0,348],0x46ff60dfec1bfd837fbc7ff62dfec1ffda37fb26fff5dfec1bfd937fb06ff62ffec1ffd837fb16ff60dfec0),(pack [312,207,173,194,150,0,348],0x46ff60dfec1bfd837fb87ff62dfec9bfd877fb26fff5dfed1bfd837fb06ff62ffec1ffd837fb16ff60dfec0)] ++ s0.drop 5
  let c1 : ℕ := 0x5959205b54af258d8c268f8c6341b0ba96166db3888ba833e43e6d347251a884f23737e86fc85b7a257a09e6e2666c4d88f4a2fd5041c40e022d217ec1808b045bba78ee21b131a17b8bf48aa4301701bfd0784f339517adc5f1de6f3a7da374c8c8de46e8dfe4678e4c1f58ac45b12e86b4c508f6281890ebf038e63aa34132e31f2e2bc0cb8b07f8e441818eb1bf5b23d609e62373b613a5c4c4ec1da08ddc4c7a93caa2a9e5ccc45c30e08c7084a2ce32154329e15d057a1c4c84a1702cb10941beb9f116e634aecb9f1160dbc83222c115cdfadc21c723523df88e391c7bd688dea6e116d211859c7858700620b640d7a2903e87104e82cb098648d4e8389ae6a64e8f7963a1486288e4419f122f587c2419846eb861c70e09ed89d07132d916884e965139089d21c54e4a261f1a8d09b013a59448a417551f2404670388c72d8c748590b20f106c2c40bad1f11f425d3d2a9048dc5b26594c6996438e261b3128f82f657c265c5f0c63787c7aa3bb1cb1d40e915e42d2217b698af0f0f8f794060c09ce8ef17bc6fc8985959770b98a2b1c70e096a89d0a3f17be3c29a89001e190e2b735b1b191e445b937fc726e5ec8c83f42dcbde8853af2351e7078684f9a0c4d8798675adce1bcc8825bb3614a835290228a119466046eb2d59647ac46552fc4a68ca240b2d49decd83952d50eece0f46e97acbbee0fa5f894d74035271332d49def0c63207099104574371204dd430671341b196b74044d92d137acb23881c8d3be7253928ec474b49a280894d2065908f826f15e0cc46755d3e952f3818f3cb968872a6eb1e18468cc42ce32153c2c753c308c1bd42d283f140596439223586ba90b08c6f50c8120c32063ac72d988f01830428cf0c723624a329bd4b543b187dce462697079e1abb94832ec212863c6ea186c28cf0c7234fb08c0ec62321183c899647861191e609e625371c93ccf0c6ed7989c40bb8701391bd660d94bf1169d7a6487238e5a328eb24c3baabd6c6a4e0c5962338488b60af44db94335e86d3576170d73c41b9e19c4535b1dd8900bdf1fd424c1f690b0b87060d49688f5bba327414105dc1ab4182bb0ca263ac18119d0cc5a82d007489e13b1b768ec62321c74c9970cc637060d59194b0b8302d913a08bb65852fcf30618
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [233,112,214,157,175,194,150,0,348],0x6ff60dfee1bfd837fb86ff72dfecdbfda3fffa7ffe7dfedbbfd93ffb66ff72dfef1ffd837fb16ff60dfec4),(pack [160,214,157,175,194,150,0,348],0x6ff60dfec1bfd837fb96ff62dfec9bfda3ffb26ffe7dfeddbfd937fb07ff72dfed1bfd837fb16ff60dfec4),(pack [232,214,157,175,194,150,0,348],0x6ff60dfec9bfde37fbc6ff66dfec9bfda3ffb2effe7dffd1bfd937fb57ff72dfed1bfd837fb16ff60dfec4),(pack [270,157,175,194,150,0,348],0x46ff60dfee1bfd837fb86ff62dfed9bfde7ffb36ffe7dfed1bfd8b7fb46ff62dfed1bfd837fb16ff60dfec4),(pack [160,175,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfda37fb06ffe7dfef9bfd837fb06ff62dfed1bfd837fb16ff60dfec4),(pack [169,175,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfda37fb07ffe7dfff1bfd83ffb06ff62dfec1bfd837fb16ff60dfec4)] ++ s1.drop 6
  let c2 : ℕ := 0x4e80d58748f21baa97a16887608363d158a2738392370d0ea494185bd14da57367870bf5e7030dafbb36076299083fa2f46168ab7099d81156b192e2acac3aab193af1281102e39717a8649d26153c34c8c3591c999fc7250722f9a4d2d8e6461ac8e4ccfdbd2b2b45ea2ddbaea1b0fc92d896662871342e496c8cabaaa260ee6f6e4520d58ee63821bf1d7e396f712fd88cc9e6f845034d2c6d247e4de0b8c90299538a3c85b7a36b6da23dc4b45c5914bc8460d06c0cfbc793ea331580ccfcee6cb28e498616a6f0d31417bc6d28c1baaacc693132198cc80892036964423046d63696de9d2db7a36b44b938072a35628a197de684e02703ce06d7498baac721e051c84260b482eaf081b4a374f7037f6fc85d909836b6deb35545626ba41a3d2eaaf4b6462d50e4707c2468da51823523ac87dd6a872366add55bb4501786a2ec76e77650147787428f77842740b202fa45d8c185f41748418c185f417462451f0b38f1e3a8277110a5df5a996415ea4b0a3e1d7cc4ecabafc0e844ac8cd1299600b388971b59ef618ae4212d12cd6a035650cb36048c36b1b4adcc9c07733e11ef56ae3a54848ec4c7625378423dccbe3a17c89d7c7223915a98e96e6d5df6750e9573e2906fdc23dbce4b43af86551361c54419caa14734827e27404d24e01250928ca2de31ee8a00495496125238472a9cc47bbce18f86275b39b6d74025a3d623debbeb9f1353e06be27ac1d89ba874af349baa338bb932631d2baa4351c84c6bd060c8de66ed4c68336f414392bca3dec758f7ad123de9e13b1b2c04171ef5a238315e0ca21ab067e650e421c147a85ec63e9941e146121ab0cf8c249d347c63ab3611303a83b18e444bab645aa29059609f427492e96c8b543b18d4919486e246ac213a03b48e38969eb23a81dc0ee076d5f88333db47903b81dc0eda1453284de9c9dbb47013251698db48300cd0baa0fb0b99b00be10e4f9122a910f13245b57906c907845b57906b109135e12e9c431288a4264a3389e6b4030a0d58db29ce134bcb88b6f0d17d52150947016da11ac35b485631b6a8b4547a380a1c96c04c97b893cd6c8638129894c71c8f63b188dd45e2447c98e8848a20b71313c11ec2531c808ddc18dda6591ba8b42c7542da13d1065df4fb3cb9e1b07d
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [214,217,169,160,176,194,150,0,348],0x6ff60dfec1bfd837ff96ff72dfec1bfd9bffbb7ffefdfee9bfdebffb06ffe2dfed1bfd837fb16ff60dfed0),(pack [232,169,160,176,194,150,0,348],0x6ff60dfec1bfdd37fbc6ff62dfec1bffb3ffb1fffefdfef9bfd83ffb16ff62dfed1bfd837fb16ff60dfed0),(pack [191,160,176,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfed1bfd937fb17ffefffee9bfd837fb06ff62dfed1bfd837fb16ff60dfed0),(pack [169,176,194,150,0,348],0x6ff60dfec1bfd837fb86ff62dfec1bfd937fb07ffefdffe1bfd83ffb06ff62dfec1bfd837fb16ff60dfed0)] ++ s2.drop 7
  let c3 : ℕ := 0x5a212c08d2f4b399ad90e66a1b5034230e7a8ca6da13c1c4cb6485237a871cf586622d11c386285b246fcbbe8bd45ea2f51566219b097ad8becb023e119132ec7c2e486c932eb0558296851023821bf2d51c4c231a4c41fcdfec5f233cca5e88f2e3af8d556a8b443b997ec966b4417041816a8b444655d1ae6ac7571318d194461370e18a09747386f50e0b1287336f532c8e7add65b22d11c1edfba4b92dd65884a234a260384de6578313237f1bf5aa4181bd483211be2591942e0c4b3d6264d1bf5aa2d113a076c0ea9369984de358de26598476f26d2771b62ded31407560c09d05a218a03aab8c1169d30ed932983e8cc71328a95b1977d6a8b444e827d0e70997399b2c9103361994acad63637d455bd613e8af24f34c9a6311bf5aa2d113a05ef1ac87e8b92738250286cbd035266b9d7dc4ce1c3142d526308aa8302d113c689823222923c28814d387089033624e4bc16634b53240abc0bb09ce455a770e469d05b20d58e6c72325022056581d83a81d2e6977331222d92bba74b9ba993072462850321d4928b3d6eba2f59ae8bda4b4d85e68de76230be5b86b3d83f9ee173e78671cb7f5bcef446f4ad8d2063b1323e281c8af0d7098ec5c262f98ef37f5656e13596b362e5eb7d2d7acad0948387b5428cc0a3197a209591770c5585d1e8e70cb20e89bf43a4f349949c443a4e3950d8749656b3d222dce863307f5b1ad8d688b1439ecd84c2238f5b2ac6d5e685f308980567b32942fdd098ea8c19b0a730e7a6116fe86f8338b2bc4ca6a20fb1c6595bd10dd5736b9d149ae72e090ce2cad6163b15beb79e374cc25798e0943749858d9e1a0ff5e84855cf26e424564657716c6b0b50da2f669b06b5b1dcd5658c518e192c0dd8f20a4d419435a837596c1fd608f0d36986c906f06b575073a934c4d0d79b508341766243c1c35ab2d595ac6e3c335f3c30880f0c3a13952780686f5b39c1c91b861c20e05cbc38018cb984c8d0be47e6ebc7a9e5c1c57acb75874a72a302a2dd984500460a2f5bae723300a2ad9b0f031b5c1fd6368916e9c2e438add33b01caa0fe356259a3dd40c5d822a3d6d688f01222a2055d431c3b1a69c3766185961ccc6d6e0911bb230890c7c627bc89e4476f3b02d109baf22642a12989e4695b212c13a04da
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x83007046b884a91487e86b0aea17d0be85ec2ea2d336d0902aec17d06ac5f41ab3acbc10e6c7012c02328b1c2f862620bc8854a99a586ad39c2ea58d067e8f906a2bd08346a47370fa21886d05a64c797305c02d02bb317d320c49246c1820c86241b40835e6235857c1639150352af041806a4f0c57c3c06bb42d2168263c5c857a17215d85c08724241c9c6d03104244ce06a4c5f4cbad806a4f012be51e0dac45541b5ce18acf0337fa63c8aa83657c1bc43324540e01760de29cf57838302f22be2ee1060640f010cdaca95e421d47a52159aadb439ea7cdbcc87e62f8754928f0944ac7f43b0b0b4ca870664eb1979a87f86381be585a6d8dfe4812513db47695de58c9975e130b95172de49bb35f23f21703fcb3a1882d4cf24b2b62b2d4ce7b32c18311f8356f0d42e472d0b8deaaf1c27d8ed22657c0c195e12044cab23060c5b46f5579060d326425081c3fc2070ff472d136b2b18307f9b69326ae92ce840e1fe8e5d789e044b30d43832198c510d431d99642f71739c063bac7639186b1674da823f26ec8dcb1857806aebb0b536d510c15e147a380b1d48d035c6eb4330f248ca83e8ee16d4c7565111f8e487018663cb9e1b1c559d087f12caf046512cd21421e0d646f0dfe9f324097315f06ec41a06a060c31023f07056753246e8217292e7000fde2518c61ad391cd3cda42bf2c6107486a1f457a31456565d50e016d1e042c018505e55e82d0578058d32a469a3a388d96ac4d37886bc37cc464c616302f3317990d1f143f2041a91cddbac763105883841a20d1d1086993674a1900e4a164a1910737a9efc21d10d3c34e0231c22b8c70db26fe63bad4cc3020d7803225b845d81852bd18c63067858da04168a858c081c3fcdc218842c932616f240a0d20d01ab2c62188902f312ee578a4261f425811f83e93268e1b6b466620d3883158416f315a84374a7452590252a6e801c15825792c084b09af31d6be93241852ce9e18db039c87fa37e5c945222610eaf442f5a86c9865eb851c7c63c2a064e4cc70dfe9c041b2bc1e62daa240a1d56a90602f79205e1a1bb24746fce461bb391e25846e7a91c72d928fb0608dfb898c50b645aa2d113a0c5faeeb759bce75f786b7a96a8b4459621c4692a1b5aa2d106ca750595876066674b
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_7 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [112,122,96,62,81,39,134,119,214,150,0,348],0x86ff60dfee5bfd837fb16ff62dfec7bfd837fb57fff5dfefbbfdd3ffb7eff74dffdfffdb77ffd6ff70dfee4),(pack [99,134,119,214,150,0,348],0x6ff60dfee1bfd837fb16ff62dfec1bfd837ff46ffe4ffec1bfd837fb46ff60dffd9ffd837fb0eff70dfec0),(pack [264,134,119,214,150,0,348],0x6ff60dfee5bfd837fb16ff62dfec1bfd83ffb46ffe4dfec1bfd837fb46ff68dffd1ffd837fb0fff70dfed0),(pack [154,119,214,150,0,348],0x6ff60dfef1bfd837ff06ff6adfec1bfd837fb46ffe4dfec1bfd877fb06ff60dffd3ffd837fb06ff70dfec0),(pack [134,214,150,0,348],0x6ff60dfec1bfd837fb16ff62dfec1bfd837fb46ffe4dfec1bfd837fbc6ff60dfed1bfd837fb06ff60dfec0),(pack [154,214,150,0,348],0x6ff60dfed1bfd837ff06ff6adfec1bfd837fb46ffe4dfec1bfd877fb86ff60dfed3bfd837fb06ff60dfec0),(pack [169,214,150,0,348],0x6ff60dfec1bfd837fb06ff62dfec1bfd837fb47ffe4dfec5bfd87ffb86ff60dfed1bfd837fb06ff60dfec0),(pack [229,150,0,348],0x6ff60dfed1bfd837fb06ff62dfec1bfdc37fb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [27,97,80,103,131,230,99,269,172,154,229,150,0,348],0x16ff68dfef5bfdb77fb07ff6affec9bfdeb7ff5effe4fffc9bfd977fbefff74dfeeffffeb7fb1eff64dfec0),(pack [248,97,80,103,131,230,99,269,172,154,229,150,0,348],0x56ff69dfef5bfdf77fb0fff6affec9bfdff7ff5effe4fffc9bfd977fbefff75dfeefffdbb7fb1effe4dfec0),(pack [84,103,131,230,99,269,172,154,229,150,0,348],0x16ff68dfef5bfdb77fb06ff6affec9bfde37ff5effe4ffee1bfd977ffafff60dfefffff8b7fb4eff60dfec0),(pack [155,230,99,269,172,154,229,150,0,348],0x16ff60dfef7bfdb77fb06ff6affec9bfddb7ff5effe4dffd3bfdd7ffb8fff60dfeffffd8b7fbaeff60dfec0),(pack [270,99,269,172,154,229,150,0,348],0x16ff60dfef1bfd877fb96ff6affec5bfdd77ff57ffe4dfec1bfd9f7fb8eff60dfecbffd8b7fb0eff60dfec0),(pack [302,99,269,172,154,229,150,0,348],0x16ff62dfef1bfd877fb46ff6afffc5ffdc37ff46ffe4dfed1bfd977fb8eff60dfecbffd8b7fb4eff60dfec0),(pack [169,269,172,154,229,150,0,348],0x16ff60dfef1bfda77fb06ff6adfec1bfdc37fb47ffecdfec1bfd97ffb8eff68dfecbffd8b7fb0eff60dfec0),(pack [193,154,229,150,0,348],0x6ff60dfed1bfd837fb06ff6adffd1bfdcb7fb46ffe5dfee1bfd877fb0eff60dfecbbfd837fb06ff60dfec0),(pack [207,154,229,150,0,348],0x6ff60dfed1bfd837fb07ff6adfec1bfdc37fb66ffe5dfec1bfd877fb06ff60ffecbbfd837fb06ff60dfec0),(pack [270,154,229,150,0,348],0x6ff60dfef1bfd837fb06ff6adfec1bfdd7ffb77ffe5dfec1bfd8f7fb06ff60dfecbbfd837fb06ff60dfec0),(pack [169,229,150,0,348],0x6ff60dfed1bfda37fb06ff62dfec1bfdc37fb47ffe4dfec5bfd87ffb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [271,293,191,289,267,250,288,36,210,134,214,150,0,348],0x4eff75dfeebbfdcffff77ff6bffeffbfd9bffb56ffe5dfee3bfd8bffbceff60ffed3bfd877fb06ff60dfec2),(pack [271,250,288,36,210,134,214,150,0,348],0x6ff74dfec3bfdc77ff7fff6adfed7bfd9b7fb56ffe5dfee1bfd837fbc6ff60ffed1bfd877fb06ff60dfec0),(pack [252,288,36,210,134,214,150,0,348],0x6ff61dfec1bfdc77ff57ff6edfef9bfd9b7fb76fff5dfed1bfd837fbc6ff60ffed1bfd877fb06ff60dfec0),(pack [290,36,210,134,214,150,0,348],0x6ff60dfec1bfd977ff57ff76dfed1bfd937fb56ffe5dfec1bfdc37fbc6ff60ffed1bfd877fb06ff60dfec0),(pack [135,210,134,214,150,0,348],0x6ff60dfec1bff877fb56ff62dfec1bfd937fb46ffe5dfec1bfd937fbc6ff60ffed1bfd977fb07ff60dfec0),(pack [157,210,134,214,150,0,348],0x6ff60dfec1bfd877fbd6ff62dfec1bfd937fb46ffe5dfec1bfd8b7fbc6ff70ffed1bfd877fb07ff60dfec0),(pack [236,134,214,150,0,348],0x6ff60dfec1bfd837fb16ff62dfec1bfd877fb76ffe4dfec1bfd837fbc6ff60ffed1bfd837fb06ff60dfec0),(pack [288,134,214,150,0,348],0x6ff60dfec1bfd837fb16ff6adffc1bfd8f7fb46ffe4dfec1bfd837fbc6ff60ffed1bfd837fb06ff60dfec0)] ++ s0.drop 5
  let c1 : ℕ := 0x13494191c27bb12e8ed10b835c39bb7590c4db41ae577a0fa1ab2d11d410b90cc1069861c4c6643140d710ea20e6f50ee1e1a9f21aab23c6b2b1b3b992d9ea8b2b2efb84cc2a8c12704dd6e5eb518484c85c1edb11200dedc1ef6b1a4a1d4bfeb411bf984d6aeb2710d3cd0bf679211a131cbfe75f10d2d5c91ae3367f2945bf5738aef97edbc637b1b48da638cc4f2da1161e1b609468a26d6a28cd6f397fc43edc7658ae32e80a1810f97fd0d77406e08c64bbee0d6fc9d40c70b73b9f08786d2b516deb2c57191de627c84ee808832efcdd6642e0f1070828c2a21a704a798bbee1350c93296a2f3310ed780bf63593b8891e6eadfb1cf091c7247821b48879bce63826c98dc6d221e1c93d613a0db12efb79d6e63698519d78414b0850c21d446ecd178f383d43e8bd10f0d256f35dc39ebd2cbd636543ac1f04164c75abbc2098eb081ac33206324811a92caee7cc891b488391824c72efac60632368191a72443c21d519087843ab0866428c8632f082efbe450eb1ee2efa175eb03198519380494cc84f9dcf99122471228da165624a43a8d94b404c7191bc08662b572ef8829e682070ff47bdb7ac514c615e85c8c7541a112093a6d563aa0dabc82ea786d8120c8c893ddb18d8eb3181ae52a58eb0df4db41806b172faf2066c5f45b62d94c84dae2fa21aa0d2e6a43121aa6a05f457817516c9e0a5b617c20d1f02993a3e2bb131eda84185cbcdd61791851630578b04168160035e1730d785e42ea2d02c61b69e0436864615d98be20d265128c41c5e8504318c61484862fbc068f819faf11376bb8f03634937664cf81a4bcd3d32ab644c786b56362bc2ec0b4035e1752c60af85ec5a60baac2c5d42fa58585d4b1898c990ac1037e75f575115486a2be0b98b403f24e026e9c8e64cb640d785cc5a098c17d3126642aec575263c8fc89117d10d5b68b542ead752e822fa228a632642f070b790d531eaec1751630daa86b17b15e8dda2fa99307ee3969c96fd0afae6c1ac63196320c0356631abe135a48a1750be8356c6338212045f4af015e1115b54ae921f06ae8f02f83820be8e022ea4c8906db6883641e12349145800d5a0d8db62fa5952c6833e8716288bd86b82fa6d42c62e686050fcd76098edd0218c1915e0356783867cdaab14
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [20,58,27,43,93,98,269,154,214,150,0,348],0x6ff61dfed1bfd937ff06ff6edfec1bfd87ffb46fff4ffed3bfdd77fbb6ffe1dfed7ffd9b7ff7fff78dffc0),(pack [236,98,269,154,214,150,0,348],0x6ff61dfed1ffd837ff06ff6adfec1bfd877fbf6ffe4dfed1bfd877fbc6ff60ffed3ffd837ff4eff60dfec0),(pack [288,98,269,154,214,150,0,348],0x6ff61dfed9bfd837ff06ff6edffc1bfd877fb66ffe4dfed1bfd877fb86ff60ffed3ffd837ff4eff61dfec0),(pack [116,269,154,214,150,0,348],0x6ff61dffd1bfd837ff06ff6adfed1bfd837fb56ffe4dfec1bfd8f7fb86ff64dfed7ffd877fb0eff60dfec0),(pack [122,269,154,214,150,0,348],0x6ff61dfed5bfd837ff06ff6adfec1bfd837fb46ffe4dfec1bfdd77fb96ff64dfed3ffda37fb0eff60dfec0),(pack [344,154,214,150,0,348],0x47ff60dfed1bfd837ff26ff6adfec1bfd837fb46ffe5dfec1bfd877fb86ff60dffd3ffd837fb06ff60dfec0)] ++ s1.drop 9
  let c2 : ℕ := 0x4c795f05a457a2bb0664e4f72f57a26403342d40baa1d43845fb1b2d2749669a80cfd2745a8f0299647150982e40e111a4b47321ba01376e7935e1b4189c43c1ce6d45cf096631978405e63de45b63a989db844b36e8232a39631e2d007f83a2da86f53c31b5cb0816a47058ea84c2d04704de2f2244b083662e4b4190379c38a710380989de62f1b0e1472dbd4451378a1283a2f0c18f875038a1c224a177c38a1c21070835bd4b0841921288a2f216462d4d91831c990c241e0534b37f26508c8f2219015f4692c56a3e3c35bceb2b65aa6442c26d22325cd15e0b532324232100de7595cd21e44c5f78641a18a31cb43f11906143065a9b83c46e64e12988dd15ccc250fad8dbb532618317311949f319012c03a41d158c3cbaba4f2e0ff29471415e225b0da2e6cdab4e4b6a5b54f38a4cbd657142373c33d6196af22646189d6a83594f997fe93aa1f4f9b7ed6a0a2b1c922b89463684fa88393e6e0f279b83c41cb9c5c50d58e208ca25827cd6e6cc2851a64a97ae265a8242945c20d263d789c84503707bdc498eb18517087cc704c7123485dc1f8988663dc6146759263cc71bf4207251c1f20e04c725a8da1714b8a3b78e8848abac3de9e55c68bac7078e49ed64d9528a3c1bb43925bd2e28c7107c26d087a69f32531a0e78c6e21f1c9091dbf662710fae70f0ce0f31392047446385b9cd3e69f32531a0e78c6e21f5b1be1191f0a32ffae70f0d067519383c73c638313adcd6a67728e44ce1bf6a4158c08d2bb4b609b108353e635890ba26dc4c2f80d68c18e20af037f87145f0b7a4efb740b68c757868c198ea5dcb998b816a08307132204ea034343121289022e42bb574ae8132438091f88f6ca20ff41803f0c754c937a838b324380b289b84b18ba00be1c4cf844c952151a021da3e477435a3069921c4043b2143b6389a190e264e808396d48ca595116038a71065131d46d14931222d92bbcb446fd0d713c2daa380cce1bd4e0c22d8714bb0b4442526f038a862b04375a3ba3b499342416a820e10708357185dc378d7910942d29914774356c51380d1e9b5058c16a1698b001ab6ed07085d46de6eb0d71608dae6289c050b84c75158ed9c4c7731072d919910cc1da1860a0c2693dd897522c8cf12c189e42ab6330c19c9c1ef2e
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [173,210,207,160,176,99,24,59,344,169,214,150,0,348],0x47ff70ffec1bff8b7fb77fffaffec1bfdb37fff7ffe5dfedfbfdd7ffbf6ff70fffd9ffd837fb06ff64dffd4),(pack [230,176,99,24,59,344,169,214,150,0,348],0x47ff70dfec1bffab7fb26ff72dfec1bfd837ffc7ffe5dffc7bfdc7fffdfff70dffd9ffd837fb06ff64dffd0),(pack [192,99,24,59,344,169,214,150,0,348],0x47ff62dfec1bfd837fb76ff62dffc1bfd837ff47fff5dfec5bfd87ffbc6ff61dffd9ffd837fb17ff60dfec0)] ++ s2.drop 7
  let c3 : ℕ := 0x39ea32a90a2fa2581368966a2b2efa7e50eab2c4f98d713e62fa12cbc1d628b2c1ae0ea09d2b6441836a99183521732bd19189df233925040e35c6d52d913e61d1a4d1c45b614810e128ac41c9f34cbb17c3a306a82f265c6a42e06d50b416c8352aec0b4932e58e57920e18a46ec1704c703842e40e8abc141020e107082c41420a4540d48e701d15b20cbc4169f41700745064af05780744dd85cc1723c31e02c8c5a9a634e227045a9bc24e667a885ca2edbf4b534f9c1f145707f22c119d8bf06a82f0be0db22ea2ce269d0c4352631dce23c23dc98c11145f4451222a64cdb306c4cb914486058e0ec48547b8daa4d3b1190c507d422e2850609f9251b704e670677869c4563471418c87493750c810718a1628b641c951fc88b080864577189eb1443741f0c9c7831dc32ad15c2075760d70b6831e62787603a988f833b6a18a0c4f24a21d6bb835264636c10945d8780870841cb545b1ad4d32e1c299236d0dfe30a4d3b17d9190606f518e1b5483837887498eef211b4082c6b045118fbc890b8b3a1ae22baba49df1ae0d6041a7601a9128d15c9f3107128e0fe35c1a9083515cb635a9a7e46b84a35b22d4cc708a87908da04163582288c7de4485c59d4c9057c20e263ad8d6a6f225b50d4a8f44c75b1ad4de5d34e4efcdc86b88a879c15f03a4f0d846167060c9a71a90c790b84511ae57706a47234e8074c3a41d178627406a49d0103923a0ce1d14cb86255e059c0e93c888cf4bd2bd1688890b1422ba0d85ec2ea4c99bb45f4f08221213109899363ad7518a189622c066c8b01d11ac62583a4daa65851f03a50a36613dae934dfb631dcbd9192234c8860aeac576170311d39c45b0cfd2049d24da58a37e9e04e265a208393e63561069cf47b43dc5ce37e9bf45e828137e96e6f054f9b6a98bf0cc8482bc05f030a0cfd1da172c634262c1487d35e18526d9324f1b6461160b4caf00cfdcbc86a19f4255cbe64c2fa0cf9688334daa46812d95d42fa10d0b4033f736853067c3382e6786a428770618b04389917a20e12b323c4ad20717d0be0daa2e683fc7226585b6172066d88eca2a3c128c41a8bd12308368f107f6512d8d0ea6ff0e8a12543eb63b9cb1423908ca9b92cb535021d2ec22166bc9d08ebbccd8c657a2bb0b81944da8
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0xb9bb1e433f31d291286441c7b899cbc3a0feb8622d8739e0219b22dad4214c838645969988e19c2db0714416f5a1d0b3de434a2b62f9160bb61ac37f8c29060458631867d0d698f0e115ea67021f313ae198a299237f8708af549a0cfa0e03825db41c070863b49a3255cddbccde67838709e0f5f42c48c7d88ee460ce06698f21d36d5ac605c8834576866960a99779096d1e04b600cda7326bc3788322ba90e48308ebd7905f420e1b62d4240e8e0515c75c76c3a88f6b83041b738b9c3ce04a66f10cd2d823e32005b0082ebe95e41719079334579576b1326708960e02c2cb9084c38a26d83aa19a84618a1ece36c1073831432caf903a8ae3aee4698e327915cf71657b740b90f4730928ac33e63e1c13e4cc488e01c138819aa8d01bc09191c864a64f1dbd656caf1070e4048e6123b9287c43c369515928c41cb735a993286f8a2b454520d9134bf3252e18f2b4bd50dae306b036c50c90fa14825da3e0ee1bac35c0ff4c9a934cd11068db038a1c25bc19c0c243b866c1e0c41ab5033a19914c220e12eb18de36670465083571549a50ccdb86d820d1dc37e86d820d5c63908cb44a345ebd60e7a6181ab0db040e20e46a0e889463583b91931758a1b71928646f02561d22d91efa7a512b2338ec6786123ae3170c37812c09584a6bac1d0891499436c5c80e3841aa199932e1a69932239bb7087b4759106b3de698f7d33a23c071cf259a651f06f86707c898e06f8bac5c618386f0b9c3382e186d934c631911035d47c83e9c108dcf252e2d2686f8a191bc2e70c1c3785ce19c170c36c4720e09e4262410751f269833f0e057d2be81c52778e90ce03825ce0df2642a0610ea4251ee4ca44c2ca914820e12213297183581478db140c4e0313c20d3e61f930907e5758b8c5213e4c43a36b1b4ae28a4421e1b6335474291627f9978f7149713689994cacafc4d2e7170c8e05c3184a0fc37c5d62e70c1c3829098714b68b5270989186f860e909ae2abbc42b0cda699e882d416a073838af587b73e451c15e210e8c185f45907858c426bcf44a4ebd1240889165885e6be91dd990887693af44340470e1ba8a9595a7426429091d08cc4bbf4977a223dc6d8b8a2580f293e6cd53092e7147ca1b7231d34e4e47c24a57705f42f81a92740638b2c
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_8 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [27,97,80,103,131,230,99,269,172,154,229,150,0,348],0x16ff68dfef5bfdb77fb07ff6affec9bfdeb7ff5effe4fffc9bfd977fbefff74dfeeffffeb7fb1eff64dfec0),(pack [248,97,80,103,131,230,99,269,172,154,229,150,0,348],0x56ff69dfef5bfdf77fb0fff6affec9bfdff7ff5effe4fffc9bfd977fbefff75dfeefffdbb7fb1effe4dfec0),(pack [84,103,131,230,99,269,172,154,229,150,0,348],0x16ff68dfef5bfdb77fb06ff6affec9bfde37ff5effe4ffee1bfd977ffafff60dfefffff8b7fb4eff60dfec0),(pack [155,230,99,269,172,154,229,150,0,348],0x16ff60dfef7bfdb77fb06ff6affec9bfddb7ff5effe4dffd3bfdd7ffb8fff60dfeffffd8b7fbaeff60dfec0),(pack [270,99,269,172,154,229,150,0,348],0x16ff60dfef1bfd877fb96ff6affec5bfdd77ff57ffe4dfec1bfd9f7fb8eff60dfecbffd8b7fb0eff60dfec0),(pack [302,99,269,172,154,229,150,0,348],0x16ff62dfef1bfd877fb46ff6afffc5ffdc37ff46ffe4dfed1bfd977fb8eff60dfecbffd8b7fb4eff60dfec0),(pack [169,269,172,154,229,150,0,348],0x16ff60dfef1bfda77fb06ff6adfec1bfdc37fb47ffecdfec1bfd97ffb8eff68dfecbffd8b7fb0eff60dfec0),(pack [193,154,229,150,0,348],0x6ff60dfed1bfd837fb06ff6adffd1bfdcb7fb46ffe5dfee1bfd877fb0eff60dfecbbfd837fb06ff60dfec0),(pack [207,154,229,150,0,348],0x6ff60dfed1bfd837fb07ff6adfec1bfdc37fb66ffe5dfec1bfd877fb06ff60ffecbbfd837fb06ff60dfec0),(pack [270,154,229,150,0,348],0x6ff60dfef1bfd837fb06ff6adfec1bfdd7ffb77ffe5dfec1bfd8f7fb06ff60dfecbbfd837fb06ff60dfec0),(pack [169,229,150,0,348],0x6ff60dfed1bfda37fb06ff62dfec1bfdc37fb47ffe4dfec5bfd87ffb06ff60dfec1bfd837fb06ff60dfec0),(pack [264,150,0,348],0x6ff60dfec5bfd837fb06ff62dfec3bfdc3ffb46ffe4dfec1bfd837fb06ff60dfec1bfd837fb07ff60dfec0),(pack [154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb06ff64dfec1ffd837fb06ff60dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [255,210,230,274,324,24,248,156,154,0,348],0x7ff60dffd5bffb77fb5fff7cdffc3bfdd37ff36ff65dfecbffdb37fb2fff65dfec7bfd937fb06ff60dfec0),(pack [42,248,156,154,0,348],0x7ff60dffd1bfd837fb46ff78dfec1bfd837fb86ff64dfecbffd837fb06ff6cdffc7bfd937fb06ff72dfec0),(pack [96,248,156,154,0,348],0x7ff60dffd1bfd837fb06ff78dfec1bfd937fb16ff65dfecbffd837fb06ff60dfec7bfd937fb47ff70dfec0),(pack [264,156,154,0,348],0x6ff60dffd5bfd837fb06ff79dfec1bfd877fb06ff64dfecbffd837fb06ff60dfec7bfd837fb06ff60dfec0),(pack [268,156,154,0,348],0x6ff60dffd1bfd837fb07ff79dfec1bfd9b7fb07ff64dfecbffd877fb06ff60dfec7bfd837fb16ff60dfec0),(pack [288,156,154,0,348],0x6ff60dffd1bfd837fb17ff79dfec1bfd837fb06ff64dfecbffd837fb06ff60dfec7bfd837fb06ff71dfec0),(pack [192,154,0,348],0x6ff60dfed1bfd837fb46ff68dfec5bfd837fb06ff66dfed3ffd837fb16ff61dfec3bfd837fb07ff60dfec0),(pack [195,154,0,348],0x6ff60dfed1bfd837fb06ff68dffc1bfd837fb16ff64dfed3ffd837fb06ff60dfec3bfd837fb46ff60dfec0),(pack [198,154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb96ff74dfed3ffd837fb06ff68dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [274,267,97,192,193,264,84,169,229,150,0,348],0x6ff60dfed7ffdab7fb66ff63dffe5bffdbffb4fffe5dfeedbfde7fffa7ff61dfec1ffd837fb47ff60dfec6),(pack [112,192,193,264,84,169,229,150,0,348],0x46ff60dfed5ffda37ff46ff62dffc5fffcbffb4fffe5dfeedbfde7fff26ff67dfec1ffd83ffb47ff60dfec0),(pack [270,264,84,169,229,150,0,348],0x6ff60dfef5bfda37fb0eff62dfec1bfdc7ffb77ffe5dfec5bfd8fffb26ff60dfec1ffd837fb47ff60dfec0),(pack [274,84,169,229,150,0,348],0x6ff60dfed1bfda37fb07ff62dfec1bfdd37fb47ffe4dfec5bfda7ffb26ff60dfec1ffd837fb46ff60dfec0)] ++ s0.drop 11
  let c1 : ℕ := 0xb97b834e4709028a22619890c56eaa2edbd31fd3a33d11b830c5191a9084d70a37ac5ce5918a02105dce9b8e45b51f177de12dbd6fca6a2642b2b1b4c3793e6af262fa2ba642f911b608766431c3b99a6a292e36ca4ec3704484e0309be4547d4bd50db8006b820b2639dc91301c20e8883841aa2e5a22e303aaf222e632303803a45a92e7064031e1c70e0aba68963073801becdc430c08346b036c5332de54a2cc231f0835960f931ac130c6d820e7c9c72448e62810723406b83b67ca0f6877020e33a2418f3865d6612e291a8cb09b2a9844ba36c4425204a0c35cb9c0db170ccc225d0e3841c269325132841c6741cf478441cf923c92e1917a25d46a2d405fa4a366893b96a063e12e8e4041a2477c98d603fc61266c318d5ea7377b71848b921a858293a4520283a3b52146d8f583090ea2c0973683531ddba046ab9c26493a6aef1850750b6a5b517b8bcee6c43e628a738358c638df274c3510b999c8db2408cd8442abb560aaf5b9791a865e73758297246f828c9a7a1d60ff1c89a792de1464a310399d077067047a0ee11a87831d418494323a87c22350f0667448e19c06b90b9a4d1eec946f5846a18606b035c103ae426a4519516941878eb8925d1eac4ba63e3320ee04d625d2836281ee2b8a46a4c88c5020e8f893286f836c3094d81bf536e64f2e2993c24512288386d8f844e98db23e2e265d0091c6d93521074ce59848d4106c81041cb0743a90c9e5c1d80ea2bbc63e576172163a90219c836233896ec8b4f98e38c68f251ac067d6a0c634db1cdc6f0de664f0839ee28ce1bc0db06b08961b610c0b6cf2e7813c94da898c17d51f297a2c0a3aabaa98148585cd1d98a31bb6d2116de1b49a9941154b1cc5f82e866932031f0ec07510e233f6d3c1b0bb03496d592e83fcb172d10708336aef4d312e83fcb07a5ed2050eb1d71039e18ede20e2650df06d835825b927441af013af2d4c41aa615b9931d93c20e3c31c01ee220e3c922dc6f83783b9130d39ce4645e88b68fc5b31c70e086d8356265437cf0d0a339b87e6e788ca7a312c0e6e1f91b60d584ac9f31c8191c6d83560fc9e19182a423c328211a8c981a18d25c4cf385a9977c338458632a114bbe84b2d79bb8f0c8e41070e40c2436c9af0de1f2219f0ce3c3c44219a
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [134,100,24,157,118,141,138,153,154,0,348],0x6ff60dfed5bfdc37fb16ff78dffe1bfdd37fb07ff77dffc9ffd9b7ffbeff64dfefbbfdcb7ff86ff60dfec0),(pack [131,141,138,153,154,0,348],0x6ff60dfed5bfd837fb06ff68dfec1bfd837fb06ff6cdfec9ffd9b7ffc6ff60dfec3bfd837fb06ff60dfec0),(pack [134,141,138,153,154,0,348],0x6ff60dfed5bfd837fb16ff68dfec1bfd837fb06ff65dfec9ffd9bfffceff60dfec3bfd837fb06ff60dfec0),(pack [136,141,138,153,154,0,348],0x6ff60dfed5bfd837fb06ff68dfec1bfd837fb06ff65dfec9ffdaffffc6ff60dfec3bfd837fb06ff60dfec0),(pack [207,138,153,154,0,348],0x6ff60dfed5bfd837fb06ff68dfec1bfd837fb06ff64dfec9fff837ff86ff68dfec3bfd837fb06ff60dfec0),(pack [229,138,153,154,0,348],0x6ff60dfed7bfd837fb06ff68dfec1bfd83ffb0eff64dfec9fff837ff86ff60dfecbbfd837fb06ff60dfec0),(pack [198,153,154,0,348],0x6ff60dfed5bfd837fb06ff68dfec1bfd837fb06ff74dfec9ffdc37fb06ff68dfec3bfd837fb06ff60dfec0),(pack [210,153,154,0,348],0x6ff60dfed5bfd837fb0eff68dfec1bfd837ff06ff64dfec9ffdc37fb06ff65dfec3bfd837fb06ff60dfec0),(pack [270,153,154,0,348],0x6ff60dfef5bfd837fb06ff68dfec1bfd977ff16ff64dfec9ffdcb7fb06ff60dfec3bfd837fb07ff60dfec0),(pack [156,154,0,348],0x6ff60dffd1bfd837fb06ff78dfec1bfd837fb06ff64dfecbffd837fb06ff60dfec7bfd837fb06ff60dfec0),(pack [192,154,0,348],0x6ff60dfed1bfd837fb46ff68dfec5bfd837fb06ff66dfed3ffd837fb16ff61dfec3bfd837fb07ff60dfec0),(pack [195,154,0,348],0x6ff60dfed1bfd837fb06ff68dffc1bfd837fb16ff64dfed3ffd837fb06ff60dfec3bfd837fb46ff60dfec0),(pack [198,154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb96ff74dfed3ffd837fb06ff68dfec3bfd837fb06ff60dfec0)] ++ s1.drop 6
  let c2 : ℕ := 0x3120da13ec61443f1c5d3464cd5b32d996306ee1832d98de24cd43f17a16803826ed43706ac85d0fc27bc63ab664f79c99c409aa0e9d7516ec2fa0d6a6a0e24b2e58336a0b689aa18506bd912b3e84836b10e42ea18341a160947c217963041ab2e1750c79ba8b3e169067c5f4da82da3701610b060d4263d0e419f22b0c7917c4350d69c5099ab3e9901c00882211785ac796c1374af22815e42dda3090c7a148aee790ad80ee4b6682f1c01c8c714625910560a1c10dfacb4e923825a020cc6d24560d78c70e284cd7102cf8e4c5d8836371c3f52032619c9991271441c0c719127592519c9967cb2e38a1dfde90c657832735ed70b62539d80c4af388f70d6043a60e1122e3471f0dd454bc7ae72b678e197ac41c20b47b8db140c1d283fad4e3904584fc977c6b84ca1038db06d8618706b71e4069a83a3525dbc62071220d5917a4a33afad4df02f6b3a526ed156e203391382bb9362790a1b93f2b8c26508c53e6b6483ea25e17237f1be8d4838a5eb1120d4a1462324608db14a6b641108e3d174358b9d22a90dc5d87ac578abc475f83e0d60e8c9f96e222e844222466418f898d1ee31f470e92ef81675931c6d8cd51c78da0c489e62efbdac4171dd5a9a74033e21d58c2244e66b2b4efb71196a6da1059bac2e873d36a8da189cf4b46ec8546d0db44ef9205910b861b627d11766ee0cd27e63df1c865f18f87042334fa18386d236510722ecc1cdc478f3d2ebaa38f43abc34bbf07f30736d1b88c8c22d866035e99759552f4bd68bb1b2a7ca64c3821be131c466c76265131e3ba20b3761b55b50c561b636a0b9836c4f7b2c498e37c0e0b231e88c881c108c46f91c5265131c382b0b786bdae6424dd12533acc1cb8d1c7bd121ba9a81070761e3c20b45497ae6e62335bd5d4de88b67107082d1ee36c1be8890bff2274fc93809ba8c1454a7d071eb521058db112c4c71058891e169a84f0ad9de885eb460a2a496c1be1c8091638af6b7c097bd40ea3e50d9dc06b820bb04239297a1d17c8a78d47c783107083697a49125aa25870420e39bad104866604722ca912220e7c88b10b641ce792ae31150b2a7a3cc6abbc89616907555e447c23f0706634f2262fa65c99448e79091f03aa9cf1b63d6841620e1b6087618aa062638d496544ca
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [78,245,137,23,346,302,20,229,84,198,153,154,0,348],0x96ff63fffd7bfdd7fff06ff6cdffc5bfdb7ffb2fff76ffed9fffd77fb97ff68dfefbffda37ff5eff60ffedc),(pack [236,23,346,302,20,229,84,198,153,154,0,348],0x96ff63dffd7bfdd7fff26ff6cdfec1bff87ffbaeff76dffd9fffe37fbc7ff68dfecbffd837ff56ff60ffed0),(pack [97,229,84,198,153,154,0,348],0x6ff60dffd7bfd837fb06ff68dfec1bfd8bffb4eff74dfec9fffc37fb86ff68dfecbbfd837fb76ff61dfec0),(pack [96,198,153,154,0,348],0x6ff60dfed5bfd837fb06ff68dfec1bfd977fb16ff74dfec9ffdc37fb06ff68dffc3bfd837fb0eff60dfec0),(pack [156,198,153,154,0,348],0x6ff60dffd5bfd837fb06ff78dfec1bfd837fb06ff74dfec9ffdc37fb06ff69dffc7bfd837fb06ff60dfec0),(pack [192,198,153,154,0,348],0x6ff60dfed5bfd837fb46ff68dfecdbfd837fb86ff76dfed9ffdc37fb16ff69dffc3bfd837fb07ff60dfec0)] ++ s2.drop 7
  let c3 : ℕ := 0x4debda99aec8fb99b1996f045b7a3c2f292e477136a780416a2b1052e40eb274abaacce841432c0f0882cb8507f9a42eb0c30c8f0ff51f5914c663b997a06ad0dc33a1a00cc8f473aea8ac40e9dca4bdcbdc187364de8f39e114780ccdccd0de5c743792508f81d80ff07ece4e1ce0ff07ed0de9ba375ac5cb8e7121ac0d58e2ef1b22c071539a61423b928040ef1b196186045ada82f427398c41e17a2a780e6c86f19607e1ba0c476ed1c4e0fe75d6512cb4c3045b78d9cda3b70b87870b9cebcc896d6b7508b71cea4111908b03562ee11606ac20b0e29161e36736655a13c8ef72f4debdad104dc126b2ddcf0d1c53b78884414e2f3c322f564ede96f4989e1465ff59f46fc6b0f328dfa1f8bfe45b1ac084460cf211918750e947491732c196c07171ab074964e283b982bb46461ce0e9074537ab3e0e90744bfec7957a9190e4e1894e6074cb5ede963ba8c899a31f9929238f56dfd42e8c7c63a1d283f873858322798eb6f4b732141e40d9548a1d15a21ea43827bd38a37f0380b7643f0c714561c2378c71499a28c7910a3099af7133013354567b824713356ae20a3a50bdc358dc11aa9c98620221a3d9dbdee29f5582b23cc4e64e1dc28acc943b44f107e2bbaf7163118ad9ae75e259a8c8c954ac294bdb891c283315989cf0c28c30912ce6e4e467230e08f5286f191b700c281d2645d77d8ee464266a8ac7c27961da3db8c50b8c31c5cf06cb5df851a381c6cb3e315b189b7a717191a1bd0ea5ff110c800e2835557a882a8ea48e71b2cf8c56c986478f2964ef085b32789e16b8c3c1b1e269ef214db2cb90ba1d423e1238b681c5a4bbd5039c7044d5119039c8750fd968838a6ed0fd873a6401c5799233896e35817307ecdff33c4d19c5d3c43589930f38c245d82f4233939a63a1bc11908b01c5623915485c47c4f01c502e82118ddacf939a75d2e60d5899ab3e4f10d596cd34f992a7886b846a50c116e8f0b6643f268d65a6da2c7c6f993949745f26f4e2e1a8232074935471718f971ce24b0b0fc26a439c5df437976c41420722da734e24b2e5a82816120f215a008463769e158f2374416a3222d86bd5d933998ed26a4066fd4542cf863c6f122d8d5838af324d51ce9e04a053a4a2f88b620b4d19d2517cdd06d42c18e4cb8c
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x12ba34139a33fa41472dc389cd3a31cdc6b0f673ae8f397184b7595881d39b0d87929cdd39b36e9a92dd89d82571ac2742120b407132e32e9f49da42ac608ef06242c389879572f4391dc87051db5c60792e809e23a3488d12285b862b88d7185355171374865065634b3b9c3821125b41959d4f7121931389d3226831472c76c73d38ba7ccb84b1e1ac31986189f3342185112c87e2e13c863ae23711a22a0b84f0b5832c206d035c4d50d60e8ca152c82341410e261b613299187604572cb98cd0622d037aa12109030a2c203770909a426f568133a42c0c18c29090504424a0c5092831242a6342e63b92e306f83785c512d963075f3aeb3571382d4b9c33df13428f1ed24585ec2e67836268d00bac1be0de1c90c8f4cb0b98ee51c0aef26e5354b0842c476960cf213386240cc906244a1baeba87176f347c51c934cafa57910e0f311c923d8658b0650cad51e00da864617090e172f4851ea44aeb54b97996ae80b765b3389abbc7120e28c18b44796799b8991a87a91d10ea07444f39a6095d63cb8c4722390cc03ce9a65d01c4c3a85974d31bccdb4444525c8eeda82f4311dbb4dda19636a2e5f0834380be8dd61ad0d42ba85f10642da18ac640dea0cfa73863aa0c5061078618f0e0fda6ea3966d757510ad346b4036d3279434c8a12c336e8ff47c45e8829e8e1fe24a2831e8e36524a1d74928a0ca3f9bac922bac83e1d759b6494105082840ef4724a28309c0c8a47d2734e7445858c067d91447717d0be1346b6036d51f20f8a418323c843fc7375d641f1e8e8fa4deac60414f47647a8308eea0c0bb0c1932e2fa17c16d859a4482c7a64991446b22b12dd6369bda5f11dd9d475d2db287c60c5c2785c70238a796520a6f44ba2581ee0be0f2c1bb9a62dcd37a25850fc8068f838e33909604ac9bd28ccd3e38a1ad0d436f4b8430c8e286be3b446b22b32294303b64dec804a268fa42c07443a24583773709e36e265a8233a1990902ee41c20c8f1b99e22a098e6245a81cdc6409cd30c2c108b6a051ab318c33e2403a59861bd574044b116c8b732098d5ccd7186d54c63c1833f5d4b979d760c819f99d3c2d60d0dc713625964ef040bb277132eb0541c91f312b1c00f0dcbc9469e3b978709b58627105881d39a3584f03daa0f88ae
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_9 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [255,210,230,274,324,24,248,156,154,0,348],0x7ff60dffd5bffb77fb5fff7cdffc3bfdd37ff36ff65dfecbffdb37fb2fff65dfec7bfd937fb06ff60dfec0),(pack [42,248,156,154,0,348],0x7ff60dffd1bfd837fb46ff78dfec1bfd837fb86ff64dfecbffd837fb06ff6cdffc7bfd937fb06ff72dfec0),(pack [96,248,156,154,0,348],0x7ff60dffd1bfd837fb06ff78dfec1bfd937fb16ff65dfecbffd837fb06ff60dfec7bfd937fb47ff70dfec0),(pack [264,156,154,0,348],0x6ff60dffd5bfd837fb06ff79dfec1bfd877fb06ff64dfecbffd837fb06ff60dfec7bfd837fb06ff60dfec0),(pack [268,156,154,0,348],0x6ff60dffd1bfd837fb07ff79dfec1bfd9b7fb07ff64dfecbffd877fb06ff60dfec7bfd837fb16ff60dfec0),(pack [288,156,154,0,348],0x6ff60dffd1bfd837fb17ff79dfec1bfd837fb06ff64dfecbffd837fb06ff60dfec7bfd837fb06ff71dfec0),(pack [192,154,0,348],0x6ff60dfed1bfd837fb46ff68dfec5bfd837fb06ff66dfed3ffd837fb16ff61dfec3bfd837fb07ff60dfec0),(pack [195,154,0,348],0x6ff60dfed1bfd837fb06ff68dffc1bfd837fb16ff64dfed3ffd837fb06ff60dfec3bfd837fb46ff60dfec0),(pack [198,154,0,348],0x6ff60dfed1bfd837fb06ff68dfec1bfd837fb96ff74dfed3ffd837fb06ff68dfec3bfd837fb06ff60dfec0),(pack [156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd837fb06ff60dfec5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [103,117,136,84,288,229,60,198,134,156,0,348],0x86ff61dffc1fff837fb17ff70dfec1bfd9b7fb87ff76ffecdfffcbfff57ff7fdfec5fff837fbcfff70fffe8),(pack [137,84,288,229,60,198,134,156,0,348],0x86ff61fffc1ffd837ff17ff70dfec1bfdcb7fb06ff6cdfec5fffd3ffb47ff6adfec5bfd837fb4fff70dfec0),(pack [153,84,288,229,60,198,134,156,0,348],0x86ff61dffc7ffd837fb17ff70dfec1bfd8b7fb0eff65dfec5ffff37fb4fff6adfec7bfd837fb4fff70dfec0),(pack [249,288,229,60,198,134,156,0,348],0x86ff69dffc1ffd837fb37ff70dfec1bfd8f7fb06ff64dfec5ffdc37fb47ff6adffc5bfd837fb0eff70dfec0),(pack [308,229,60,198,134,156,0,348],0x6ff71dffc1ffd937fb17ff70dfed1bfd837fb06ff64dfec5ffdc37fb47ff6adfec5bfd837fb0eff60dfed0),(pack [255,60,198,134,156,0,348],0x6ff60dffc1bfd837fb16ff70dfec3bfd837fb06ff64dfec5fffc37fb47ff6adfec5bfd837fb06ff60dfec0),(pack [307,60,198,134,156,0,348],0x6ff60dffc1bfd837fb16fff0dfec3bfd837fb06ff64dfec5ffdc37fb47ff6adfec5bfd837fb06ff60dfee0),(pack [229,198,134,156,0,348],0x6ff61dffc1ffd837fb16ff70dfec1bfd837fb06ff64dfec5ffdc37fb47ff68dfec5bfd937fb0eff60dfec0),(pack [255,198,134,156,0,348],0x6ff60dffc1bfd837fb16ff70dfec3bfd837fb06ff64dfec5fffc37fb47ff68dfec5bfd937fb06ff60dfec0),(pack [210,134,156,0,348],0x6ff60dffc1bfd877fb17ff70dfec1bfd837ff06ff65dfec5ffdc37fb47ff60dfec5bfd877fb06ff60dfec0),(pack [270,134,156,0,348],0x6ff60dffe1bfd837fb16ff70dfec1bfda77ff16ff64dfec5ffdcb7fb47ff60dfec5bfd837fb46ff60dfec0),(pack [198,156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd877fb46ff68dfec5bfd837fb06ff60dfec0),(pack [214,156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837ff06ff64dfec5ffd877fb46ff64dfed5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [212,136,23,232,138,264,156,154,0,348],0x6ff74dffd5bfdf77fb56ff7bdfec1bfd877fb77ff7ddffcbffda77ff56ff71dfed7bfd937ff56ff60dffc0),(pack [192,23,232,138,264,156,154,0,348],0x6ff64dffd5bfde37fb46ff79dfec5bfd977fb67ff66dfecbffd937ff16ff71dffd7bfd837ff47ff60dfec0),(pack [198,264,156,154,0,348],0x6ff60dffd5bfd837fb06ff79dfec9bfd877fb06ff74dfecbffdc37fb06ff68dfec7bfd837fb46ff60dfec0)] ++ s0.drop 4
  let c1 : ℕ := 0x44b4cf1e173201832eb212031018336b919d32022da73667830636b948971437839312ddbd4c692d02738ee4f0d1884182bc0cc3c481a008c845b18331986fd5f4aea37aa6dc3100e29cde678dea8e5ad4263445b1700708de22d222d989033f07cc4831963811da5833c860d274b6f547057589cd7a3a3388b046b18636a9e8e73a8e08c19e888f06f5470539abac86e2e30eba71085c29053e6b5079898620f94be0cfdccd4181e40cfb6a63817336479dc8b8487e18328210fd33c785c24063933c6f541806383060dfad413e62f80e2c3710fc2f678331963811da5833c8612506259719c20c57406e0170a0c49a3597626a0d5755439319565c7464545276e807736f5264589c2bc8312bb106cbac5c60af02def040d4067ebc8836991c7c4e2e7ac26e8de1e1a3b633857d20c4f006e00b486b067016247c4b002ea0d4070433edc02c057d15e258d85326442de9a3b9dae3264616f4d1b708658bac16915f1b80a158312cb8ce11c54f1bc22bc8dc28655cbd758b761da0fb99d43588e01602bc8f811e71bc6ba41fa9b73dc433e2e4b9a10d63e29cd2dc8739376836af247c4e1a31e39bc3287b43ca6325cbdb802d28f8b6b0b00aec4e85748bab5e25c60b48af873a0cf9d2e38a9e310d5cbe93a42f7134d483c870d22c1d24b6c1e199d16008f4f1b30a37a98f087e504473ae628726ea0c3060c7010df933460c32c4ded7926a430c1832822e763eaa558a0d4cb73b1ed0f7a6dd60466dd208eba30c18337aaeaa2e60e2abe1738f32266a68d60cf2184920f131e2e617d5cbd6309a3338263c5cc2fa5040fba6a51f08e0add8dae2e70c4b1961245af2bc8c35894aed41bcc8c8d6f2523d06f93465a337d217c3109a30c486fce02af339986fc6b09d058c2654ce0b8c43f0d706861e457ab6d132aa0858d9b6a3806d70b7a6f4b8499a583170a6584c910688453a09f359715e1e085b30d7b1282be1ad17505bd738b8c4e8067d5d989a1da424935a47a8e03226e7532839d1c5d41015f8e5a64c8b62e636a058cda445b57631282c06d458d8c3435019f99fcc8e124b2eba0278ce96b66661cce8ee6dea1ac083442267032708456cc90670823ea3e29cd4390d611a173b7136269bf8c4e369266a63c5c299d2cb8b18580a3e4180e29201
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [36,226,115,160,198,138,195,154,0,348],0x6ff60dfed1bfd8b7fb06ff78dffc5bfd937fb76fff4dfefbffd93fff36ff6ddfef7bfd837fb46ff60dfed0),(pack [46,226,115,160,198,138,195,154,0,348],0x16ff60dfed1bfd8b7ff06ff78dffc5bfd937fb36fff4dfefbffd937ff16fff9dfef7bfd837fb47ff68dfed0),(pack [136,160,198,138,195,154,0,348],0x6ff60dfed1bfd837fb06ff78dffc5bfd837fb16fff5dfef3ffda77ff5fff68dfef7ffd837fb46ff60dfec0),(pack [172,198,138,195,154,0,348],0x16ff60dfed1bfd837fb06ff78dffc1bfd837fb16ff74dffdbffd937ff06ff68dfee7bfd837fb46ff60dfec0),(pack [188,198,138,195,154,0,348],0x6ff60dfed1bfd837fb16ff78dffc1bfd837fb36ff75dffd3ffd837ff06ff68dfee7bfd837fb46ff60dfec0),(pack [210,138,195,154,0,348],0x6ff60dfed1bfd837fb06ff78dffc1bfd837ff16ff64dfed3ffd837ff06ff64dfee3bfd837fb46ff60dfec0),(pack [141,195,154,0,348],0x6ff60dfed1bfd837fb06ff6adffc1bfd837fb16ff64dfed3ffdc37fb06ff60dfec3bfd837fb46ff60dfec0)] ++ s1.drop 7
  let c2 : ℕ := 0x6d4273863c19f4e752ad912e1c43957908c8c89502ccf16a8dda4e68d5917c4a170837f16ecb668490ed073d0cc2e63d1e3e30b685b4249bd10b68492428b983b43aedcbd6ecb665044189bccb010fc273de8f7398e2a1bd6ec45b0fca7e6e5e87016a3840578c698e03c193761f94c93c36bc8af459f57d1608b06afa2c1093a2074f9c1890e0b06247d7d15e86d843a866c5f05e86ed2dd8b915f45822d98e98b4423211616ec4580e2bc2c62019bb999c9c91ec668312bd0b215f4634a786e784f350adcbd6ecb665822bd2be8aec22db76a16c5a018557d15e988c377116d6ed5f4582172091e8706d42c1ae811c0129add875136e71327ccc295e4c48067dbd5740849094c75136e7135d005f55e471337993a15e8c4c0ea2e803eac4c4c8112d0641d223c06de36ba4eae28750257b99a8fc5063a448d28fc5063a45288876640c8948d2d4d0783a8c4c1bfee811c57841d403c29dc8f8c18a125062798cc82eab0705bb23404a63a81d218e165ccb0106acb93e68964e8379a64419f50ad1ecec10626462cb965cb6031442e160c2d24e847061b8903841b345e8f1c19900b4a1714827843c2c5a457c454c20c8f4dc046705e55d8dc26f51862170daa31241916a08a84c93702e5e42f6e04c6a678dea6f518621710646d517093a10dc786ad41ba89cd0cfcd496a0dc05765cbc86af217a3ccf1bd4f4785c312c38a1c24f9ccf1bd4f4785c319833219c0cda6a08b69cd6e106f9b809bd63311e931817245426482ea41a41c96d4e92a1a841cc8085cc530cda6b4e209940bcc722106dea22886a23ba4e05751c48b6ca415a81851e62dea3882d4264149d6271862170a415842642e5e7498e5a8213241764c66260522a1a3a48a30834a2f42e9d26e67067506240e97cf4783e3cc8506903270238c45ab513b9481048f06b10698914825b67a39cdc3aa9cd4e6916ee6e3929023cb85f07498f52904ee44b47a396da6797371c947a848f4be425265d094b180cfc72cc4220d50d28bc5f42f85029d250baa1a517c72de88749481d2f9e8f07c7990a0d2064e047188b56a2772902091e0d789362711ae170a41790989141133c6f51cdd75907c7a3ae293e6f473a498620f8a411058828ebb064798ad4139a45bb999dc88f4858afa16411c8358
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [36,264,93,24,138,141,198,154,0,348],0x6ff60dfed5bfd837fb06fff8dfec9bfd837fb96ff74dfed3ffd8b7ff26ff69dffe7bfd937fb06ff60dfec0),(pack [117,24,138,141,198,154,0,348],0x6ff60dfed1bfd837fb06fff8dfec1bfd877fb9eff74dfed3ffd8b7ff06ff69ffff7bfd837fb07ff60dfec0),(pack [36,138,141,198,154,0,348],0x6ff60dfed1bfd837fb06ffe8dfec1bfd837fb96ff74dfed3ffd8b7ff26ff69dffc7bfd837fb06ff70dfec0),(pack [60,138,141,198,154,0,348],0x6ff60dfed1bfd837fb06ffe9dfec1bfd837fb96ff74dfed3ffd8b7ff06ff69dffc7bfd837fb07ff70dfec0)] ++ s2.drop 8
  let c3 : ℕ := 0x8402c18dfe35685c1cdc3a8da94e68be83a4b402e40d5a67873a6f52c6ee6edc263ba42697d0a48e5b13b12708c22b41a1bac72438a074438a7120e28c7037eb1b3b1989e1be83036aa0caba931aa55a7398eb4826eb476e1990905a84cb0b847174d54c69e4b1c0b97d7d2ba932c4671c5c3a49aa23237a0e8c448786ac110e42ea9b01e159b0b60644b2acbb8738798ccf23dcb065063cc66e91f15b028216a08380e286fd8eedea786ac110e487219631d492232c0e8a1cabc8f0d58221f9e5cf0d58221c8c30896797066433887230c28159129cd1ab2208948f4718e2d9a170e1c2e118a16a825812b31a4ce04355d62e728f8b542e13872678b5431418906b85c26da2c50c30dfa90b8d5899adc73a651f8b2642e37727d8e7b33c5a83cc9c4135e5d62e72934b5448d18a1c385c258a1861b692172668d7099a3dc3c32c506b8a194fb3798e205c26da14009b87461ab3df5bcd476a54d7d1758c72ba026a560899259706a1e64b2e1223d228ed4a950c99c23b6c690d4067de646345972865e64e200cf8b82380c77711867085c5c238851da952bac9af2e718c70b830c1861380b8a9023d2238419fb9b9b9e3b6e340e28708f2a9ce71a3880ec70dc63a99c072ae1c1db096175861885c2d50c6861885c4cf071cb50799388175862430c42e267838e5a83cc9c40bac312318e952cab44a4370c4861843f0d58c4835c2e136d0f5235c5a237e89b88bd3a6374e0f239141cad444684cd2d1b23d08a9e125d0d716a27504fb1d3048c73d86c1e48f12f7d12258208c82437235822678b608482eb0ebea1531a5d008b0e262321dce6346345970cb143275f50a91908b6b607062eb26bcb9c44a2221104b546f52cfa39635c1202d51c38dc25bb278965c38e99e0bf58e4f4b3a5ad9165cc724e6aeb16cc9cd5aa5d0619108c66ab30d6a0b404fb3870480b766f52d826793203b0116e6e8b601ab47c46acdc259f2c7940a1ad0e11d2d6629ce2ee1d8c96e9c02209772396cfb4780e7b1303a422d8b9033e46422dac11c384355c50e09c38bac86c23e9ed6e208401981bd50bc7acb841efb3484542d0173908c6ed388292e3825a0420160c31eafa36a2e76e0c31a4dd12346345a84231c40dda5d643710e47376d7d30292e6343124cf2100c89
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0xdd8d6037caf223b87968f91c4378cc5c38ab2a790cc9161017537591ddc4c1bb782cc9219889842e3c6d392b9c3120b11b5d3604d1b75b11d5de5d62261674670901476d380195228b7095e03102da11ed0b89c930122608fcc495a00be0b44dc2786b11caf499017546fc3562ea5784ce1680b082d316985f04814e49b685cc4561b40d0d3bef062d115e85a84562d107151301c243711edb841c55a02c6062134e4ef8c326488628492bb0b1931e4574c913be8ae9a726a860c2f8a3f92dabc51c346820d03573245798be1e0d0b283536b9e6457a58436b938032f6e027718e44dda4e92d9ee257a58436b91a0f068e00da0bfcf6d31c22b8c710dc7834700ee42335a8278e120e26107082d154c8c3a6b8992346241ae3801becb8c3260e791a839e7b6993073c760c480d7242e3a45bb626942b36e9912855ee2f579a62dd87683a471317c90fc467439268d0e4b1898f21ca14d06a4d506fd6342ea2d02ca963470d0e02ca95d4aea17d20c15d42f858c164c33e1e46d206ed5e05b417b0be85f02f69900e9099b89083e41c1bd4b8c2da41f135466031c2770eb90600f2cc9238334e6e119c2eab33c7990c1a644b529a63139e643060f337a899a9a3aef21618f06fd0f2cd317183ca8483801b5934c11b8fc076c1d86d34d3145666031c38021986382d1867d5f172f0f29335ba8db05840bd95f0dc415e0d61b602c458436b18964cd0df8be9c00de838bdd55e9732c70022b9c64e26baa8d616104cdb978b9a6447178304181c006d52c66240dfa19f1730b495f0dc05844cb1b81733baab71238a1e683e1980c98f31700476a3805ee3012cb85f42f86ed52f989c456783376abe95e44c9b1388ad31e5b017206ad3206e8119060c2fa17b2821630da90ce074863c1c56e82d006acdd02e41c503a4b405044c812129031ab0c19912c772ee0d593c51cb9903d2237d482841b36211819f45e86ecdfaa0879c4c8072b482b9d28213c4995106ac6d6f2f066fdac657463b11b7ade56a31ed1d1e2428f98935780c185f42f65042c61b802fa0e93c04b90b401ab51f8b9147e2e420c9e02a08990115a6789cd595911035a1a844b189148273a6f52c6dba05c86f531dd2131cb847b7a8494c8963bcd6c3764580cfa82132508fc49c20e397482
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_10 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [103,117,136,84,288,229,60,198,134,156,0,348],0x86ff61dffc1fff837fb17ff70dfec1bfd9b7fb87ff76ffecdfffcbfff57ff7fdfec5fff837fbcfff70fffe8),(pack [137,84,288,229,60,198,134,156,0,348],0x86ff61fffc1ffd837ff17ff70dfec1bfdcb7fb06ff6cdfec5fffd3ffb47ff6adfec5bfd837fb4fff70dfec0),(pack [153,84,288,229,60,198,134,156,0,348],0x86ff61dffc7ffd837fb17ff70dfec1bfd8b7fb0eff65dfec5ffff37fb4fff6adfec7bfd837fb4fff70dfec0),(pack [249,288,229,60,198,134,156,0,348],0x86ff69dffc1ffd837fb37ff70dfec1bfd8f7fb06ff64dfec5ffdc37fb47ff6adffc5bfd837fb0eff70dfec0),(pack [308,229,60,198,134,156,0,348],0x6ff71dffc1ffd937fb17ff70dfed1bfd837fb06ff64dfec5ffdc37fb47ff6adfec5bfd837fb0eff60dfed0),(pack [255,60,198,134,156,0,348],0x6ff60dffc1bfd837fb16ff70dfec3bfd837fb06ff64dfec5fffc37fb47ff6adfec5bfd837fb06ff60dfec0),(pack [307,60,198,134,156,0,348],0x6ff60dffc1bfd837fb16fff0dfec3bfd837fb06ff64dfec5ffdc37fb47ff6adfec5bfd837fb06ff60dfee0),(pack [229,198,134,156,0,348],0x6ff61dffc1ffd837fb16ff70dfec1bfd837fb06ff64dfec5ffdc37fb47ff68dfec5bfd937fb0eff60dfec0),(pack [255,198,134,156,0,348],0x6ff60dffc1bfd837fb16ff70dfec3bfd837fb06ff64dfec5fffc37fb47ff68dfec5bfd937fb06ff60dfec0),(pack [210,134,156,0,348],0x6ff60dffc1bfd877fb17ff70dfec1bfd837ff06ff65dfec5ffdc37fb47ff60dfec5bfd877fb06ff60dfec0),(pack [270,134,156,0,348],0x6ff60dffe1bfd837fb16ff70dfec1bfda77ff16ff64dfec5ffdcb7fb47ff60dfec5bfd837fb46ff60dfec0),(pack [198,156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837fb06ff64dfec5ffd877fb46ff68dfec5bfd837fb06ff60dfec0),(pack [214,156,0,348],0x6ff60dffc1bfd837fb06ff70dfec1bfd837ff06ff64dfec5ffd877fb46ff64dfed5bfd837fb06ff60dfec0),(pack [160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd837fb06ff60dfed1bfd837fb06ff60dfec0),(pack [172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [118,210,195,115,169,84,138,153,136,172,0,348],0x16ff60dfec7ffd837fb0eff79dffe7ffd837ff1fff6edfffdffda77fb87fffddfee3bfdef7fb66ff61dfec0),(pack [210,115,169,84,138,153,136,172,0,348],0x16ff60dfec7bfd837fb0eff69dfec7bfd837fb9fff6edfffdffda77fb86fff9dfec3bfde77fb46ff61dfec0),(pack [135,169,84,138,153,136,172,0,348],0x16ff60dfec5bfd837fb46ff60dfec1bfd837fb1fff6cdffddfffa77fbaefffcdfec1bfd837fb46ff60dfec0),(pack [179,84,138,153,136,172,0,348],0x16ff60dfec5bfd837ff06ff60dfec1bfd837fb1fff64fffddffda77fb86ff7affec1bfd837fb46ff60dfec0),(pack [99,138,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60ffec1bfd83fff0eff66dffddffda77fb86ff70dffc1bfdd37fb06ff60dfec0),(pack [169,138,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60dfec1bfd837fb0eff6cdffddffda77fb86fff8dffc1bfd837fb06ff60dfec0),(pack [194,153,136,172,0,348],0x16ff60dfec5bfd837fb86ff70dfec1bfd837fb0eff64dffd5ffdc77fb87ff72dfec5bfd837fb16ff60dfec0),(pack [198,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60dfec1bfd837fb4eff64dffd5ffdc77fb86ff78dfec1ffd837fb06ff60dfec0),(pack [155,136,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd7ffdc77fb26ff70dfec1bfd837fb06ff60dfec0),(pack [157,136,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffdfffd877fb0eff70dfec1bfd837fb06ff60dfec0),(pack [138,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffddffd977fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [96,136,270,212,103,188,210,134,156,0,348],0x6ff71fffe1bfdd77fb17ff70dffd7bfdeb7ff16ff77ffec7ffdcb7fb5fff74fffd5bfdd77ff47ff60dfed4),(pack [302,103,188,210,134,156,0,348],0x6ff62dffc1bfd877fb17ff70ffed3bfd937ff16ff65dfec5ffdc37fb47ff64ffed5ffd877fb06ff60dfec0)] ++ s0.drop 10
  let c1 : ℕ := 0x1833cc83f686242e0e896ec79683f3305eae3a28662189130f6d1da38991308620f2c711634f6daf4168abbc5a257838995e41e5afc52018c8f6d6f50ed1c4c47b42e1dcc7694ad7ab87fa19870142511a639733c23b9144af42ea6e13c186b8f060fd87053921c18e5a1605c08983788714af42d478311fa12c47b83f18505d41c50e11cf5e0c8985bb36d08ef4ad380dcbc5c8b1b23d32d43ca9f942e38995e46f10e2b6b9b842d46d531988ee4570e0070037edc24d191e913148063211f838447b380911038447e1868709e969970f291ed3e647b2c80c308ee4570e02c683cadea44c11ede1a1bf9a911f8e02c78633470574147c3321bc438adae6e10b526484351ed1205e961e571324188eec4b48d23c2ba48621ac2eb085eb6a4780f70ce03584313c85b543586ea2e810b847b4311a01c4cc6617b0baaeaaf1b59d277e8f93742d30e9076cf1b4f98bda9044774313c1a6a534e42c57a0c70f474ef89666489c97c989617582596d74c8113047a0f291503841c5866314037c1bb98db6b93cc9e6103a2603cc4e02349206e66b3d64527349026018660798efe63450a9c48380dea6451d756caf1e9a72da96d4a095d60f28ce0bb299e226311cf81af009f66dcf8159ea994fa17379a70f2a9787ce9b71f4046e86e7132352e5eb1a22aae3142a3ce7c9199046ea6548b08dc4685136751ea68ee23311bd275465070a3c4d8922c9065d01a00de2af06f54331130723b052c695e45a642e15d883059f2c7906035641b0b090605768380cf8598db0c4f58b8bf4eb87104d35cc68f93241830c31b54f3223f3899b5447741e37590607000e2a68f1228980df06b4db21a822106bd8c89a3240867c88560a5792c6888a701b052ba9346b1a2241c05b549bbb9db691318310642a1708d24818e010adb489a3391a2610dc4774e80fc04ba3b41d113cc3fc7b81da07f9bd4f8165aac6d39a7046d21c11346f353ae22606181bb1884711c4d34e23d070837cdaa6f52c68b444770f2bdf47043f05329466ea82926750a7d1f4b52103a1b9c4c3f03d78a4cf5e1e5277a7407503a24832e82644f7d2da0b0237e6da71906f837775578dace93bf0662288af9efaf1b36d4d3a64899542e11a49029a31602bc113086e3d78a4ee873256fed7a1c64310
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [141,65,136,134,118,160,0,348],0x6ff60dfec1bfd837fb16ffe0dffe1bff83ffb06ffe4dfed5ffdcbfff0ffff0dfed1bfd8b7fb06ff70dfec0),(pack [153,65,136,134,118,160,0,348],0x6ff60dfec5bfd837fb16ffe0dffe1bfd83ffb07ff65dfed5fffcb7ff8fff70dfed1bfd8b7fb06ff70dfec0),(pack [155,136,134,118,160,0,348],0x6ff60dfec1bfd837fb16ff60dffe1bfd837fb16ff74dfed5ffdcb7ff2fff70dfef1bff8b7fb06ff70dfec0),(pack [138,118,160,0,348],0x6ff60dfec1bfd837fb06ff60dffe1bfd837fb06ff64dfed5ffd877ff16ff64dfed1bfd8b7fb06ff60dfec0),(pack [194,118,160,0,348],0x6ff60dfec1bfd837fbc6ff60dffe1bfd837fb06ff64dfed5ffdc77ff06ff62dfed1bfd8b7fb56ff60dfec0),(pack [122,160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837ff06ff64dfed5fff837fb46ff60dffd1bfda37fb06ff60dfec0),(pack [134,160,0,348],0x6ff60dfec1bfd837fb16ff60dfec1bfd837fb06ff64dfed5ffd837ff46ff60dfed1bfd837fb06ff60dfec0),(pack [138,160,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfed5ffd877ff56ff60dfed1bfd837fb06ff60dfec0)] ++ s1.drop 6
  let c2 : ℕ := 0x2479c4891e88226b05bdb498981602dda0c506726393582f21755784d310e08889902dd917c4a76e10c2907858c1852bc0dd81e85780c188c8da86d2180b120af018537683cf5da4442251edab7645f129d6c906766bac6ebc8b0b585b709c18dda45b879539c7365a22c5116e8820f2ac6e0e0a195793c196c84cd50ccc89635070704b75c3cf07c9922eb07483b45aa5cbe3fa65a57517f9bb4da899e51ec60c76f5b211dd68831f18e976cbb75d94388c7c63a5db0df11511045ef378976c8a87124441c3491e48f4413db446eb76263e262bb50628e01969e1b34c6d59bba16c8704444c907694870ce3c7dbd43066e131ddb50b546f52d1117c30a0f437683ce9aa4d1bc183c230a8ed42d88ef4970f3a1c0dfa1e864606bd60872758a37d899ab140f437696a858c6d43c18e4edda17c0c28942cd87abc1c0b006da25992915e82ea634867cddcdb026b2700b8a6fd0cfb1a56281e825222f91288822f7176abd06646f3392079c79571357e1bcccb2a581939eae30617d164120d5e86f332ca1250622f9170963c9b916920e1b8031c7000e79e4248d39522a1e1a4a2790b7d8e4a9bd42e4289c0039e790a1f839c9cd57610d535189098d0c720fd06645e2de8f4aa41251c28ae66a413d2a391c20b7abaa9e95482c9d3892da8e9a48a6e23214ee61bf0bcb2318ccc4b6d60be90b0daa26688346b172f43727ce69857c0ce0b48e021750f31bac588c4bb045cbd6d448a240b6c1bd107e30a428898c61410588dc4689d06f41d74724e269a40f2945736285122f04d63691059206eaa73a64edd547515f8395082cc503f027e2de2691362713163237edc09a7323242a75d279b800bb4711246a291130da6a56c6e931b1bf3888baa6708628654259b5cf0d4e4a2593931c34315ced8969a86e13710902c564e68738e1af0b6fb1c9932644438b873839c1ce24522913551ba21906a02e416f22216005781a84199b4d89a1ce7820bccdacc66b9d910712098d78026a061a1c239d12049021c54e49204888e1c0e722a063d0966e00c710c43904521d35bed0a245242891490961c83801e008bcaefa6f4e408d40e7273433898d2bc06718969bd246a2926409a86fb3c2c63c5b22ed2c1a0c42f80d68bea90a3b48e206b45f42f87a58799bd5485
  have e2 : run 512 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 512 c2 s1 h1)
  let s3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [226,210,78,116,192,24,157,134,160,0,348],0x6ff60dfec5bfdcf7fb56ff64dffd1bfda37ff66ff75dfed5ffddb7ffeeff67dfed9bfd877ff5fff64dfec0),(pack [84,116,192,24,157,134,160,0,348],0x6ff60dfec1bfdc37fb56ff64dffd5bfd837ff06ff74dfed5ffdd37ff4eff75dfeddbfd877ff57ff60dffc0),(pack [248,24,157,134,160,0,348],0x6ff60dfec1bfdc37fb16ff60dfec1bfd837fb1eff64dfed5ffd937ff4eff60dfed9bfd837fb06ff61dfec0),(pack [59,157,134,160,0,348],0x6ff60dfec1bfd837fb16ffe0dfec1bfd837fb06ff64dfed5ffd937ff4eff60dfed1bfd837fb06ff70dfec0),(pack [192,134,160,0,348],0x6ff60dfec1bfd837fb56ff64dfec1bfd837fb06ff74dfef5ffd937ff4eff61dfed1bfd837fb07ff60dfec0)] ++ s2.drop 7
  let c3 : ℕ := 0x71042d90e17332ff3768c7cf6d2ff4d32e66e321dc0ed188e45817d418839caf42c82bbce24f0b32d193a37e1ac43821c035646e6d58c35eb66d90d606ad5d41ce0e152010e01ab8dd873a8ee63e0e142588f6da899e268f12caf21882bc90e0f0623bb7e9110b1a0e28baa97cdea655ac68b4caf244a1bc494edaa37641890e0c752d331455e43106d520e08aef062ff2c690e01c5247923d104f6d3b1b26e392daaaed2dda0c534c39eb881e1ab7622d86bebb4f0d70f87f9b50f0d5838afe37cc4ea4111ae16c8704444cf117c4a7aea281588cf0d0f43c203d11be84022f8c9463a2521c9d17c20741e0be98d2aec15f063189c4688339191e0c58041e3db68fe8be253d7515de4648f0c1c0358e322da51e61010a4909b82692eb7612e86bc358590aea0be057c82f0cfbc1a8eec690d59630b684a4103acb13e85b40ff22149488be103abbc3362ea634b13894e2fa41e22f840e3a40cfb1a664173383e41c03d072799e4cf117c4a78dd06c906cb045a20c41e1a1e86ed129c948f21aee263d658a051ae18085f4f211b64cf10788be253bc1a380a1f6e13c18bd620d3939191bb43821bc119267883c18836a03ce9cd2f94c650be7122f93c79e1041a85b31208ee590a4b923d0e0b2b10d1c496ec6022da07a167c70458f2c786145a02d00c28e226ee57a1641bb4c5f6d42c795e8590168066931a1ac0d7b7683d01af58a0be9608b3e8e320bc61a1730d5b6a03342ea1b407a1e0c2f858f16d0e4e4a150ca864e4ae0c7830da0e4a58e5972c1934e1c0228960163cb3e0e121296085801680b102e642f0bab360eb264e50cb2c8c741c039b21293be1c23c2d2fa8f86022599291eda6344574d7963ccb246a0c8c3507365289dcc73ce327060d71eda6341ae3c1a64cb7659f46fd65cb140f4129117c8944412c115e8872444129d4a33265b32bc83ce7140e01ca93504a164641890e03323953c949481e817d2d9a14c9aa233916d0909aa4d542c8c04b6679131346141e864621f93549aa63312456cc723393a1f837670d4d53ce1e44306233a1c910447758d2ba911070d4f0c19ded6c4b42f3c2d31cb448e2274c94070023bad12bb831f18e976d5e49cf58d3c0861231d468b2220c6454593a1d4b8e1c00df419e64e31f18e976c8a898e
  have e3 : run 512 c3 s2 = s3 := by decide +kernel
  have h3 : P s3 := Eq.mp (congrArg P e3) (keep 512 c3 s2 h2)
  let s4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c4 : ℕ := 0x98e323de3c19c8e122f8eba7261620b01b58b1e64c1ca8e4a5f20f5ac650badd72359d2616c87085b41891108829139c4e92f08045f3840ebada82e62c606181c511ba7cdbf8e10657cce1b509df41a1808eba38270816d1b50b08501090e678f0b6e8082dc6549717e9714e26f085d63c2e0c8dda84037693986ff790a724416da85b03841bf88be3123dc4ce10645b03750eb89bb6578e086d0e325b03841bf83824f9b7a0ebab400f3bc6e1069d0901476c91f0b643842da0c48885b51c9c3cb062444128491e8820f58cd9b4c35c18827348b67114c7871565c84818f07a0de2725424a0dce54b04593a635e0d4806ebb6bdb50aef3902651b5133c0e2a1f83a670d6290c7a0c8711393b6a10781d158f2bd038b328786c1f907031c1c12816c1038e6e831183a2c4f786ac1137aaf44d44c831289cd43936a0e5431e4d407a138031c0cca64c86419a22b2bd441643222221f8b6431e0d58e38704b4470006c939a44822421f90e4a055822bb03d045b3a32735c18dda0e112913504a40f411f991819c2d30c40e221d139b87a0e2831c3a69cd98ad1c543916c93505b25823c35becdf647057919b0cd857a21c85d4f0d78007a139a31e3952c1967d32242536a95d470d7833c1935244516a0b41e04c9c83311f4b20aea4381928c7471057a1640e1a30d2e4a1ac3567012ff2131896c660d59c350e22f622da1c439d60a5751c3435870158d37688fcda84d55751bd4dae579318d128cab6d7328838ac4b5780714580af25a2081d39c4775a920d9b5ce1c65122519568884412cad65616618cb1f03fcf352d31c058c6f004ee26358c6af2642b13c8f6f6d106add9c404a7444225110485c18811ed39c4a76280da06b820d8e10835e1075938920f2384af422d873838a4a143816321242d032518ea0c47013895cccc04f324c6c6ec3581ab3868c36e5d06422d873ac14aea4c69631634ddaa4b879d8969970e73c20b1948085b11dd89658c84b2bc08f6da8990081d432a193bfbdb4e7a4a1253a221c38dea6e157698c78966f53759956b1430c07f86ca359706335d9571db250b31440e7366e1073968820b595abc89428824e9a0d83585c51ae2738414bac6ed273a0e08be0e2a7388b68be0e72252644daac4a418848624032d3c196c9322
  have e4 : run 512 c4 s3 = s4 := by decide +kernel
  have h4 : P s4 := Eq.mp (congrArg P e4) (keep 512 c4 s3 h3)
  exact h4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem trace_131390_11 :
    let bit (x : ℕ) := Nat.shiftLeft 1 x
    let plant (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
       if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
       if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
    let exclude (v : ℕ × ℕ × ℕ × ℕ) (i : ℕ) :=
      let raw := (((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
        ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
      raw ^^^ (raw &&& bit i)
    let children (v : ℕ × ℕ × ℕ × ℕ) (fuel choices b : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      Nat.rec (motive := fun _ => ℕ → ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun poss z => if poss=0 then [] else [(v,z)])
        (fun _ rest poss z => if poss=0 then [] else
          let i := Nat.log2 (poss &&& (poss ^^^ (poss-1)))
          let pt := bit i
          (plant v i,(z ||| exclude v i) &&& (Nat.sub (Nat.shiftLeft 1 349) 1)) ::
            rest (poss ^^^ (poss &&& pt)) (z ||| pt))
        fuel choices b
    let step (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) (code : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      match stack with
      | [] => []
      | (v,b)::tail =>
        let a := Nat.mod code 349
        let d := Nat.div code 349
        if 0<d ∧ a+18*d<349 then
          let row := (((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          children v 19 (row ^^^ (row &&& b)) b ++ tail
        else (v,b)::tail
    let run (n code : ℕ) (stack : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :=
      Nat.rec (motive := fun _ => ℕ → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
        (fun _ s => s) (fun _ next c s => next (Nat.shiftRight c 13) (step s (Nat.mod c 8192))) n code stack
    let pack (rs : List ℕ) := rs.foldl plant (0,0,0,0)
    let entry : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [118,210,195,115,169,84,138,153,136,172,0,348],0x16ff60dfec7ffd837fb0eff79dffe7ffd837ff1fff6edfffdffda77fb87fffddfee3bfdef7fb66ff61dfec0),(pack [210,115,169,84,138,153,136,172,0,348],0x16ff60dfec7bfd837fb0eff69dfec7bfd837fb9fff6edfffdffda77fb86fff9dfec3bfde77fb46ff61dfec0),(pack [135,169,84,138,153,136,172,0,348],0x16ff60dfec5bfd837fb46ff60dfec1bfd837fb1fff6cdffddfffa77fbaefffcdfec1bfd837fb46ff60dfec0),(pack [179,84,138,153,136,172,0,348],0x16ff60dfec5bfd837ff06ff60dfec1bfd837fb1fff64fffddffda77fb86ff7affec1bfd837fb46ff60dfec0),(pack [99,138,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60ffec1bfd83fff0eff66dffddffda77fb86ff70dffc1bfdd37fb06ff60dfec0),(pack [169,138,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60dfec1bfd837fb0eff6cdffddffda77fb86fff8dffc1bfd837fb06ff60dfec0),(pack [194,153,136,172,0,348],0x16ff60dfec5bfd837fb86ff70dfec1bfd837fb0eff64dffd5ffdc77fb87ff72dfec5bfd837fb16ff60dfec0),(pack [198,153,136,172,0,348],0x16ff60dfec5bfd837fb06ff60dfec1bfd837fb4eff64dffd5ffdc77fb86ff78dfec1ffd837fb06ff60dfec0),(pack [155,136,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffd7ffdc77fb26ff70dfec1bfd837fb06ff60dfec0),(pack [157,136,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffdfffd877fb0eff70dfec1bfd837fb06ff60dfec0),(pack [138,172,0,348],0x16ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dffddffd977fb06ff60dfec1bfd837fb06ff60dfec0),(pack [176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff65dffd5ffd837fb06ff60dfec1bfd837fb06ff60dfed0)]
    let finish : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := []
    ∀ P : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → Prop,
      P entry →
      (∀ n c s, P s → P (run n c s)) →
      P finish := by
  intro bit plant exclude children step run pack entry finish P root keep
  let s0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := entry
  have h0 : P s0 := root
  let s1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := [(pack [212,252,118,210,169,153,138,176,0,348],0x6ff70dfec5ffd877fb8effe9dfff9bfdcb7ffe7ff6ddfff5ffda37fb16ff75dfec1bfd9b7fb06ff70dfed0),(pack [268,118,210,169,153,138,176,0,348],0x6ff64dfed5ffd837fb0eff78dffe1bfdc37ff67ff65dfff5ffda77fb06ff75dffc1bfd9b7fb06ff60dffd0),(pack [134,210,169,153,138,176,0,348],0x6ff60dfec5bfd877fb1eff68dfec1bfdc37ff66ff65dfffdffdb37fb4eff79dfec1bfd877fb06ff60dfed0),(pack [230,210,169,153,138,176,0,348],0x6ff60dfecdbfda37fb0eff6cdfec1bfdc37ff66ff65dfff5ffda77ff4fff71dfec1bfd837ff06ff60dfed0),(pack [173,153,138,176,0,348],0x46ff60dfec5bfd837fb06ff60dfec1bfdc37fb26ffe5ffff5ffd837fb06fff0dfec1bfd837fb06ff60dfed0),(pack [155,138,176,0,348],0x6ff60dfec1bfd837fb06ff60dfec1bfdc37fb06ff65dfff7ffd877fb06ff70dfec1bfd837fb06ff60dfed0)]
  let c1 : ℕ := 0x6fb1e0c99a83239ba8ad6895dc59f2c111490902ec22a90dd0a62d92d91351735645525dc00e0031442f2bb94976259cde0c0dd4625d771148df684822a9b88b641832c79b58c490ddc180c041f90f58d116c0b505041d24e7472525238313ecf932e62188e4c9c91069e0c63cb2e4e4882d63c624710189167cb605a83118b9043e0e8969863cb066d41105680df612ea1f934f08c5830c793beb60388d27642706542dc1f692e46a4313d2e0ca85b83e9cd8e269bd392a2f94327634efb275becb082c82d995e85903900c78b20dda22d87148ac7116ed074541075d392ad99b504a73012d4038a6020e2a68d61107e6d4323c3844b34d3ac61c1885c59712048b643144b074c9025b45844c7143221a45f3db51e024331c38416c133838bb751b5932045f2c6163c8ae45446fdbecdc46f408cde10cc17b8a6f4e4adf64d4486a0fcc468331d34e6c72524526f038a5cc39506fdc0064a1c73188eb272a2451204e4c85c2d306a0e2edb0859525d6c10a62d32635350df60cdc89cf52c892d34299b891c76e01c8244e1af0d43224e22dd46fb2635e0074a2d326d8e4ac472d3312cb4c71199c4c703a648a0e9d7e26c547d2d19d64e5448a4e6a1c93507262d9073a67031c4312c18ec6237266ad0131e2c4266c1c21706246ed32d44225cc393180899a8be16217310649aa4c78b10b988324d53c2d234b7aa41a81598a20e70028fcf529e22e63c8506438e2e637f099ab667102cf83d706245592390e04a7595925117c19f45b8be89484948350c64364de80df12743ccf41253acba8fa8700df1c998c630924a0798e4ada63935d55bf849d39326f43ceb666fb1c5c5f41bf4e811dd32e7256e212849421c083127413925f2aed067c748f476e23d1d1104a72f922089425da62fb7a2384c7623b882eba63691071ca837e70d22887008b01b2186a7323854bd6e21d758ecc8fa5e9caa638b06388b7a2384e002f74c91b598969933d1d11099a2289c5038058e57926d837cc478e326d9e8e31057911dc376f0883121c08acb058e0168c37e88118c8c34ebaf08576b14238444878531d96cc71139337d9b58b1e64c31404229bd645ad983a41b2631326091c8be4f0a78061a1bbba98c64364c8f4d408cd6cc1bf10588384141bb98e3ce09941bb
  have e1 : run 512 c1 s0 = s1 := by decide +kernel
  have h1 : P s1 := Eq.mp (congrArg P e1) (keep 512 c1 s0 h0)
  let s2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) := finish
  let c2 : ℕ := 0x59f2c10e469ef5963c0c91a5d53a69cdc902df66e22c5197cf6770e577167c1c0aee22f1154dc4700176117c59017d37d965cdc459f21b89481f93951760e9a1f76281cddb88e0058312051484816fb3710f2a647
  have e2 : run 52 c2 s1 = s2 := by decide +kernel
  have h2 : P s2 := Eq.mp (congrArg P e2) (keep 52 c2 s1 h1)
  exact h2

/-- The physical board with interior residue mask 131390 has no avoiding colouring. -/
theorem board_131390 {w : ℕ → Bool}
    (no3 : ∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hit19 : ∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true)
    (first : w 0=true) (last : w 348=true)
    (support : ∀ x : ℕ, 0<x → x<348 → w x=true → (131390 : ℕ).testBit (x%19)=true) : False := by
  apply certificate_sound no3 hit19 first last 131390 support 0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0 (by decide +kernel)
  intro bit plant exclude children step run P firstState keep
  have stage1 := trace_131390_1 P firstState keep
  have stage2 := trace_131390_2 P stage1 keep
  have stage3 := trace_131390_3 P stage2 keep
  have stage4 := trace_131390_4 P stage3 keep
  have stage5 := trace_131390_5 P stage4 keep
  have stage6 := trace_131390_6 P stage5 keep
  have stage7 := trace_131390_7 P stage6 keep
  have stage8 := trace_131390_8 P stage7 keep
  have stage9 := trace_131390_9 P stage8 keep
  have stage10 := trace_131390_10 P stage9 keep
  have stage11 := trace_131390_11 P stage10 keep
  exact stage11

private theorem some_progression (one : H1) (two : H2) (three : H3) (four : H4)
    (certified : ∀ (w : ℕ → Bool),
      (∀ a d : ℕ, 0<d → a+2*d<349 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
      (∀ a d : ℕ, 0<d → a+18*d<349 → ∃ i : Fin 19, w (a+i.val*d)=true) →
      w 0=true → w 348=true → ∀ m : ℕ,
      (∀ x : ℕ, 0<x → x<348 → w x=true → m.testBit (x%19)=true) →
      (m ∈ ([574,1342,12350,131390] : List ℕ)) → False)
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
    refine ⟨one u u3 u19,?_⟩
    intro x y hx hy bad
    rcases bad with ⟨rfl,yk⟩|⟨rfl,yk⟩
    · exact two u u3 u19 hx y yk hy
    · exact three u u3 u19 hx y yk hy)
  let m := ([574,1342,12350,25662,52286,131390] : List ℕ).getD j.val 0
  have split : m ∈ ([574,1342,12350,131390] : List ℕ) ∨ m ∈ ([25662,52286] : List ℕ) := by
    fin_cases j <;> decide
  rcases split with finished|remaining
  · exact certified v v3 v19 first last m support finished
  · exact four m remaining v first last support v3 v19

theorem main : H1 → H2 → H3 → H4 → type_of% @Green14.W_3_19 := by
  intro h₁ h₂ h₃ h₄
  have upper : 349 ∈ mixedMonoAPGuaranteeSet 3 19 := by
    intro c
    let r (i : Fin 349) := decide (c ⟨i.val + 1, by constructor <;> omega⟩ = 0)
    obtain ⟨b, a, d, hd, he, hm⟩ := some_progression h₁ h₂ h₃ h₄ (by
      intro word no3 hit19 zero endRed mask covered choices
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
      rcases choices with rfl|rfl|rfl|rfl
      · exact board_574 no3 hit19 zero endRed covered
      · exact board_1342 no3 hit19 zero endRed covered
      · exact board_12350 no3 hit19 zero endRed covered
      · exact board_131390 no3 hit19 zero endRed covered) r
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

end OMA.R_Green14_W_3_19_R2
