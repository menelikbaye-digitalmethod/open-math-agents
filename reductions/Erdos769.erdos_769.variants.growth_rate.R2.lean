import FormalConjectures.ErdosProblems.«769»
import Mathlib

/-!
In odd dimensions, the remaining bound concerns finite families of ordinary grid increments.
In even dimensions, it suffices to find a small tiling witness for each prime divisor of the
binary grid increment. The proof establishes existence of the cutoff in every positive dimension
and bounds the conductor from those witnesses.

The grid and substitution lemmas and the minimal cutoff bridge are adapted from Will Blair's
MIT-licensed Star Fleet Math formalization at
https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-769/Research.
-/

/-
MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.
-/

namespace Erdos769

/-- Reindex a tiling carried by any finite type into the canonical `Fin k`
indexing used by `Admissible`. -/
theorem admissible_of_fintype_tiling {n k : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = k) (tiles : ι → Cube n)
    (hinside : ∀ i, (tiles i).InsideUnit)
    (hcover : ∀ x, InUnit x → ∃! i, (tiles i).Mem x) :
    Admissible n k := by
  classical
  let e : ι ≃ Fin k := (Fintype.equivFin ι).trans (finCongr hcard)
  refine ⟨fun i => tiles (e.symm i), ?_⟩
  constructor
  · intro i
    exact hinside (e.symm i)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := hcover x hx
    refine ⟨e i, ?_, ?_⟩
    · simpa [e] using hi
    · intro j hj
      have heq : e.symm j = i := hui (e.symm j) (by simpa [e] using hj)
      apply e.symm.injective
      simpa using heq

/-- Every positive-base regular grid is an exact canonical tiling. -/
theorem regularGrid_admissible (n m : ℕ) (hm : 0 < m) :
    Admissible n (m ^ n) := by
  classical
  let tiles : (Fin n → Fin m) → Cube n := fun q =>
    ⟨fun j => (q j : ℝ) / m, 1 / (m : ℝ)⟩
  apply admissible_of_fintype_tiling (ι := Fin n → Fin m)
      (k := m ^ n) (by simp) tiles
  · intro q
    constructor
    · dsimp [tiles]
      positivity
    · intro j
      dsimp [tiles]
      constructor
      · positivity
      · have hq : (q j : ℕ) + 1 ≤ m := q j |>.isLt
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        rw [← add_div]
        rw [div_le_one hmR]
        exact_mod_cast hq
  · intro x hx
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let q : Fin n → Fin m := fun j =>
      ⟨⌊(m : ℝ) * x j⌋₊, (Nat.floor_lt (mul_nonneg hmR.le (hx j).1)).2 <| by
        nlinarith [(hx j).2]⟩
    have hqmem : (tiles q).Mem x := by
      intro j
      have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
      have hf := (Nat.floor_eq_iff hmx0).1 rfl
      dsimp [tiles]
      constructor <;> (field_simp; nlinarith [hf.1, hf.2])
    refine ⟨q, hqmem, ?_⟩
    intro r hr
    funext j
    apply Fin.ext
    change (r j : ℕ) = ⌊(m : ℝ) * x j⌋₊
    symm
    have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
    apply (Nat.floor_eq_iff hmx0).2
    have hrj := hr j
    dsimp [tiles] at hrj
    constructor <;> (field_simp at hrj ⊢; nlinarith [hrj.1, hrj.2])

lemma Cube.embed_mem_iff_normalize_mem {n : ℕ} {outer inner : Cube n}
    (hs : 0 < outer.side) (x : Fin n → ℝ) :
    (⟨fun j => outer.lower j + outer.side * inner.lower j, outer.side * inner.side⟩ : Cube n).Mem x ↔ inner.Mem (fun j => (x j - outer.lower j) / outer.side) := by
  constructor
  · intro h j
    have hj := h j
    dsimp at hj ⊢
    constructor
    · rw [le_div_iff₀ hs]
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs]
      nlinarith [hj.2]
  · intro h j
    have hj := h j
    dsimp at hj ⊢
    constructor
    · rw [le_div_iff₀ hs] at hj
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs] at hj
      nlinarith [hj.2]

lemma Cube.normalize_inUnit {n : ℕ} {outer : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hx : outer.Mem x) :
    InUnit (fun j => (x j - outer.lower j) / outer.side) := by
  intro j
  have hs := ho.1
  have hj := hx j
  dsimp
  constructor
  · exact div_nonneg (sub_nonneg.mpr hj.1) hs.le
  · rw [div_lt_one hs]
    nlinarith [hj.2]

lemma Cube.embed_inside {n : ℕ} {outer inner : Cube n}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit) :
    (⟨fun j => outer.lower j + outer.side * inner.lower j, outer.side * inner.side⟩ : Cube n).InsideUnit := by
  constructor
  · dsimp
    exact mul_pos ho.1 hi.1
  · intro j
    have hos := ho.1
    have his := hi.1
    have hoj := ho.2 j
    have hij := hi.2 j
    dsimp
    constructor
    · nlinarith [mul_nonneg hos.le hij.1]
    · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
        nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
      nlinarith [hoj.2]

lemma Cube.embed_mem_outer {n : ℕ} {outer inner : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit)
    (hx : (⟨fun j => outer.lower j + outer.side * inner.lower j, outer.side * inner.side⟩ : Cube n).Mem x) : outer.Mem x := by
  intro j
  have hos := ho.1
  have hij := hi.2 j
  have hxj := hx j
  dsimp at hxj
  constructor
  · nlinarith [mul_nonneg hos.le hij.1]
  · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
      nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
    nlinarith [hxj.2]

/-- Replacing a selected tile of a `k`-tiling by a scaled copy of an
`m`-tiling gives a `k+m-1` tiling. -/
theorem admissible_substitute {n k m : ℕ}
    (hk : Admissible n k) (hm : Admissible n m) (i0 : Fin k) :
    Admissible n (k + m - 1) := by
  classical
  obtain ⟨outer, houter⟩ := hk
  obtain ⟨inner, hinner⟩ := hm
  let ι := {i : Fin k // i ≠ i0} ⊕ Fin m
  let newTiles : ι → Cube n
    | Sum.inl i => outer i.1
    | Sum.inr b => ⟨fun j => (outer i0).lower j + (outer i0).side * (inner b).lower j,
        (outer i0).side * (inner b).side⟩
  have hkpos : 0 < k := Nat.zero_lt_of_lt i0.isLt
  apply admissible_of_fintype_tiling (ι := ι) (k := k + m - 1)
      (by dsimp [ι]; simp; omega) newTiles
  · intro z
    cases z with
    | inl i =>
        exact houter.1 i.1
    | inr b =>
        exact Cube.embed_inside (houter.1 i0) (hinner.1 b)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := houter.2 x hx
    by_cases hio : i = i0
    · subst i
      let y := fun j => (x j - (outer i0).lower j) / (outer i0).side
      have hy : InUnit y := Cube.normalize_inUnit (houter.1 i0) hi
      obtain ⟨b, hb, hub⟩ := hinner.2 y hy
      refine ⟨Sum.inr b, ?_, ?_⟩
      · exact (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).2 hb
      · intro z hz
        cases z with
        | inl a =>
            have haold : (outer a.1).Mem x := hz
            have hae : a.1 = i0 := hui a.1 haold
            exact (a.2 hae).elim
        | inr b' =>
            have hb' : (inner b').Mem y :=
              (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).1 hz
            have hbe : b' = b := hub b' hb'
            simp [hbe]
    · let a : {i : Fin k // i ≠ i0} := ⟨i, hio⟩
      refine ⟨Sum.inl a, hi, ?_⟩
      intro z hz
      cases z with
      | inl a' =>
          have haold : (outer a'.1).Mem x := hz
          have hae : a'.1 = i := hui a'.1 haold
          have hasub : a' = a := Subtype.ext hae
          simp [hasub]
      | inr b =>
          have hbold : (outer i0).Mem x :=
            Cube.embed_mem_outer (houter.1 i0) (hinner.1 b) hz
          have hbe : i0 = i := hui i0 hbold
          exact (hio hbe.symm).elim

/-- Any explicit eventual-admissibility threshold bounds an actual minimal
cutoff.  This uses only well-ordering of `ℕ`; no pre-existing cutoff theorem is
needed. -/
theorem exists_cutoff_le_of_eventually_admissible {n U : ℕ}
    (hU : ∀ k, U ≤ k → Admissible n k) :
    ∃ c, IsCutoff n c ∧ c ≤ U := by
  classical
  let P : ℕ → Prop := fun c => ∀ k, c ≤ k → Admissible n k
  have hex : ∃ c, P c := ⟨U, hU⟩
  let c := Nat.find hex
  have hcP : P c := Nat.find_spec hex
  have hcU : c ≤ U := Nat.find_min' hex hU
  refine ⟨c, ?_, hcU⟩
  constructor
  · exact hcP
  · by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      intro hadm
      have hprev : P (c - 1) := by
        intro k hk
        by_cases hck : c ≤ k
        · exact hcP k hck
        · have hkeq : k = c - 1 := by omega
          simpa [hkeq] using hadm
      have hlt : c - 1 < c := by omega
      exact (Nat.find_min hex hlt) hprev

/-- Every nonnegative sum of regular-grid increments is geometrically
realizable, starting from the one-tile tiling. -/
theorem admissible_one_add_of_mem_regularIncrementClosure {n x : ℕ}
    (hx : x ∈ AddSubmonoid.closure ({x : ℕ | ∃ m : ℕ, 0 < m ∧ x = m ^ n - 1})) :
    Admissible n (1 + x) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have hg := regularGrid_admissible n m hm
      have hp : 0 < m ^ n := pow_pos hm n
      convert hg using 1 <;> omega
  | zero =>
      simpa using regularGrid_admissible n 1 (by omega)
  | add x y hx hy ihx ihy =>
      let i0 : Fin (1 + x) := ⟨0, by omega⟩
      have hs := admissible_substitute ihx ihy i0
      convert hs using 1 <;> omega

/-- A conductor bound for the additive semigroup of regular-grid increments
immediately gives the corresponding bound (shifted by one) for an actual
minimal cubical cutoff. -/
theorem exists_cutoff_le_of_regularIncrement_conductor {n C : ℕ}
    (hC : ∀ x, C ≤ x →
      x ∈ AddSubmonoid.closure ({x : ℕ | ∃ m : ℕ, 0 < m ∧ x = m ^ n - 1})) :
    ∃ c, IsCutoff n c ∧ c ≤ C + 1 := by
  apply exists_cutoff_le_of_eventually_admissible
  intro k hk
  have hsub : C ≤ k - 1 := by omega
  have hadm := admissible_one_add_of_mem_regularIncrementClosure (hC (k - 1) hsub)
  convert hadm using 1 <;> omega

end Erdos769

open Finset

namespace Erdos769OddGcd

private lemma gcd_coefficients {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ∃ z : ι → ℤ, ((s.gcd g : ℕ) : ℤ) = ∑ i ∈ s, (g i : ℤ) * z i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let u := Nat.gcdA (g a) (s.gcd g)
    let v := Nat.gcdB (g a) (s.gcd g)
    refine ⟨fun i => if i = a then u else c i * v, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert ha, gcd_eq_nat_gcd, Nat.gcd_eq_gcd_ab]
    simp only [ite_true]
    have hsum :
        (∑ i ∈ s, (g i : ℤ) * (if i = a then u else c i * v)) =
          ((s.gcd g : ℕ) : ℤ) * v := by
      rw [hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [if_neg hia, mul_assoc]
    rw [hsum]

/-- Explicit conductor bound for a finite set of coprime nonnegative generators. -/
theorem finite_conductor {ι : Type*} (s : Finset ι) (g : ι → ℕ) {a : ι} (ha : a ∈ s)
    (ha0 : 0 < g a) (hgcd : s.gcd g = 1) (U : ℕ) (hU : ∀ i ∈ s, g i ≤ U)
    {N : ℕ} (hN : s.card * g a * U ≤ N) :
    ∃ c : ι → ℕ, N = ∑ i ∈ s, g i * c i := by
  classical
  let A := g a
  have hA0 : (0 : ℤ) < A := by exact_mod_cast ha0
  obtain ⟨z, hz⟩ := gcd_coefficients s g
  rw [hgcd, Nat.cast_one] at hz
  let c := fun i => ((N * z i) % A).toNat
  have hc (i : ι) : (c i : ℤ) = (N * z i) % A :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hA0.ne')
  have hc_lt (i : ι) : c i < A := by
    exact_mod_cast (hc i).trans_lt (Int.emod_lt_of_pos _ hA0)
  let S := ∑ i ∈ s, g i * c i
  have hS : S ≤ N := calc
    S ≤ ∑ i ∈ s, U * A :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul (hU i hi) (hc_lt i).le
    _ = s.card * A * U := by simp [mul_left_comm, mul_comm]
    _ ≤ N := hN
  have hcz (i : ι) : (c i : ZMod A) = (N : ZMod A) * (z i : ZMod A) := by
    calc
      (c i : ZMod A) = ((c i : ℤ) : ZMod A) := by norm_cast
      _ = (N : ZMod A) * (z i : ZMod A) := by
        rw [hc, ZMod.intCast_mod, Int.cast_mul, Int.cast_natCast]
  have hz' : (1 : ZMod A) = ∑ i ∈ s, (g i : ZMod A) * (z i : ZMod A) := by
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod A)) hz
  have hcast : (S : ZMod A) = (N : ZMod A) := calc
    (S : ZMod A) = ∑ i ∈ s, (g i : ZMod A) * ((N : ZMod A) * (z i : ZMod A)) := by
      simp only [S, Nat.cast_sum, Nat.cast_mul, hcz]
    _ = (N : ZMod A) * ∑ i ∈ s, (g i : ZMod A) * (z i : ZMod A) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = N := by rw [← hz', mul_one]
  have hmod : S ≡ N [MOD A] := (ZMod.natCast_eq_natCast_iff S N A).mp hcast
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hS).mp hmod
  refine ⟨fun i => c i + (if i = a then k else 0), ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  have hlast : (∑ i ∈ s, g i * (if i = a then k else 0)) = A * k := by
    simp [mul_ite, Finset.sum_ite_eq', ha, A]
  rw [hlast]
  change N = S + A * k
  omega

/-- The conductor bridge for arbitrary dimensions and a coprime prefix of
grid increments. The geometric substitution and cutoff are from the published
Star Fleet Math formalization of Erdős 769, imported against the pinned statement. -/
theorem cutoff_le_of_grid_gcd_one (n B : ℕ) (hn : 0 < n) (hB : 2 ≤ B)
    (hgcd : (Finset.Icc 2 B).gcd (fun a : ℕ => a ^ n - 1) = 1) :
    ∃ c, Erdos769.IsCutoff n c ∧ c ≤ (B + 1) * (2 ^ n - 1) * B ^ n + 1 := by
  apply Erdos769.exists_cutoff_le_of_regularIncrement_conductor
  intro x hx
  have hpos : 0 < (2 : ℕ) ^ n - 1 := by
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hcard : (Finset.Icc 2 B).card ≤ B + 1 := by
    calc
      _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card fun a ha =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2)
      _ = B + 1 := Finset.card_range _
  have hN : (Finset.Icc 2 B).card * (2 ^ n - 1) * B ^ n ≤ x :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)).trans hx
  obtain ⟨coeffs, hc⟩ := finite_conductor (Finset.Icc 2 B) (fun a => a ^ n - 1)
    (Finset.mem_Icc.mpr ⟨le_rfl, hB⟩) hpos hgcd (B ^ n)
    (fun a ha => (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (Finset.mem_Icc.mp ha).2 n)) hN
  rw [hc]
  apply AddSubmonoid.sum_mem
  intro a ha
  have ha' : a ^ n - 1 ∈ AddSubmonoid.closure ({x : ℕ | ∃ m : ℕ, 0 < m ∧ x = m ^ n - 1}) :=
    AddSubmonoid.subset_closure ⟨a, (by have := (Finset.mem_Icc.mp ha).1; omega), rfl⟩
  simpa [nsmul_eq_mul, mul_comm] using (AddSubmonoid.closure _).nsmul_mem ha' (coeffs a)

/-- The cutoff exists unconditionally in every positive dimension. -/
theorem exists_cutoff (n : ℕ) (hn : 0 < n) : ∃ c, Erdos769.IsCutoff n c := by
  let B := 2 ^ n
  have hB : 2 ≤ B := by
    simpa [B] using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega))
  have hgcd : (Finset.Icc 2 B).gcd (fun a : ℕ => a ^ n - 1) = 1 := by
    by_contra he
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    have hall := Finset.dvd_gcd_iff.mp hd
    have h2 := hall 2 (Finset.mem_Icc.mpr ⟨le_rfl, hB⟩)
    have hpB : p ≤ B := (Nat.le_of_dvd (by dsimp [B] at hB ⊢; omega) h2).trans (Nat.sub_le _ _)
    have hpp := hall p (Finset.mem_Icc.mpr ⟨hp.two_le, hpB⟩)
    let : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.natCast_eq_zero_iff (p ^ n - 1) p).mpr hpp
    have hh : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
    simp [Nat.cast_sub hh, zero_pow hn.ne'] at hzero
  obtain ⟨c, hc, _⟩ := cutoff_le_of_grid_gcd_one n B hn hB hgcd
  exact ⟨c, hc⟩

/-- To bound the cutoff, one only needs a small tiling witness excluding each
prime divisor of the binary-grid increment. -/
theorem cutoff_le_of_prime_witnesses (n U : ℕ) (hn : 0 < n) (hU : 2 ^ n - 1 ≤ U)
    (hw : ∀ p : ℕ, p.Prime → p ∣ 2 ^ n - 1 →
      ∃ b ≤ U, Erdos769.Admissible n (1 + b) ∧ ¬ p ∣ b) :
    ∃ c, Erdos769.IsCutoff n c ∧ c ≤ (U + 1) * (2 ^ n - 1) * U + 1 := by
  classical
  let A := 2 ^ n - 1
  let valid := (Finset.range (U + 1)).filter fun b => Erdos769.Admissible n (1 + b)
  have hpos : 0 < A := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hAg : Erdos769.Admissible n (1 + A) := by
    have hg := Erdos769.regularGrid_admissible n 2 (by decide)
    have hAeq : 1 + A = 2 ^ n := by dsimp [A] at hpos ⊢; omega
    simpa [hAeq] using hg
  have hA : A ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hU), hAg⟩
  have hgcd : valid.gcd id = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hd
    have hpA := Finset.dvd_gcd_iff.mp hpg A hA
    obtain ⟨b, hbU, hb, hnob⟩ := hw p hp hpA
    have hbvalid : b ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbU), hb⟩
    exact hnob (Finset.dvd_gcd_iff.mp hpg b hbvalid)
  let M : AddSubmonoid ℕ := {
    carrier := {b | Erdos769.Admissible n (1 + b)}
    zero_mem' := by simpa using Erdos769.regularGrid_admissible n 1 (by decide)
    add_mem' := by
      intro x y hx hy
      have h := Erdos769.admissible_substitute hx hy (⟨0, by omega⟩ : Fin (1 + x))
      have he : 1 + x + (1 + y) - 1 = 1 + (x + y) := by omega
      change Erdos769.Admissible n (1 + (x + y))
      simpa only [he] using h
  }
  have hcard : valid.card ≤ U + 1 := by
    rw [← Finset.card_range (U + 1)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  apply Erdos769.exists_cutoff_le_of_eventually_admissible
  intro k hk
  change (U + 1) * A * U + 1 ≤ k at hk
  have hN : valid.card * A * U ≤ k - 1 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)).trans (by omega)
  obtain ⟨coeffs, hc⟩ := finite_conductor valid id hA hpos hgcd U
    (fun b hb => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)) hN
  have hsum : k - 1 ∈ M := by
    rw [hc]
    apply AddSubmonoid.sum_mem
    intro b hb
    have hbM : b ∈ M := (Finset.mem_filter.mp hb).2
    simpa [nsmul_eq_mul, mul_comm] using M.nsmul_mem hbM (coeffs b)
  have hke : 1 + (k - 1) = k := by omega
  exact hke ▸ (show Erdos769.Admissible n (1 + (k - 1)) from hsum)

end Erdos769OddGcd

open Filter Erdos769
open scoped Topology

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R2

private lemma cutoff_le {n c d : ℕ} (hc : IsCutoff n c) (hd : IsCutoff n d) : c ≤ d := by
  by_contra! h
  rcases hc.2 with hc0 | hmiss
  · omega
  exact hmiss (hd.1 _ (by omega))

private lemma cutoff_pos {n c : ℕ} (hc : IsCutoff n c) : 0 < c := by
  by_contra! h
  obtain ⟨tiles, ht⟩ := hc.1 0 (by omega)
  obtain ⟨i, _, _⟩ := ht.2 (fun _ => 0) (by intro j; exact ⟨le_rfl, zero_lt_one⟩)
  exact Fin.elim0 i

/-- In sufficiently large odd dimensions, small regular grids have coprime
increments with a conductor below every positive normalized exponent. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ B : ℕ, 2 ≤ B ∧
      (Finset.Icc 2 B).gcd (fun a : ℕ => a ^ n - 1) = 1 ∧
      Real.log (((B + 1) * (2 ^ n - 1) * B ^ n + 1 : ℕ) : ℝ) /
        (n * Real.log n) ≤ ε

/-- In even dimensions, one small cubical tiling count for each prime of the
binary increment suffices to break the divisibility obstruction. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    ∃ U : ℕ, 2 ^ n - 1 ≤ U ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 ^ n - 1 →
        ∃ b ≤ U, Admissible n (1 + b) ∧ ¬ p ∣ b) ∧
      Real.log (((U + 1) * (2 ^ n - 1) * U + 1 : ℕ) : ℝ) /
        (n * Real.log n) ≤ ε

theorem main : H1 → H2 → type_of% @Erdos769.erdos_769.variants.growth_rate := by
  intro hOdd hEven
  classical
  let c : ℕ → ℕ := fun n =>
    if hn : 0 < n then (Erdos769OddGcd.exists_cutoff n hn).choose else 0
  have hc (n : ℕ) (hn : 0 < n) : IsCutoff n (c n) := by
    simpa only [c, dif_pos hn] using (Erdos769OddGcd.exists_cutoff n hn).choose_spec
  refine ⟨c, hc, 0, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 : ℕ), hOdd (ε / 2) (by positivity),
    hEven (ε / 2) (by positivity)] with n hn hodd heven
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : (0 : ℝ) < (n : ℝ) * Real.log n :=
    mul_pos (by positivity) (Real.log_pos hn1)
  have hc0 : (0 : ℝ) < c n := by exact_mod_cast cutoff_pos (hc n hn0)
  have hc1 : (1 : ℝ) ≤ c n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cutoff_pos (hc n hn0)).ne'
  have hnonnegative : 0 ≤ Real.log (c n : ℝ) / ((n : ℝ) * Real.log n) :=
    div_nonneg (Real.log_nonneg hc1) hden.le
  have bounded {d U : ℕ} (hd : IsCutoff n d) (hdU : d ≤ U)
      (h : Real.log (U : ℝ) / ((n : ℝ) * Real.log n) ≤ ε / 2) :
      Real.log (c n : ℝ) / ((n : ℝ) * Real.log n) ≤ ε / 2 := by
    have hcd : (c n : ℝ) ≤ U := by exact_mod_cast (cutoff_le (hc n hn0) hd).trans hdU
    exact (div_le_div_of_nonneg_right (Real.log_le_log hc0 hcd) hden.le).trans h
  have hsmall : Real.log (c n : ℝ) / ((n : ℝ) * Real.log n) ≤ ε / 2 := by
    rcases n.even_or_odd with he | ho
    · obtain ⟨U, hU, hw, hlog⟩ := heven he
      obtain ⟨d, hd, hdU⟩ := Erdos769OddGcd.cutoff_le_of_prime_witnesses n U hn0 hU hw
      exact bounded hd hdU hlog
    · obtain ⟨B, hB, hgcd, hlog⟩ := hodd ho
      obtain ⟨d, hd, hdB⟩ := Erdos769OddGcd.cutoff_le_of_grid_gcd_one n B hn0 hB hgcd
      exact bounded hd hdB hlog
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hnonnegative]
  exact hsmall.trans_lt (by linarith)

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R2
