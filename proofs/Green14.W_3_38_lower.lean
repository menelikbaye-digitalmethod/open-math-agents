import FormalConjectures.GreensOpenProblems.«14»

/-!
# `W 3 38 > 1378`

Upstream problem: Green14.W_3_38_lower (Ben Green's Open Problem 14).
Based on the earlier proof credited to @ldy985. Reused from it: the certificate, i.e. the good partition of
{1..1378} for w(2;3,38) of Ahmed, Kullmann and Snevily 2014 (here the complementary bit mask, in hexadecimal);
the overall plan (a kernel-checked colouring excludes every N up to 1378, `le_csInf` needs nonemptiness);
extracting first term and difference from a set that is an AP, with the difference positive by cardinality;
building the AP as a finset of the subtype with its cardinality from injectivity; van der Waerden from Hales-Jewett.

New here:
* The certificate is checked with big-number bit operations. `M v` is the bit mask of colour `v` on {1..1378}, and
  `F M d L` is the intersection of the shifts of `M` by 0, d, ..., (L-1)d, so bit `a` survives iff the whole
  progression from `a` has colour `v`. One statement (all these intersections vanish) serves both colours.
* Nonemptiness uses Mathlib's `Combinatorics.exists_mono_homothetic_copy` (proved from Hales-Jewett) and a
  compactness step: bad colourings of all intervals are glued to a colouring of the naturals by
  `Finset.rado_selection`, which has a monochromatic copy of {0..37}; its first 3 or all 38 terms are used.
-/

open Finset

def D (x : ℕ) : Fin 2 := .ofNat 2 (0x1000080000c0a0200000020800140400000001002000010c001000080040200000420000020801000000118200000084100000000218002020044004080000000020000001000021800002004400004108000000040200102000800081000000000408000028004010000200010000080144000000860000808002000400001800012010000108000000202004000002420000001a0008004000004002800001000404000800000000 >>> x + 1)

def M v := Nat.ofBits fun i : Fin 1379 => 0 < i.1 ∧ D i = v

def F (M d : ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => F M d n &&& M >>> (n * d)

theorem P {N L v} (l : 1 < L) (K : ∀ d < 1379, F (M v) (d + 1) L = 0) (o : N < 1379) :
    ¬∃ s : Finset (Set.Icc 1 N), {(x : ℕ) | x ∈ s}.IsAPOfLength L ∧ ∀ x ∈ s, D x = v := by
  rintro ⟨s, ⟨a, d, c, e⟩, k⟩
  have t n (h : n < L) : (M v).testBit (a + n * d) := by
    obtain ⟨⟨_, w⟩, p, rfl⟩ : ∃ y ∈ s, y.1 = a + n * d := e.ge ⟨n, by simpa, rfl⟩
    simpa [M, Nat.testBit_ofBits, k _ p] using ⟨w.2.trans_lt o, w.1⟩
  have q n : n ≤ L → (F (M v) d n).testBit a := by
    induction n with
    | zero => simpa [F] using t 0 (by omega)
    | succ n h => exact fun j => by simpa [F, h (by omega), add_comm] using t n j
  have q := q L le_rfl
  obtain _ | d := d
  · have := c.symm.trans_le (Set.encard_le_encard (t := {a}) (e.le.trans (by rintro _ ⟨_, _, rfl⟩; simp)))
    simp at this
    omega
  · have r := t 1 l
    simp [M, Nat.testBit_ofBits] at r
    simp [K d (by have := r.1.1; omega)] at q

theorem OMA.solution : type_of% @Green14.W_3_38_lower := by
  show 1379 ≤ sInf _
  apply le_csInf (by_contra fun h => ?_) fun N h => by_contra fun l => ?_
  · choose c q using fun t : Finset ℕ => not_forall.1 fun q => h ⟨t.sup id + 1, q⟩
    obtain ⟨χ, f⟩ := rado_selection fun t x => c t (Set.projIcc 1 _ (by simp) (x + 1))
    obtain ⟨_ | m, p, b, v, g⟩ := Combinatorics.exists_mono_homothetic_copy (range 38) χ
    · cases p
    obtain ⟨t, i, e⟩ := f ((range 38).image ((m + 1) • · + b))
    simp [image_subset_iff] at i e g
    have k (L : ℕ) (l : L < 39) : ∃ s : Finset (Set.Icc 1 _), {(x : ℕ) | x ∈ s}.IsAPOfLength L ∧ ∀ x ∈ s, c t x = v := by
      have k n (h : n < L) : ∃ h, c t ⟨b + 1 + n * (m + 1), h⟩ = v := by
        have j := le_sup (f := id) (i n (by omega))
        have u : (m + 1) * n + b + 1 ∈ Set.Icc 1 (t.sup id + 1) := by simp_all
        have := e n (by omega)
        rw [g n (by omega), Set.projIcc_of_mem _ u] at this
        grind
      choose w k using k
      have u : Function.Injective fun n : Fin L => (⟨_, w n n.2⟩ : Set.Icc _ _) := fun _ => by simp [Fin.ext_iff]
      refine ⟨univ.map ⟨_, u⟩, ⟨b + 1, m + 1, (Subtype.val_injective.encard_image _).trans ?_, ?_⟩, ?_⟩
      · rw [Set.encard_coe_eq_coe_finsetCard]
        simp
      · ext
        simp [Fin.exists_iff]
        rintro n h rfl
        exact w n h
      · simp [k]
    apply q t
    fin_cases v
    · exact .inl (k 3 (by simp))
    · exact .inr (k 38 (by simp))
  · cases h (D ·) with
    | inl h => exact P (by simp) (by decide +kernel) (by omega) h
    | inr h => exact P (by simp) (by decide +kernel) (by omega) h
