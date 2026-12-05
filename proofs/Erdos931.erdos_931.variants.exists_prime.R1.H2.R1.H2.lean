import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1
import Mathlib

/-! Bounded-span smooth neighbors, not the unbounded Erdős prime-gap conjecture.
Credit: AndrewG179, with contributions from rs-1 through rs-8.
Cross-difference argument: Venkat and dk8827 as credited in the merged reduction.
The 74 rows are certified by modular obstructions, not by assuming completeness of Pell tables. -/

namespace E931PrimeCoverage
open Finset

def largePrimes : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

lemma factor_bound {n d a b j p : ℕ} (ha : a ≤ d) (hj : j ∈ Icc 1 b)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n+d+k)).primeFactors)
    (prime : p.Prime) (divides : p ∣ n+d+j) : p < d+j := by
  have right : p ∈ (∏ k ∈ Icc 1 b, (n+d+k)).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, divides.trans (dvd_prod_of_mem (fun k => n+d+k) hj), ?_⟩
    exact prod_ne_zero_iff.mpr fun k hk => by
      have := (mem_Icc.mp hk).1
      omega
  rw [← blocks] at right
  obtain ⟨i, hi, hiDiv⟩ :=
    (prime.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp right).2.1
  obtain ⟨hi₁, hia⟩ := mem_Icc.mp hi
  have hj₁ := (mem_Icc.mp hj).1
  have bound := Nat.le_of_dvd (by omega : 0 < n+d+j-(n+i)) (Nat.dvd_sub divides hiDiv)
  omega

lemma coverage {n d a b j p : ℕ} (ha : a ≤ d) (hj : j ∈ Icc 1 b)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n+d+k)).primeFactors)
    (hd : 100 < d) (hdb : d+b ≤ 198) (prime : p.Prime)
    (divides : p ∣ n+d+j) : p ≤ 100 ∨ p ∈ largePrimes := by
  have hp : p < d+j := factor_bound ha hj blocks prime divides
  have hpj : p < 198 := by
    have hjb := (mem_Icc.mp hj).2
    omega
  by_cases hsmall : p ≤ 100
  · exact Or.inl hsmall
  · right
    have hlo : 101 ≤ p := by omega
    have table : ∀ k : Fin 198, 101 ≤ k.val → k.val.Prime → k.val ∈ largePrimes := by decide +kernel
    exact table ⟨p,hpj⟩ hlo prime

end E931PrimeCoverage

namespace E931OccurrenceMatching
open Finset

lemma matching {n d a b p : ℕ} (hp : p.Prime)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors =
      (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors) :
    (∃ i ∈ Icc 1 a, p ∣ n+i) ↔
      ∃ j ∈ Icc 1 b, p ∣ n+d+j := by
  constructor
  · rintro ⟨i, hi, hdiv⟩
    have h : p ∈ (∏ i ∈ Icc 1 a, (n+i)).primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp, hdiv.trans (dvd_prod_of_mem (fun i => n+i) hi), ?_⟩
      exact prod_ne_zero_iff.mpr fun k hk => by
        have := (mem_Icc.mp hk).1
        omega
    rw [blocks] at h
    obtain ⟨j, hj, hjdiv⟩ :=
      (hp.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp h).2.1
    exact ⟨j, hj, hjdiv⟩
  · rintro ⟨j, hj, hjdiv⟩
    have h : p ∈ (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp, hjdiv.trans (dvd_prod_of_mem (fun j => n+d+j) hj), ?_⟩
      exact prod_ne_zero_iff.mpr fun k hk => by
        have := (mem_Icc.mp hk).1
        omega
    rw [← blocks] at h
    obtain ⟨i, hi, hidiv⟩ :=
      (hp.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp h).2.1
    exact ⟨i, hi, hidiv⟩

end E931OccurrenceMatching

namespace E931RawMaskBounds

abbrev Mask := ℕ × ℕ

def advance (s e : List Mask) : List Mask :=
  s ++ s.flatMap (fun z => e.map (fun w => (z.1 ||| w.1, z.2 ||| w.2)))

def Bounded (a b : ℕ) (z : Mask) : Prop := z.1 < 2 ^ a ∧ z.2 < 2 ^ b

def EdgeBounded (a b : ℕ) (e : List Mask) : Prop := ∀ z ∈ e, Bounded a b z

lemma advance_bounded {a b : ℕ} {s e : List Mask}
    (hs : ∀ z ∈ s, Bounded a b z) (he : EdgeBounded a b e) :
    ∀ z ∈ advance s e, Bounded a b z := by
  intro z hz
  simp only [advance, List.mem_append] at hz
  rcases hz with hz | hz
  · exact hs z hz
  · simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨x, hx, w, hw, rfl⟩ := hz
    obtain ⟨hx₁, hx₂⟩ := hs x hx
    obtain ⟨hw₁, hw₂⟩ := he w hw
    exact ⟨Nat.or_lt_two_pow hx₁ hw₁, Nat.or_lt_two_pow hx₂ hw₂⟩

lemma foldl_bounded {a b : ℕ} {s : List Mask} {es : List (List Mask)}
    (hs : ∀ z ∈ s, Bounded a b z)
    (he : ∀ e ∈ es, EdgeBounded a b e) :
    ∀ z ∈ es.foldl (fun s e => advance s e) s, Bounded a b z := by
  induction es generalizing s with
  | nil => simpa using hs
  | cons e es ih =>
      apply ih
      · exact advance_bounded hs (he e (by simp))
      · intro e' he'
        exact he e' (by simp [he'])

end E931RawMaskBounds


namespace E931UnsetSmooth

abbrev Smooth (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 100

def BitSpec (n a mask : ℕ) (ps : List ℕ) : Prop :=
  ∀ k < a, mask.testBit k = true ↔ ∃ p ∈ ps, p ∣ n + 1 + k

def Covered (ps : List ℕ) (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 100 ∨ p ∈ ps

lemma unset_smooth {n a mask : ℕ} {ps : List ℕ} {k : ℕ}
    (hspec : BitSpec n a mask ps) (hcov : Covered ps (n + 1 + k))
    (hk : k < a) (hzero : mask.testBit k = false) :
    Smooth (n + 1 + k) := by
  intro p hp hdiv
  by_contra hlarge
  have hpgt : 100 < p := by omega
  have hps : p ∈ ps := by
    rcases hcov p hp hdiv with hsmall | hlisted
    · omega
    · exact hlisted
  have hbit : mask.testBit k = true :=
    (hspec k hk).2 ⟨p, hps, hdiv⟩
  simp [hzero] at hbit

end E931UnsetSmooth

namespace E931FilterBridge

abbrev Smooth (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 100

def separated (x : ℕ) : Bool :=
  (x &&& ((x <<< 1) ||| (x <<< 2))) == 0

private theorem finiteCheck : ∀ w : Fin 9, ∀ m : Fin (2 ^ w.val),
    separated (m.val ^^^ ((Nat.shiftLeft 1 w.val) - 1)) = false →
    ∃ i j : Fin w.val, i.val < j.val ∧ j.val ≤ i.val + 2 ∧
      m.val.testBit i.val = false ∧ m.val.testBit j.val = false := by
  decide +kernel

lemma complement_not_separated {w m : ℕ} (hw : w ≤ 8) (hm : m < 2 ^ w)
    (h : separated (m ^^^ ((Nat.shiftLeft 1 w) - 1)) = false) :
    ∃ i j : ℕ, i < j ∧ j < w ∧ j ≤ i + 2 ∧
      m.testBit i = false ∧ m.testBit j = false := by
  obtain ⟨i, j, hij, hnear, hi, hj⟩ := finiteCheck ⟨w, by omega⟩ ⟨m, hm⟩ h
  exact ⟨i.val, j.val, hij, j.isLt, hnear, hi, hj⟩

/-- If every unset bit is a smooth entry, absence of a smooth close pair
forces the complemented mask to pass the separatedness filter. -/
lemma separated_of_no_smooth_pair {n w m : ℕ} (hw : w ≤ 8) (hm : m < 2 ^ w)
    (hbit : ∀ k < w, m.testBit k = false → Smooth (n + 1 + k))
    (hno : ¬ ∃ i j : ℕ, i < j ∧ j < w ∧ j ≤ i + 2 ∧
      Smooth (n + 1 + i) ∧ Smooth (n + 1 + j)) :
    separated (m ^^^ ((Nat.shiftLeft 1 w) - 1)) = true := by
  by_contra hbad
  have hfalse : separated (m ^^^ ((Nat.shiftLeft 1 w) - 1)) = false := by
    cases h : separated (m ^^^ ((Nat.shiftLeft 1 w) - 1)) <;> simp_all
  obtain ⟨i, j, hij, hjw, hnear, hi, hj⟩ := complement_not_separated hw hm hfalse
  apply hno
  exact ⟨i, j, hij, hjw, hnear, hbit i (by omega) hi, hbit j (by omega) hj⟩

end E931FilterBridge

namespace E931NoHitRestrict

abbrev Smooth (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 100

def NoHit (n L : ℕ) : Prop :=
  ¬ ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x + 2 ∧ y ≤ L ∧ Smooth x ∧ Smooth y

lemma left_no_close {n d a b : ℕ} (ha : a ≤ d) (hno : NoHit n (n+d+b)) :
    ¬ ∃ i j : ℕ, i < j ∧ j < a ∧ j ≤ i+2 ∧
      Smooth (n+1+i) ∧ Smooth (n+1+j) := by
  intro h
  obtain ⟨i,j,hij,hja,hnear,hi,hj⟩ := h
  apply hno
  refine ⟨n+1+i, n+1+j, by omega, by omega, by omega, by omega, hi, hj⟩

lemma right_no_close {n d a b : ℕ} (hb : 0 < b) (hno : NoHit n (n+d+b)) :
    ¬ ∃ i j : ℕ, i < j ∧ j < b ∧ j ≤ i+2 ∧
      Smooth (n+d+1+i) ∧ Smooth (n+d+1+j) := by
  intro h
  obtain ⟨i,j,hij,hjb,hnear,hi,hj⟩ := h
  apply hno
  refine ⟨n+d+1+i, n+d+1+j, by omega, by omega, by omega, by omega, hi, hj⟩

end E931NoHitRestrict
namespace E931Masks
abbrev Mask := ℕ × ℕ
def edges (a b d p : ℕ) : List Mask := (List.range a).flatMap fun i =>
  (List.range b).filterMap fun j => if d+j=p+i then some (1 <<< i,1 <<< j) else none
def advance (s e : List Mask) : List Mask := s ++ s.flatMap fun z =>
  e.map fun w => (z.1 ||| w.1,z.2 ||| w.2)

theorem mem_edges {a b d p : ℕ} {w : Mask} : w ∈ edges a b d p ↔
    ∃ i < a, ∃ j < b, d+j=p+i ∧ (1 <<< i,1 <<< j) = w := by
  simp [edges, List.mem_flatMap, List.mem_filterMap, apply_ite]

theorem offset_eq {p n d i j a b : ℕ} (hp : 101 ≤ p) (hp' : p ≤ 197) (hd : 101 ≤ d) (hu : d+b ≤ 198)
    (hi : i<a) (ha : a ≤ 8) (hj : j<b) (u : p ∣ n+1+i) (v : p ∣ n+d+1+j) : d+j=p+i := by
  have hv := Nat.dvd_sub v u
  rw [show n+d+1+j-(n+1+i)=d+j-i by omega] at hv
  have hlo : 0 < d+j-i := by omega
  have hhi : d+j-i < 2*p := by omega
  obtain ⟨k, hk⟩ := hv
  have hkpos : 0 < k := by
    rw [hk] at hlo
    nlinarith
  have hkone : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have : 2*p ≤ p*k := by nlinarith
    rw [← hk] at this
    omega
  rw [hkone] at hk
  omega

theorem mem_advance {s e : List Mask} {z : Mask} : z ∈ advance s e ↔
    z ∈ s ∨ ∃ x ∈ s, ∃ w ∈ e, (x.1 ||| w.1,x.2 ||| w.2) = z := by
  simp [advance, List.mem_append, List.mem_flatMap]

theorem mem_foldl_preserve {es : List (List Mask)} {s : List Mask} {z : Mask} (hz : z ∈ s) :
    z ∈ es.foldl advance s := by
  induction es generalizing s with
  | nil => simpa
  | cons e es ih =>
    apply ih
    exact mem_advance.mpr (Or.inl hz)

theorem mem_foldl_extend {e : List Mask} {es : List (List Mask)} {s : List Mask} {x w : Mask}
    (hx : x ∈ s) (hw : w ∈ e) :
    (x.1 ||| w.1,x.2 ||| w.2) ∈ (e :: es).foldl advance s := by
  change (x.1 ||| w.1,x.2 ||| w.2) ∈ es.foldl advance (advance s e)
  apply mem_foldl_preserve
  exact mem_advance.mpr (Or.inr ⟨x, hx, w, hw, rfl⟩)

end E931Masks

namespace E931Masks

private theorem bit_one_at (i k : Nat) : (1 <<< i : Nat).testBit k = true ↔ k=i := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

private theorem unique_idx {p n i j : Nat} (hi : i<p) (hj : j<p) (hx : p∣n+i) (hy : p∣n+j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have z := Nat.dvd_sub hy hx
    have := Nat.le_of_dvd (show 0<n+j-(n+i) by omega) z
    omega
  · exact h
  · have z := Nat.dvd_sub hx hy
    have := Nat.le_of_dvd (show 0<n+i-(n+j) by omega) z
    omega

private def bitSpec (n a : Nat) (ps : List Nat) (mask : Nat) : Prop :=
  ∀ k < a, mask.testBit k = true ↔ ∃ p ∈ ps, p ∣ n+k

private theorem extend_spec {n a x i p : Nat} {ps : List Nat} (hs : bitSpec n a ps x)
    (hi : i<a) (hpi : p∣n+i) (ha : a ≤ p) : bitSpec n a (ps++[p]) (x ||| 1 <<< i) := by
  intro k hk
  rw [Nat.testBit_or, Bool.or_eq_true, bit_one_at, hs k hk]
  constructor
  · rintro (⟨q,hq,hd⟩|rfl)
    · exact ⟨q,by simp [hq],hd⟩
    · exact ⟨p,by simp,hpi⟩
  · rintro ⟨q,hq,hd⟩
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact Or.inl ⟨q,hq,hd⟩
    · exact Or.inr (unique_idx (by omega) (by omega) hd hpi)

private theorem skip_spec {n a x p : Nat} {ps : List Nat} (hs : bitSpec n a ps x)
    (hno : ¬ ∃ i<a, p∣n+i) : bitSpec n a (ps++[p]) x := by
  intro k hk
  rw [hs k hk]
  constructor
  · rintro ⟨q,hq,hd⟩; exact ⟨q,by simp [hq],hd⟩
  · rintro ⟨q,hq,hd⟩
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact ⟨q,hq,hd⟩
    · exact (hno ⟨k,hk,hd⟩).elim

/-- Full fold: a SINGLE generated mask agrees with divisibility in both blocks simultaneously. -/
theorem actualMask {n a b d : Nat} (ps : List Nat) (hd : 101≤d) (hab : b≤a) (ha : a≤8) (hu : d+b≤198)
    (hp : ∀ p ∈ ps, 101≤p ∧ p≤197)
    (hmatch : ∀ p ∈ ps, (∃ i<a, p∣n+1+i) ↔ ∃ j<b, p∣n+d+1+j) :
    ∃ z ∈ ps.foldl (fun s p => advance s (edges a b d p)) [(0,0)],
      (∀ k<a, z.1.testBit k = true ↔ ∃ p ∈ ps, p∣n+1+k) ∧
      (∀ k<b, z.2.testBit k = true ↔ ∃ p ∈ ps, p∣n+d+1+k) := by
  induction ps using List.reverseRecOn with
  | nil => exact ⟨(0,0),by simp,by simp,by simp⟩
  | append_singleton ps p ih =>
    obtain ⟨z,hz,hl,hr⟩ := ih (fun q hq => hp q (by simp [hq])) (fun q hq => hmatch q (by simp [hq]))
    have hm := hmatch p (by simp)
    obtain ⟨hlo,hhi⟩ := hp p (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : ∃ i<a, p∣n+1+i
    · obtain ⟨j,hj,hpj⟩ := hm.mp h
      obtain ⟨i,hi,hpi⟩ := h
      have he := offset_eq hlo hhi hd hu hi ha hj hpi hpj
      have hw := mem_edges.mpr (show ∃ i'<a, ∃ j'<b, d+j'=p+i' ∧ (1 <<< i',1 <<< j') = (1 <<< i,1 <<< j) from ⟨i,hi,j,hj,he,rfl⟩)
      refine ⟨(z.1 ||| 1 <<< i,z.2 ||| 1 <<< j),mem_advance.mpr (Or.inr ⟨z,hz,_,hw,rfl⟩),?_,?_⟩
      · exact extend_spec hl hi hpi (by omega)
      · exact extend_spec hr hj hpj (by omega)
    · exact ⟨z,mem_advance.mpr (Or.inl hz),skip_spec hl h,skip_spec hr (fun h' => h (hm.mpr h'))⟩
end E931Masks
namespace E931Masks
open Finset

abbrev largePrimes := E931PrimeCoverage.largePrimes
abbrev separated := E931FilterBridge.separated

def raw (a b d : Nat) := largePrimes.foldl (fun s p => advance s (edges a b d p)) [(0,0)]
def pairs (a b d : Nat) := (raw a b d).filter (fun z =>
  separated (z.1 ^^^ ((Nat.shiftLeft 1 a) - 1)) && separated (z.2 ^^^ ((Nat.shiftLeft 1 b) - 1)))

private theorem fold_bounded {a b d : Nat} (ps : List Nat) (s : List Mask)
    (hs : ∀ z ∈ s, E931RawMaskBounds.Bounded a b z) :
    ∀ z ∈ ps.foldl (fun s p => advance s (edges a b d p)) s, E931RawMaskBounds.Bounded a b z := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    apply ih
    apply E931RawMaskBounds.advance_bounded hs
    intro z hz
    obtain ⟨i, hi, j, hj, _, rfl⟩ := mem_edges.mp hz
    change 1 <<< i < 2^a ∧ 1 <<< j < 2^b
    simp only [Nat.shiftLeft_eq, one_mul]
    exact ⟨Nat.pow_lt_pow_right (by norm_num) hi, Nat.pow_lt_pow_right (by norm_num) hj⟩

private theorem indexed {p n a : Nat} : (∃ i<a, p∣n+1+i) ↔ ∃ i∈Icc 1 a, p∣n+i := by
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨1+i, mem_Icc.mpr ⟨by omega,by omega⟩,by simpa only [Nat.add_assoc] using hp⟩
  · rintro ⟨i,hi,hp⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact ⟨i-1,by omega,by rwa [show n+1+(i-1)=n+i by omega]⟩

private theorem large_props : ∀ p ∈ largePrimes, p.Prime ∧ 101 ≤ p ∧ p ≤ 197 := by decide +kernel

/-- A bounded geometry lacking a close smooth pair produces a *filtered* mask
whose bits in both blocks record the actual large prime divisors. -/
theorem actualPair {n d a b : Nat} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 8) (hd : 101 ≤ d) (hu : d+b ≤ 198)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors)
    (noHit : E931NoHitRestrict.NoHit n (n+d+b)) :
    ∃ z ∈ pairs a b d, (∀ k<a, z.1.testBit k = true ↔ ∃ p∈largePrimes, p∣n+1+k) ∧
      (∀ k<b, z.2.testBit k = true ↔ ∃ p∈largePrimes, p∣n+d+1+k) := by
  have hm (p : Nat) (hp : p.Prime) : (∃ i<a, p∣n+1+i) ↔ ∃ j<b, p∣n+d+1+j :=
    indexed.trans ((E931OccurrenceMatching.matching hp blocks).trans indexed.symm)
  obtain ⟨z,hz,hl,hr⟩ := actualMask largePrimes hd hab ha hu (fun p hp => (large_props p hp).2)
    (fun p hp => hm p (large_props p hp).1)
  have hbound := fold_bounded (a:=a) (b:=b) (d:=d) largePrimes [(0,0)] (by
    intro z hz; simp only [List.mem_singleton] at hz; subst z; constructor <;> positivity) z hz
  have hcovR (j : Nat) (hj : j<b) : E931UnsetSmooth.Covered largePrimes (n+d+1+j) := by
    intro p hprime hdiv
    exact E931PrimeCoverage.coverage (by omega) (j:=1+j) (mem_Icc.mpr ⟨by omega,by omega⟩) blocks hd hu hprime (by simpa only [Nat.add_assoc] using hdiv)
  have hcovL (i : Nat) (hi : i<a) : E931UnsetSmooth.Covered largePrimes (n+1+i) := by
    intro p hprime hdiv
    obtain ⟨j,hj,hdiv'⟩ := (hm p hprime).mp ⟨i,hi,hdiv⟩
    exact hcovR j hj p hprime hdiv'
  have sepL := E931FilterBridge.separated_of_no_smooth_pair ha hbound.1
    (fun k hk => E931UnsetSmooth.unset_smooth hl (hcovL k hk) hk)
    (E931NoHitRestrict.left_no_close (a:=a) (by omega) noHit)
  have rno : ¬ ∃ i j : Nat, (i < j) ∧ (j < b) ∧ (j ≤ i+2) ∧
      E931FilterBridge.Smooth (n+d+1+i) ∧ E931FilterBridge.Smooth (n+d+1+j) := by
    exact E931NoHitRestrict.right_no_close (a:=b) hb noHit
  have sepR := E931FilterBridge.separated_of_no_smooth_pair (hab.trans ha) hbound.2
    (fun k hk => E931UnsetSmooth.unset_smooth hr (hcovR k hk) hk) rno
  exact ⟨z, List.mem_filter.mpr ⟨hz, by simpa only [Bool.and_eq_true] using And.intro sepL sepR⟩,hl,hr⟩
end E931Masks

namespace E931Masks
structure MaskRow where
  a : Nat
  b : Nat
  d : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def slab (a : Nat) : List MaskRow :=
    (List.range (a - 2)).flatMap (fun bb =>
      let b := bb + 3
      (List.range (98 - b)).flatMap (fun dd =>
        let d := dd + 101
        (pairs a b d).map (fun z => { a := a, b := b, d := d, left := z.1, right := z.2 })))

def actual : List MaskRow := (List.range 6).flatMap (fun aa => slab (aa+3))

def expected : List MaskRow := [
  ⟨3, 3, 101, 3, 6⟩,
  ⟨3, 3, 102, 3, 3⟩,
  ⟨3, 3, 102, 6, 6⟩,
  ⟨3, 3, 103, 6, 3⟩,
  ⟨3, 3, 105, 5, 5⟩,
  ⟨3, 3, 107, 3, 6⟩,
  ⟨3, 3, 108, 3, 3⟩,
  ⟨3, 3, 108, 6, 6⟩,
  ⟨3, 3, 109, 6, 3⟩,
  ⟨3, 3, 111, 5, 5⟩,
  ⟨3, 3, 129, 5, 5⟩,
  ⟨3, 3, 137, 3, 6⟩,
  ⟨3, 3, 138, 3, 3⟩,
  ⟨3, 3, 138, 6, 6⟩,
  ⟨3, 3, 139, 6, 3⟩,
  ⟨3, 3, 149, 3, 6⟩,
  ⟨3, 3, 150, 3, 3⟩,
  ⟨3, 3, 150, 6, 6⟩,
  ⟨3, 3, 151, 6, 3⟩,
  ⟨3, 3, 165, 5, 5⟩,
  ⟨3, 3, 179, 3, 6⟩,
  ⟨3, 3, 180, 3, 3⟩,
  ⟨3, 3, 180, 6, 6⟩,
  ⟨3, 3, 181, 6, 3⟩,
  ⟨3, 3, 191, 3, 6⟩,
  ⟨3, 3, 192, 3, 3⟩,
  ⟨3, 3, 192, 6, 6⟩,
  ⟨3, 3, 193, 6, 3⟩,
  ⟨3, 3, 195, 5, 5⟩,
  ⟨4, 3, 102, 6, 6⟩,
  ⟨4, 3, 103, 6, 3⟩,
  ⟨4, 3, 108, 6, 6⟩,
  ⟨4, 3, 109, 6, 3⟩,
  ⟨4, 3, 138, 6, 6⟩,
  ⟨4, 3, 139, 6, 3⟩,
  ⟨4, 3, 150, 6, 6⟩,
  ⟨4, 3, 151, 6, 3⟩,
  ⟨4, 3, 180, 6, 6⟩,
  ⟨4, 3, 181, 6, 3⟩,
  ⟨4, 3, 192, 6, 6⟩,
  ⟨4, 3, 193, 6, 3⟩,
  ⟨4, 4, 102, 6, 6⟩,
  ⟨4, 4, 104, 13, 11⟩,
  ⟨4, 4, 106, 11, 13⟩,
  ⟨4, 4, 108, 6, 6⟩,
  ⟨4, 4, 110, 13, 11⟩,
  ⟨4, 4, 138, 6, 6⟩,
  ⟨4, 4, 150, 6, 6⟩,
  ⟨4, 4, 180, 6, 6⟩,
  ⟨4, 4, 192, 6, 6⟩,
  ⟨4, 4, 194, 13, 11⟩,
  ⟨5, 4, 104, 13, 11⟩,
  ⟨5, 4, 107, 22, 13⟩,
  ⟨5, 4, 110, 13, 11⟩,
  ⟨5, 4, 194, 13, 11⟩,
  ⟨5, 5, 103, 13, 22⟩,
  ⟨5, 5, 105, 27, 27⟩,
  ⟨5, 5, 107, 22, 13⟩,
  ⟨5, 5, 109, 13, 22⟩,
  ⟨5, 5, 193, 13, 22⟩,
  ⟨6, 5, 105, 27, 27⟩,
  ⟨6, 5, 106, 54, 27⟩,
  ⟨6, 6, 104, 27, 54⟩,
  ⟨6, 6, 105, 27, 27⟩,
  ⟨6, 6, 105, 54, 54⟩,
  ⟨6, 6, 106, 54, 27⟩,
  ⟨6, 6, 108, 45, 45⟩,
  ⟨7, 5, 106, 54, 27⟩,
  ⟨7, 6, 105, 54, 54⟩,
  ⟨7, 6, 106, 54, 27⟩,
  ⟨7, 7, 105, 54, 54⟩,
  ⟨7, 7, 107, 109, 91⟩,
  ⟨8, 7, 107, 109, 91⟩,
  ⟨8, 8, 106, 109, 182⟩
]

private abbrev MaskType := Nat × Nat
private def merge2 (z e : MaskType) : MaskType := (z.1 ||| e.1, z.2 ||| e.2)

/-- Only one right-hand index can match a fixed left index. -/
private def ed2 (a b d p : Nat) : List MaskType :=
  if p+a ≤ d ∨ d+b ≤ p then [] else
  (List.range a).filterMap fun i => if d ≤ p+i && p+i < d+b then some (1<<<i,1<<<(p+i-d)) else none

private lemma med2 {a b d p : Nat} {e : MaskType} : e∈ed2 a b d p ↔ e∈edges a b d p := by
  simp only [ed2, edges, List.mem_filterMap, List.mem_flatMap, List.mem_range]
  split_ifs with h
  · simp only [List.not_mem_nil, false_iff]
    intro ⟨i,hi,j,hj,hw⟩
    have hne : d+j≠p+i := by omega
    simp [hne] at hw
  · simp only [List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨i,hi,hw⟩
      split_ifs at hw with H
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at H
        refine ⟨i,hi,p+i-d,by omega,?_⟩
        simpa [show d+(p+i-d)=p+i by omega] using hw
    · rintro ⟨i,hi,j,hj,hw⟩
      split_ifs at hw with H
      · refine ⟨i,hi,?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [if_pos (by omega),show p+i-d=j by omega]
        exact hw

private def active2 (a b d : Nat) : List (List MaskType) :=
  largePrimes.filterMap fun p => match ed2 a b d p with | [] => none | es => some es

private def dfs (ok : MaskType → Bool) : List (List MaskType) → MaskType → List MaskType
| [], z => if ok z then [z] else []
| es::ps, z => (dfs ok ps z) ++ es.flatMap fun e => dfs ok ps (merge2 z e)

private lemma visit (ok : MaskType → Bool) (a b d : Nat) (ps : List Nat) (s : List MaskType) (z : MaskType) :
    z ∈ (ps.foldl (fun acc p => advance acc (edges a b d p)) s).filter ok ↔
    ∃ y ∈ s, z ∈ dfs ok (ps.filterMap (fun p => match ed2 a b d p with | [] => none | es => some es)) y := by
  induction ps generalizing s with
  | nil =>
    simp only [List.foldl_nil, List.mem_filter, List.filterMap_nil, dfs]
    constructor
    · rintro ⟨hz,ho⟩; exact ⟨z,hz,by simp [ho]⟩
    · rintro ⟨y,hy,h⟩; split_ifs at h with H <;> simp_all
  | cons p ps ih =>
    rw [List.foldl_cons, ih, List.filterMap_cons]
    simp only [advance, List.mem_append, List.mem_flatMap, List.mem_map]
    cases he : ed2 a b d p with
    | nil =>
      simp only [Option.elim, Option.elimM] <;> constructor
      · rintro ⟨u, hu|⟨x,hx,e,he',rfl⟩,hz⟩
        · exact ⟨u,hu,hz⟩
        · have h := med2.mpr he'; rw [he] at h; contradiction
      · rintro ⟨x,hx,hz⟩; exact ⟨x,Or.inl hx,hz⟩
    | cons w ws =>
      simp only [dfs, List.mem_append, List.mem_flatMap]
      constructor
      · rintro ⟨u,hu|⟨x,hx,e,he',rfl⟩,hz⟩
        · exact ⟨u,hu,Or.inl hz⟩
        · exact ⟨x,hx,Or.inr ⟨e,he ▸ med2.mpr he',hz⟩⟩
      · rintro ⟨x,hx,hz|⟨e,he',hz⟩⟩
        · exact ⟨x,Or.inl hx,hz⟩
        · exact ⟨merge2 x e, Or.inr ⟨x,hx,e,med2.mp (he.symm ▸ he'),rfl⟩,hz⟩

private def p2 (a b d : Nat) := dfs (fun z => separated (z.1 ^^^ ((Nat.shiftLeft 1 a)-1)) && separated (z.2 ^^^ ((Nat.shiftLeft 1 b)-1))) (active2 a b d) (0,0)
private lemma mp2 {a b d : Nat} {z : MaskType} : z∈pairs a b d ↔ z∈p2 a b d := by
  simpa only [pairs,raw,p2,active2,List.mem_singleton,exists_eq_left] using visit (fun z => separated (z.1 ^^^ ((Nat.shiftLeft 1 a)-1)) && separated (z.2 ^^^ ((Nat.shiftLeft 1 b)-1))) a b d largePrimes [(0,0)] z


private def weight : Nat → Nat → Nat
| 0,_ => 0
| k+1,m => m%2 + weight k (m/2)

private theorem pushWeight : ∀ m : Fin 256, ∀ i : Fin 8,
    (m.val ||| (1 <<< i.val)) < 256 ∧
    weight 8 (m.val ||| (1 <<< i.val)) ≤ weight 8 m.val + 1 := by decide +kernel

private def need (a : Nat) := a - (a+2)/3
private theorem minWeight : ∀ a : Fin 9, ∀ m : Fin 256,
    separated (m.val ^^^ ((Nat.shiftLeft 1 a.val)-1)) = true → need a.val ≤ weight 8 m.val := by decide +kernel

private def cut (ok : MaskType → Bool) : List (List MaskType) → Nat → Nat → MaskType → List MaskType
| [], _, _, z => if ok z then [z] else []
| es::ps, slots, req, z => if slots < req then [] else
    cut ok ps (slots-1) req z ++ es.flatMap fun e => cut ok ps (slots-1) (req-1) (merge2 z e)

private def singles (es : List (List MaskType)) :=
  ∀ l∈es, ∀ e∈l, ∃ i : Fin 8, e.1 = 1 <<< i.val

private theorem budget (ok : MaskType → Bool) (a : Nat)
    (ho : ∀ z : MaskType, z.1<256 → ok z=true → need a ≤ weight 8 z.1) (es : List (List MaskType))
    (he : singles es) {z out : MaskType} (hb : z.1<256) (hz : out∈dfs ok es z) :
    need a ≤ weight 8 z.1 + es.length := by
  induction es generalizing z with
  | nil =>
    simp only [dfs] at hz
    split_ifs at hz with h
    · simpa only [List.length_nil,Nat.add_zero] using ho z hb h
    · simp at hz
  | cons es ps ih =>
    have hp : singles ps := fun l hl e h => he l (List.mem_cons_of_mem _ hl) e h
    simp only [dfs,List.mem_append,List.mem_flatMap] at hz
    rcases hz with h|⟨e,hE,h⟩
    · have := ih hp hb h; simp only [List.length_cons]; omega
    · obtain ⟨i,hi⟩ := he _ (List.mem_cons_self ..) e hE
      have hu := pushWeight ⟨z.1,hb⟩ i
      have hl : (merge2 z e).1 = z.1 ||| (1<<<i.val) := by simp [merge2,hi]
      have := ih hp (z:=merge2 z e) (hl ▸ hu.1) h
      rw [hl] at this
      have inc : weight 8 (z.1 ||| (1<<<i.val)) ≤ weight 8 z.1 + 1 := hu.2
      simp only [List.length_cons]; omega

private theorem cut_spec (ok : MaskType → Bool) (a : Nat)
    (ho : ∀ z : MaskType, z.1<256 → ok z=true → need a ≤ weight 8 z.1)
    (es : List (List MaskType)) (he : singles es) {z out : MaskType} (hb : z.1<256)
    (k req : Nat) (hk : k=es.length) (hr : req+weight 8 z.1 ≤ need a ∨ req=0) :
    out ∈ cut ok es k req z ↔ out ∈ dfs ok es z := by
  induction es generalizing z k req with
  | nil => rfl
  | cons es ps ih =>
    have hp : singles ps := fun l hl e h => he l (List.mem_cons_of_mem _ hl) e h
    have hs : k-1 = ps.length := by simp [hk]
    rw [cut]; split_ifs with short
    · simp only [List.not_mem_nil,false_iff]
      intro hh
      have h := budget ok a ho _ he hb hh
      omega
    · simp only [dfs, List.mem_append,List.mem_flatMap,ih hp hb (k-1) req hs hr]
      have step (e : MaskType) (he' : e∈es) :
          out ∈ cut ok ps (k-1) (req-1) (merge2 z e) ↔ out ∈ dfs ok ps (merge2 z e) := by
        obtain ⟨i,hi⟩ := he _ (List.mem_cons_self ..) e he'
        have hu := pushWeight ⟨z.1,hb⟩ i
        have hl : (merge2 z e).1 = z.1 ||| (1<<<i.val) := by simp [merge2,hi]
        apply ih hp (hl ▸ hu.1) _ _ hs
        have inc : weight 8 (z.1 ||| (1<<<i.val)) ≤ weight 8 z.1 + 1 := hu.2
        rw [hl]; omega
      constructor <;> rintro (h|⟨e,hm,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e,hm,(step e hm).mp h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e,hm,(step e hm).mpr h⟩

private def ok2 (a b : Nat) (z : MaskType) := separated (z.1 ^^^ ((Nat.shiftLeft 1 a)-1)) && separated (z.2 ^^^ ((Nat.shiftLeft 1 b)-1))
private def pruned2 (a b d : Nat) :=
  let es := active2 a b d
  if a≤8 then cut (ok2 a b) es es.length (need a) (0,0) else p2 a b d

private lemma mp3 {a b d : Nat} {z : MaskType} : z∈pairs a b d ↔ z∈pruned2 a b d := by
  rw [mp2,pruned2]; split_ifs with ha
  · symm; apply cut_spec (a:=a)
    · intro v hv ho
      change (separated _ && separated _) = true at ho
      simp only [Bool.and_eq_true] at ho
      exact minWeight ⟨a,by omega⟩ ⟨v.1,hv⟩ ho.1
    · intro l hl e he
      obtain ⟨p,_,h⟩ := List.mem_filterMap.mp hl
      cases hp : ed2 a b d p with
      | nil => simp [hp] at h
      | cons w ws =>
        simp only [hp,Option.some.injEq] at h
        subst l
        have hedge : e∈edges a b d p := med2.mp (hp ▸ he)
        simp only [edges,List.mem_flatMap,List.mem_range,List.mem_filterMap] at hedge
        obtain ⟨i,hi,j,_,h⟩ := hedge
        split_ifs at h with heq
        simp only [Option.some.injEq] at h
        exact ⟨⟨i,by omega⟩, congrArg Prod.fst h.symm⟩
    · decide
    · rfl
    · exact Or.inl (by simp [weight])
  · rfl

private def rows2 := (List.range 6).flatMap fun aa =>
  let a := aa+3
  (List.range (a-2)).flatMap fun bb =>
    let b := bb+3
    (List.range (98-b)).flatMap fun dd =>
      let d := dd+101
      (pruned2 a b d).map fun z => (⟨a,b,d,z.1,z.2⟩ : MaskRow)

private lemma rows2_correct : actual.toFinset = rows2.toFinset := by
  ext r
  simp only [List.mem_toFinset, actual, slab, rows2, List.mem_flatMap, List.mem_map, mp3]

theorem exact_rows : actual.toFinset = expected.toFinset := by
  rw [rows2_correct]
  decide +kernel

theorem mem_expected_of_mem_pairs {a b d : Nat} {z : Nat × Nat} (ha : 3 ≤ a) (hba : b ≤ a)
    (hb : 3 ≤ b) (h8 : a ≤ 8) (hd : 101 ≤ d) (hdb : d + b ≤ 198)
    (hz : z ∈ pairs a b d) :
    (⟨a, b, d, z.1, z.2⟩ : MaskRow) ∈ expected := by
  have hrow : (⟨a, b, d, z.1, z.2⟩ : MaskRow) ∈ actual := by
    unfold actual
    simp only [List.mem_flatMap]
    refine ⟨a - 3, ?_, ?_⟩
    · simp only [List.mem_range]
      omega
    · rw [show a - 3 + 3 = a by omega]
      simp only [slab, List.mem_flatMap]
      refine ⟨b - 3, List.mem_range.mpr (by omega), ?_⟩
      rw [show b - 3 + 3 = b by omega]
      refine ⟨d - 101, List.mem_range.mpr (by omega), ?_⟩
      rw [show d - 101 + 101 = d by omega]
      exact List.mem_map.mpr ⟨z, hz, rfl⟩
  apply List.mem_toFinset.mp
  rw [← exact_rows]
  exact List.mem_toFinset.mpr hrow

end E931Masks



/- A bounded-span consequence toward the second bounded geometry hypothesis of
Erdős 931's prime-between-blocks variant. The shared-divisor/cross-difference
argument is used by Venkat and in the merged R1.H2.R1 reduction. -/
namespace E931Geometry
open Finset

def smooth (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100

def pool (lo hi : ℕ) := (Icc (max 101 lo) (min 197 hi)).filter Nat.Prime

private lemma window {n d a b W : ℕ} (had : a ≤ d) (hW : W ≤ a) (hW' : W ≤ 100)
    (hs : d+b ≤ 198)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors)
    (hun : (W+2)/3 + (pool (d+1-W) (d+b-1)).card < W) :
    ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ smooth x ∧ smooth y := by
  classical
  by_contra no
  let good := fun i => smooth (n+1+i)
  have hgood : ((range W).filter good).card ≤ (range ((W+2)/3)).card := by
    apply card_le_card_of_injOn (fun i => i/3)
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (show i / 3 < (W+2)/3 by omega)
    · intro i hi j hj he
      obtain ⟨hi, hgi⟩ := mem_filter.mp hi
      obtain ⟨hj, hgj⟩ := mem_filter.mp hj
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      change i / 3 = j / 3 at he
      rcases lt_trichotomy i j with h | h | h
      · exact (no ⟨_, _, by omega, by omega, by omega, by omega, hgi, hgj⟩).elim
      · exact h
      · exact (no ⟨_, _, by omega, by omega, by omega, by omega, hgj, hgi⟩).elim
  let bad := (range W).filter fun i => ¬good i
  have chooseBad (i : ℕ) (hi : i ∈ bad) : ∃ p ∈ pool (d+1-W) (d+b-1), p ∣ n+1+i := by
    have hn := (mem_filter.mp hi).2
    change ¬ ∀ p : ℕ, p.Prime → p ∣ n+1+i → p ≤ 100 at hn
    push_neg at hn
    obtain ⟨p,hp,hpi,hbig⟩ := hn
    have hil := mem_range.mp (mem_filter.mp hi).1
    have hleft : p ∈ (∏ k ∈ Icc 1 a, (n+k)).primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp, ?_, prod_ne_zero_iff.mpr (fun k hk => by have := (mem_Icc.mp hk).1; omega)⟩
      apply dvd_trans (b := n+(1+i)) (by simpa [Nat.add_assoc] using hpi)
      exact dvd_prod_of_mem (fun k => n+k) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [blocks] at hleft
    obtain ⟨j,hj,hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp hleft).2.1
    obtain ⟨hj₁,hjb⟩ := mem_Icc.mp hj
    have hdiv := Nat.dvd_sub hpj hpi
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : n+d+j-(n+1+i) ≠ 0) hdiv (by omega)
    refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩,hpi⟩
  let f (i : ℕ) := if hi : i ∈ bad then (chooseBad i hi).choose else 0
  have spec {i} (hi : i ∈ bad) : f i ∈ pool (d+1-W) (d+b-1) ∧ f i ∣ n+1+i := by
    simpa [f, hi] using (chooseBad i hi).choose_spec
  have hbad : bad.card ≤ (pool (d+1-W) (d+b-1)).card := by
    apply card_le_card_of_injOn f (fun i hi => (spec hi).1)
    intro i hi j hj he
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hp := (mem_Icc.mp (mem_filter.mp (spec hi).1).1).1
    have pi := (spec hi).2
    have pj := (spec hj).2
    rw [← he] at pj
    rcases lt_trichotomy i j with h | h | h
    · have := Nat.le_of_dvd (by omega : 0 < (n+1+j)-(n+1+i)) (Nat.dvd_sub pj pi)
      omega
    · exact h
    · have := Nat.le_of_dvd (by omega : 0 < (n+1+i)-(n+1+j)) (Nat.dvd_sub pi pj)
      omega
  have tot := card_filter_add_card_filter_not (s := range W) good
  change ((range W).filter good).card + bad.card = (range W).card at tot
  rw [card_range] at tot hgood
  omega

/-- Already 32 terms in the earlier block guarantee close 100-smooth neighbors,
without an exhaustive search over starting n, Pell cases, or smooth integers. -/
theorem wide_first {n d a b : ℕ} (had : a ≤ d) (ha : 32 ≤ a) (hs : d+b ≤ 198)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors) :
    ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ smooth x ∧ smooth y := by
  apply window had ha (by decide) hs blocks
  have hh : (pool (d+1-32) (d+b-1)).card ≤ (pool 0 197).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩
  have h : (pool 0 197).card = 20 := by decide +kernel
  omega

private lemma box (a d l u k : ℕ) (hl : l ≤ d+1-a) (hu : d+a-1 ≤ u)
    (hc : (pool l u).card = k) (hk : (a+2)/3+k < a) :
    (a+2)/3+(pool (d+1-a) (d+a-1)).card < a := by
  have hsub : (pool (d+1-a) (d+a-1)).card ≤ (pool l u).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩
  omega

private theorem profile (a d : ℕ) (ha : 9 ≤ a) (ha' : a < 32) (hd : 101 ≤ d) (hd' : d ≤ 195) :
    (a+2)/3+(pool (d+1-a) (d+a-1)).card < a := by
  by_cases h₁ : a ≤ 11
  · rcases (show d≤116 ∨ (117≤d ∧ d≤126) ∨ (127≤d ∧ d≤140) ∨ (141≤d ∧ d≤146) ∨ (147≤d ∧ d≤152) ∨ (153≤d ∧ d≤162) ∨ (163≤d ∧ d≤170) ∨ (171≤d ∧ d≤180) ∨ (181≤d ∧ d≤186) ∨ 187≤d by omega) with h|h|h|h|h|h|h|h|h|h
    · exact box a d 91 126 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 107 136 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 117 150 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 131 156 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 137 162 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 143 172 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 153 180 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 161 190 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 171 196 5 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 177 205 5 (by omega) (by omega) (by decide +kernel) (by omega)
  by_cases h₂ : a ≤ 14
  · rcases (show d≤123 ∨ (124≤d ∧ d≤143) ∨ (144≤d ∧ d≤153) ∨ (154≤d ∧ d≤167) ∨ (168≤d ∧ d≤179) ∨ 180≤d by omega) with h|h|h|h|h|h
    · exact box a d 88 136 7 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 111 156 7 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 131 166 7 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 141 180 7 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 155 192 7 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 167 208 7 (by omega) (by omega) (by decide +kernel) (by omega)
  by_cases h₃ : a ≤ 20
  · rcases (show d≤129 ∨ (130≤d ∧ d≤147) ∨ (148≤d ∧ d≤159) ∨ (160≤d ∧ d≤173) ∨ 174≤d by omega) with h|h|h|h|h
    · exact box a d 82 148 9 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 111 166 9 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 129 178 9 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 141 192 9 (by omega) (by omega) (by decide +kernel) (by omega)
    · exact box a d 155 214 9 (by omega) (by omega) (by decide +kernel) (by omega)
  rcases (show d≤136 ∨ (137≤d ∧ d≤148) ∨ (149≤d ∧ d≤162) ∨ 163≤d by omega) with h|h|h|h
  · exact box a d 71 166 13 (by omega) (by omega) (by decide +kernel) (by omega)
  · exact box a d 107 178 13 (by omega) (by omega) (by decide +kernel) (by omega)
  · exact box a d 119 192 13 (by omega) (by omega) (by decide +kernel) (by omega)
  · exact box a d 133 225 13 (by omega) (by omega) (by decide +kernel) (by omega)

/-- Only first-block lengths 3 through 8 can remain in the canonical bounded-span step. -/
theorem nine_first {n d a b : ℕ} (had : a ≤ d) (ha : 9 ≤ a) (hd : 100 < d)
    (hb : 3 ≤ b) (hba : b ≤ a) (hs : d+b ≤ 198)
    (blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors) :
    ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ smooth x ∧ smooth y := by
  by_cases hw : 32 ≤ a
  · exact wide_first had hw hs blocks
  apply window had (Nat.le_refl a) (by omega) hs blocks
  have h := profile a d ha (by omega) (by omega) (by omega)
  have hsub : (pool (d+1-a) (d+b-1)).card ≤ (pool (d+1-a) (d+a-1)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩,hp⟩
  omega

end E931Geometry

/- Splice after the existing E931Masks.MaskRow, largePrimes, expected declarations.
   This file specifies the missing replay obligation. It does not prove it. -/
namespace E931Masks

/-- One actual start n realizes this particular row. Offsets in the products
are 1-based; bits are 0-based, exactly as in `actualMask`. -/
def Realizes (r : MaskRow) (n : ℕ) : Prop :=
  (∏ i ∈ Finset.Icc 1 r.a, (n + i)).primeFactors =
    (∏ j ∈ Finset.Icc 1 r.b, (n + r.d + j)).primeFactors ∧
  (∀ i < r.a, r.left.testBit i = true ↔ ∃ p ∈ largePrimes, p ∣ n + 1 + i) ∧
  (∀ j < r.b, r.right.testBit j = true ↔ ∃ p ∈ largePrimes, p ∣ n + r.d + 1 + j)

/-- The arithmetic child that is still OPEN. A concrete row checker must prove
this for ALL n, not only n below its finite search bound. -/
def ResidualElimination : Prop :=
  ∀ r ∈ expected.toFinset, ∀ n : ℕ, ¬ Realizes r n

/-- Consumer only: the first argument must be supplied by the arithmetic replay. -/
theorem consumeResidual (replay : ResidualElimination) {a b d n : ℕ} {z : ℕ × ℕ}
    (hrow : (⟨a,b,d,z.1,z.2⟩ : MaskRow) ∈ expected.toFinset)
    (hblocks : (∏ i ∈ Finset.Icc 1 a, (n+i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 b, (n+d+j)).primeFactors)
    (hl : ∀ i < a, z.1.testBit i = true ↔ ∃ p ∈ largePrimes, p ∣ n+1+i)
    (hr : ∀ j < b, z.2.testBit j = true ↔ ∃ p ∈ largePrimes, p ∣ n+d+1+j) : False :=
  replay _ hrow n ⟨hblocks, hl, hr⟩

end E931Masks

namespace E931Masks
open Finset

/-- Every counterexample to bounded H2, including widths above the finite mask range,
necessarily realizes a row of the literal 74-entry certificate at the same start n. -/
theorem sourceToRow {n d a b : ℕ} (hb : 3≤b) (hba:b≤a) (had:a≤d)
    (heq : (∏ i ∈ Icc 1 a,(n+i)).primeFactors = (∏ j ∈ Icc 1 b,(n+d+j)).primeFactors)
    (hd : 100<d) (hu : d+b≤198) (noHit : E931NoHitRestrict.NoHit n (n+d+b)) :
    ∃ r∈expected.toFinset, r.a=a ∧ r.b=b ∧ r.d=d ∧ Realizes r n := by
  by_cases ha : 9≤a
  · exact (noHit (E931Geometry.nine_first had ha hd hb hba hu heq)).elim
  · obtain ⟨z,hz,hl,hr⟩ := actualPair (by omega) hba (by omega) hd hu heq noHit
    have hrow := mem_expected_of_mem_pairs (hb.trans hba) hba hb (by omega) hd hu hz
    exact ⟨_,List.mem_toFinset.mpr hrow,rfl,rfl,rfl,heq,hl,hr⟩
end E931Masks

namespace E931Forced
open E931Masks
abbrev Triple := Nat × Nat × Nat

def geom (r : MaskRow) : List Triple := (List.range r.a).flatMap fun i => (List.range r.b).filterMap fun j =>
  let p := r.d+j-i
  if r.left.testBit i && r.right.testBit j && largePrimes.contains p then some (p,i,j) else none

def single (s : List Triple) (x : Triple) : Bool := s.all fun y => decide (y.2.1 = x.2.1 → y=x)
def cut (s : List Triple) : List Triple := s.filter fun x => s.all fun y =>
  decide (single s y = true → x.1=y.1 → x.2.1=y.2.1)

theorem single_iff {s : List Triple} {x : Triple} : single s x = true ↔ ∀ y∈s, y.2.1=x.2.1 → y=x := by simp only [single, List.all_eq_true, decide_eq_true_eq]

theorem prune {s : List Triple} {A : Triple → Prop}
    (sub : ∀ x, A x → x∈s) (cover : ∀ x∈s, ∃ y, A y ∧ y.2.1=x.2.1)
    (uniq : ∀ x y, A x → A y → x.1=y.1 → x.2.1=y.2.1) : ∀ x, A x → x∈cut s := by
  intro x hx
  simp only [cut, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  refine ⟨sub x hx, ?_⟩
  intro y hy hs hp
  obtain ⟨z,hz,hi⟩ := cover y hy
  have := (single_iff.mp hs) z (sub z hz) hi
  subst z
  exact uniq x y hx hz hp

def valid (r : MaskRow) (base : List Triple) : Bool :=
  let s := cut (geom r)
  (s.all (single s)) && decide (s.toFinset = base.toFinset)

theorem certified {r : MaskRow} {base : List Triple} {A : Triple → Prop}
    (sub : ∀ x, A x → x∈geom r) (cover : ∀ x∈geom r, ∃ y, A y ∧ y.2.1=x.2.1)
    (uniq : ∀ x y, A x → A y → x.1=y.1 → x.2.1=y.2.1)
    (check : valid r base = true) : ∀ x, A x ↔ x∈base := by
  have hp := prune sub cover uniq
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at check
  intro x
  have eqm : x ∈ cut (geom r) ↔ x∈base := by simpa using (Finset.ext_iff.mp check.2 x)
  refine ⟨fun hx => eqm.mp (hp x hx), ?_⟩
  intro hx
  have hx' := eqm.mpr hx
  obtain ⟨y,hy,hi⟩ := cover x (List.mem_of_mem_filter hx')
  have e := single_iff.mp (check.1 x hx') y (hp y hy) hi
  exact e ▸ hy

def Active (r : MaskRow) (n : Nat) (t : Triple) : Prop :=
  t.1∈largePrimes ∧ t.2.1<r.a ∧ t.2.2<r.b ∧ t.1 ∣ n+1+t.2.1 ∧ t.1 ∣ n+r.d+1+t.2.2

private theorem primeList : ∀ p ∈ largePrimes, p.Prime ∧ 101≤p ∧ p≤197 := by decide +kernel

private theorem match0 {r : MaskRow} {n p : Nat} (hr : Realizes r n) (hp : p∈largePrimes) :
    (∃ i<r.a, p∣n+1+i) ↔ ∃ j<r.b, p∣n+r.d+1+j := by
  have h := E931OccurrenceMatching.matching (primeList p hp).1 hr.1
  constructor
  · rintro ⟨i,hi,hpi⟩
    obtain ⟨j,hj,hpj⟩ := h.mp ⟨1+i, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [Nat.add_assoc] using hpi⟩
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1,by omega,by rwa [show n+r.d+1+(j-1)=n+r.d+j by omega]⟩
  · rintro ⟨j,hj,hpj⟩
    obtain ⟨i,hi,hpi⟩ := h.mpr ⟨1+j, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [Nat.add_assoc] using hpj⟩
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
    exact ⟨i-1,by omega,by rwa [show n+1+(i-1)=n+i by omega]⟩

theorem geom_mem {r : MaskRow} {p i j : Nat} : (p,i,j) ∈ geom r ↔
    i<r.a ∧ j<r.b ∧ r.left.testBit i=true ∧ r.right.testBit j=true ∧ p∈largePrimes ∧ p=r.d+j-i := by
  simp [geom, List.mem_flatMap, List.mem_filterMap, apply_ite]
  aesop

theorem exact_assignment {r : MaskRow} {base : List Triple} {n : Nat} (hr : Realizes r n)
    (hd : 101≤r.d) (ha : r.a≤8) (hu : r.d+r.b≤198) (hc : valid r base = true) :
    ∀ x, Active r n x ↔ x∈base := by
  apply certified (check := hc)
  · rintro ⟨p,i,j⟩ ⟨hp,hi,hj,hl,hr'⟩
    obtain ⟨_,hp1,hp2⟩ := primeList p hp
    change i<r.a at hi
    change j<r.b at hj
    change p ∣ n+1+i at hl
    change p ∣ n+r.d+1+j at hr'
    have h := E931Masks.offset_eq hp1 hp2 hd hu hi ha hj hl hr'
    exact geom_mem.mpr ⟨hi,hj,(hr.2.1 i hi).mpr ⟨p,hp,hl⟩,(hr.2.2 j hj).mpr ⟨p,hp,hr'⟩,hp,by omega⟩
  · rintro ⟨p,i,j⟩ hx
    obtain ⟨hi,_,hl,_,_,_⟩ := geom_mem.mp hx
    obtain ⟨q,hq,hqi⟩ := (hr.2.1 i hi).mp hl
    obtain ⟨k,hk,hqk⟩ := (match0 hr hq).mp ⟨i,hi,hqi⟩
    exact ⟨(q,i,k),⟨hq,hi,hk,hqi,hqk⟩,rfl⟩
  · rintro ⟨p,i,j⟩ ⟨q,k,l⟩ ⟨hp,hi,_,hdv,_⟩ ⟨_,hk,_,hdw,_⟩ h
    change p=q at h
    subst q
    have hge := (primeList p hp).2.1
    change i<r.a at hi
    change k<r.a at hk
    change i=k
    rcases lt_trichotomy i k with h|h|h
    · have hh := Nat.le_of_dvd (show 0<n+1+k-(n+1+i) by omega) (Nat.dvd_sub hdw hdv)
      omega
    · exact h
    · have hh := Nat.le_of_dvd (show 0<n+1+i-(n+1+k) by omega) (Nat.dvd_sub hdv hdw)
      omega

def rows : List (MaskRow × List Triple) := [
(⟨3,3,101,3,6⟩,[(101,1,1),(103,0,2)]),
(⟨3,3,102,3,3⟩,[(101,1,0),(103,0,1)]),
(⟨3,3,102,6,6⟩,[(101,2,1),(103,1,2)]),
(⟨3,3,103,6,3⟩,[(101,2,0),(103,1,1)]),
(⟨3,3,105,5,5⟩,[(103,2,0),(107,0,2)]),
(⟨3,3,107,3,6⟩,[(107,1,1),(109,0,2)]),
(⟨3,3,108,3,3⟩,[(107,1,0),(109,0,1)]),
(⟨3,3,108,6,6⟩,[(107,2,1),(109,1,2)]),
(⟨3,3,109,6,3⟩,[(107,2,0),(109,1,1)]),
(⟨3,3,111,5,5⟩,[(109,2,0),(113,0,2)]),
(⟨3,3,129,5,5⟩,[(127,2,0),(131,0,2)]),
(⟨3,3,137,3,6⟩,[(137,1,1),(139,0,2)]),
(⟨3,3,138,3,3⟩,[(137,1,0),(139,0,1)]),
(⟨3,3,138,6,6⟩,[(137,2,1),(139,1,2)]),
(⟨3,3,139,6,3⟩,[(137,2,0),(139,1,1)]),
(⟨3,3,149,3,6⟩,[(149,1,1),(151,0,2)]),
(⟨3,3,150,3,3⟩,[(149,1,0),(151,0,1)]),
(⟨3,3,150,6,6⟩,[(149,2,1),(151,1,2)]),
(⟨3,3,151,6,3⟩,[(149,2,0),(151,1,1)]),
(⟨3,3,165,5,5⟩,[(163,2,0),(167,0,2)]),
(⟨3,3,179,3,6⟩,[(179,1,1),(181,0,2)]),
(⟨3,3,180,3,3⟩,[(179,1,0),(181,0,1)]),
(⟨3,3,180,6,6⟩,[(179,2,1),(181,1,2)]),
(⟨3,3,181,6,3⟩,[(179,2,0),(181,1,1)]),
(⟨3,3,191,3,6⟩,[(191,1,1),(193,0,2)]),
(⟨3,3,192,3,3⟩,[(191,1,0),(193,0,1)]),
(⟨3,3,192,6,6⟩,[(191,2,1),(193,1,2)]),
(⟨3,3,193,6,3⟩,[(191,2,0),(193,1,1)]),
(⟨3,3,195,5,5⟩,[(193,2,0),(197,0,2)]),
(⟨4,3,102,6,6⟩,[(101,2,1),(103,1,2)]),
(⟨4,3,103,6,3⟩,[(101,2,0),(103,1,1)]),
(⟨4,3,108,6,6⟩,[(107,2,1),(109,1,2)]),
(⟨4,3,109,6,3⟩,[(107,2,0),(109,1,1)]),
(⟨4,3,138,6,6⟩,[(137,2,1),(139,1,2)]),
(⟨4,3,139,6,3⟩,[(137,2,0),(139,1,1)]),
(⟨4,3,150,6,6⟩,[(149,2,1),(151,1,2)]),
(⟨4,3,151,6,3⟩,[(149,2,0),(151,1,1)]),
(⟨4,3,180,6,6⟩,[(179,2,1),(181,1,2)]),
(⟨4,3,181,6,3⟩,[(179,2,0),(181,1,1)]),
(⟨4,3,192,6,6⟩,[(191,2,1),(193,1,2)]),
(⟨4,3,193,6,3⟩,[(191,2,0),(193,1,1)]),
(⟨4,4,102,6,6⟩,[(101,2,1),(103,1,2)]),
(⟨4,4,104,13,11⟩,[(101,3,0),(103,2,1),(107,0,3)]),
(⟨4,4,106,11,13⟩,[(103,3,0),(107,1,2),(109,0,3)]),
(⟨4,4,108,6,6⟩,[(107,2,1),(109,1,2)]),
(⟨4,4,110,13,11⟩,[(107,3,0),(109,2,1),(113,0,3)]),
(⟨4,4,138,6,6⟩,[(137,2,1),(139,1,2)]),
(⟨4,4,150,6,6⟩,[(149,2,1),(151,1,2)]),
(⟨4,4,180,6,6⟩,[(179,2,1),(181,1,2)]),
(⟨4,4,192,6,6⟩,[(191,2,1),(193,1,2)]),
(⟨4,4,194,13,11⟩,[(191,3,0),(193,2,1),(197,0,3)]),
(⟨5,4,104,13,11⟩,[(101,3,0),(103,2,1),(107,0,3)]),
(⟨5,4,107,22,13⟩,[(103,4,0),(107,2,2),(109,1,3)]),
(⟨5,4,110,13,11⟩,[(107,3,0),(109,2,1),(113,0,3)]),
(⟨5,4,194,13,11⟩,[(191,3,0),(193,2,1),(197,0,3)]),
(⟨5,5,103,13,22⟩,[(101,3,1),(103,2,2),(107,0,4)]),
(⟨5,5,105,27,27⟩,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]),
(⟨5,5,107,22,13⟩,[(103,4,0),(107,2,2),(109,1,3)]),
(⟨5,5,109,13,22⟩,[(107,3,1),(109,2,2),(113,0,4)]),
(⟨5,5,193,13,22⟩,[(191,3,1),(193,2,2),(197,0,4)]),
(⟨6,5,105,27,27⟩,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]),
(⟨6,5,106,54,27⟩,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]),
(⟨6,6,104,27,54⟩,[(101,4,1),(103,3,2),(107,1,4),(109,0,5)]),
(⟨6,6,105,27,27⟩,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]),
(⟨6,6,105,54,54⟩,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]),
(⟨6,6,106,54,27⟩,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]),
(⟨6,6,108,45,45⟩,[(103,5,0),(107,3,2),(109,2,3),(113,0,5)]),
(⟨7,5,106,54,27⟩,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]),
(⟨7,6,105,54,54⟩,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]),
(⟨7,6,106,54,27⟩,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]),
(⟨7,7,105,54,54⟩,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]),
(⟨7,7,107,109,91⟩,[(101,6,0),(103,5,1),(107,3,3),(109,2,4),(113,0,6)]),
(⟨8,7,107,109,91⟩,[(101,6,0),(103,5,1),(107,3,3),(109,2,4),(113,0,6)]),
(⟨8,8,106,109,182⟩,[(101,6,1),(103,5,2),(107,3,4),(109,2,5),(113,0,7)])]

theorem rows_match : rows.map Prod.fst = expected := by decide +kernel

theorem checked : ∀ t ∈ rows, valid t.1 t.2 = true ∧ 101≤t.1.d ∧ t.1.a≤8 ∧ t.1.d+t.1.b≤198 := by decide +kernel

theorem all74 {r : MaskRow} {base : List Triple} {n : Nat} (hrow : (r,base) ∈ rows) (hr : Realizes r n) : ∀ t, Active r n t ↔ t∈base := by
  obtain ⟨hc,hd,ha,hu⟩ := checked _ hrow
  exact exact_assignment hr hd ha hu hc
end E931Forced


namespace E931Forced
open E931Masks
/-- Single-sided divisor adapter, including proof that the large prime is in the menu. -/
theorem projections {r : MaskRow} {base : List Triple} {n p : Nat} (hrow : (r,base)∈rows)
    (hr : Realizes r n) (hp : p.Prime) (hbig : 100<p) :
    (∀ i<r.a, (p ∣ n+1+i ↔ ∃ j, (p,i,j)∈base)) ∧
    (∀ j<r.b, (p ∣ n+r.d+1+j ↔ ∃ i, (p,i,j)∈base)) := by
  obtain ⟨_,hd,ha,hu⟩ := checked _ hrow
  change 101≤r.d at hd
  change r.a≤8 at ha
  change r.d+r.b≤198 at hu
  have hm := E931OccurrenceMatching.matching hp hr.1
  have menu {j : Nat} (hj : j ∈ Finset.Icc 1 r.b) (dv : p ∣ n+r.d+j) : p∈largePrimes := by
    have := E931PrimeCoverage.coverage (by omega : r.a≤r.d) hj hr.1 (by omega) hu hp dv
    exact this.resolve_left (by omega)
  constructor
  · intro i hi
    constructor
    · intro di
      obtain ⟨t,ht,dt⟩ := hm.mp ⟨1+i, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [Nat.add_assoc] using di⟩
      have hpm := menu ht dt
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp ht
      exact ⟨t-1,(all74 hrow hr (p,i,t-1)).mp ⟨hpm,hi,(by omega : t-1<r.b),di,by rwa [show n+r.d+1+(t-1)=n+r.d+t by omega]⟩⟩
    · rintro ⟨j,hj⟩
      exact ((all74 hrow hr _).mpr hj).2.2.2.1
  · intro j hj
    constructor
    · intro dj
      have ht : 1+j ∈ Finset.Icc 1 r.b := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have dt : p ∣ n+r.d+(1+j) := by simpa [Nat.add_assoc] using dj
      have hpm := menu ht dt
      obtain ⟨t,ht',dt'⟩ := hm.mpr ⟨1+j,ht,dt⟩
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp ht'
      exact ⟨t-1,(all74 hrow hr (p,t-1,j)).mp ⟨hpm,(by omega : t-1<r.a),hj,by rwa [show n+1+(t-1)=n+t by omega],dj⟩⟩
    · rintro ⟨i,hi⟩
      exact ((all74 hrow hr _).mpr hi).2.2.2.2
end E931Forced




/-! Product-character obstruction for E931, implementing the finite Jacobi characters
suggested by rs-5's ledger. Row-specific reconstruction of the factor menu and residues
is separate. Each list entry is (modulus, required residue). -/
namespace E931Product
private def chi (Q : List (ℕ × ℕ)) (m : ℕ) : ℤ :=
  (Q.map (fun qr => jacobiSym (m:ℤ) qr.1)).prod
private def target (Q : List (ℕ × ℕ)) : ℤ :=
  (Q.map (fun qr => jacobiSym (qr.2:ℤ) qr.1)).prod
private theorem chi_mul (Q : List (ℕ×ℕ)) (a b : ℕ) : chi Q (a*b) = chi Q a * chi Q b := by
  induction Q with
  | nil => simp [chi]
  | cons qr Q ih =>
    simp only [chi,List.map_cons,List.prod_cons,Nat.cast_mul,jacobiSym.mul_left] at ih ⊢
    rw [ih]
    ring
private theorem chi_one (Q : List (ℕ × ℕ)) : chi Q 1 = 1 := by
  induction Q with
  | nil => simp [chi]
  | cons qr Q ih => simpa [chi] using ih
private theorem supported {S : Finset ℕ} {Q : List (ℕ×ℕ)} (m : ℕ) (hm : m≠0)
    (hS : m.primeFactors ⊆ S) (hchi : ∀ p∈S,chi Q p=1) : chi Q m=1 := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => exact chi_one Q
  | prime p hp => exact hchi p (hS (hp.mem_primeFactors dvd_rfl hp.ne_zero))
  | mul a b ha hb =>
    have A := left_ne_zero_of_mul hm
    have B := right_ne_zero_of_mul hm
    rw [Nat.primeFactors_mul A B] at hS
    rw [chi_mul, ha A ((Finset.subset_union_left).trans hS), hb B ((Finset.subset_union_right).trans hS),mul_one]
private theorem target_eq (Q : List (ℕ×ℕ)) (m : ℕ)
    (hr : ∀ qr∈Q, m % qr.1 = qr.2) : chi Q m = target Q := by
  induction Q with
  | nil => rfl
  | cons qr Q ih =>
    change jacobiSym (m:ℤ) qr.1 * chi Q m = jacobiSym (qr.2:ℤ) qr.1 * target Q
    rw [ih (fun t ht => hr t (List.mem_cons_of_mem _ ht))]
    congr 1
    rw [jacobiSym.mod_left (m:ℤ)]
    congr 1
    exact_mod_cast hr qr (by simp)
/-- If all permitted primes have +1 under the product character, a negative
required product of the individual residue symbols is impossible. -/
theorem obstruct {m : ℕ} (S : Finset ℕ) (Q : List (ℕ × ℕ)) (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ S) (hr : ∀ qr∈Q, m % qr.1 = qr.2)
    (hchi : ∀ p∈S, (Q.map (fun qr => jacobiSym (p:ℤ) qr.1)).prod=1)
    (hneg : (Q.map (fun qr => jacobiSym (qr.2:ℤ) qr.1)).prod ≠ 1) : False :=
  hneg ((target_eq Q m hr).symm.trans (supported m hm hS hchi))

end E931Product

namespace E931MultiLeaf
/-- Executable integer-valued Jacobi symbol at prime modulus (correctness below). -/
def sign (x q : ℕ) : ℤ := if x%q=0 then 0 else if x^(q/2)%q=1 then 1 else -1
private theorem sign_eq (x q : ℕ) (hp : q.Prime) : sign x q = jacobiSym (x:ℤ) q := by
  letI : Fact q.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  unfold sign
  by_cases hz : x%q=0
  · rw [if_pos hz]
    apply Eq.symm
    apply (legendreSym.eq_zero_iff _ _).mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff x q).2 (Nat.dvd_of_mod_eq_zero hz)
  have h0 : (x : ZMod q) ≠ 0 := fun h => hz (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have he : x^(q/2)%q=1 ↔ (x:ZMod q)^(q/2)=1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ZMod q),ZMod.natCast_eq_natCast_iff]
    change _ ↔ _ = 1%q
    rw [Nat.mod_eq_of_lt hp.one_lt]
  rw [if_neg hz]
  by_cases h : x^(q/2)%q=1
  · rw [if_pos h]; exact ((legendreSym.eq_one_iff' q h0).2 ((ZMod.euler_criterion q h0).2 (he.1 h))).symm
  · rw [if_neg h]; exact ((legendreSym.eq_neg_one_iff' q).2 (fun hs => h (he.2 ((ZMod.euler_criterion q h0).1 hs)))).symm

/-- Q entries (prime modulus, required residue, ignored exponent).
No sort premise required since products are commutative. -/
def check (S : List ℕ) (Q : List (ℕ × ℕ × ℕ)) : Bool :=
  (Q.all fun z => decide z.1.Prime) &&
  (S.all fun p => (Q.map (fun z => sign p z.1)).prod == 1) &&
  ((Q.map (fun z => sign z.2.1 z.1)).prod == -1)

theorem sound {m : ℕ} (S : List ℕ) (Q : List (ℕ × ℕ × ℕ)) (hm : m ≠ 0)
    (hS : m.primeFactors ⊆ S.toFinset) (hR : ∀ z∈Q, m%z.1=z.2.1)
    (hc : check S Q = true) : False := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have eqn (f : ℕ×ℕ×ℕ → ℕ) : Q.map (fun z => jacobiSym (f z:ℤ) z.1) = Q.map (fun z => sign (f z) z.1) := by
    apply List.map_congr_left
    intro z hz
    exact (sign_eq _ _ (hc.1.1 z hz)).symm
  apply E931Product.obstruct S.toFinset (Q.map (fun z => (z.1,z.2.1))) hm hS
  · intro qr hqr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hqr
    exact hR z hz
  · intro p hp
    simp only [List.map_map,Function.comp_def]
    rw [eqn (fun _ => p)]
    exact hc.1.2 p (List.mem_toFinset.mp hp)
  · simp only [List.map_map,Function.comp_def]
    rw [eqn (fun z => z.2.1),hc.2]
    decide
end E931MultiLeaf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
example : E931MultiLeaf.check [2,3,5,7,13] [(179,2,89),(181,1,90)] = true := by decide


namespace E931MultiLeaf
private def primeFlag : Nat := 0x220028008800a00a08800228a00000000000000000000a28a8
private def signFlag : Nat := 0xd279b04e483aa380f7dead4cccad5efbc07157049c836792c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d56899df3471b0adbe87c84f85f6d43638b3ee645aac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e81deae4304d994b6b87bf7875b4a66c8309d5ee05c4000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4fda550937d8dcfa3cf5c50c3a0c4e4136f55a40dc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bdab6ddca29e2e7e09c4dc6f818b86bac4492a420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a6386e07bd357eec5245db5c88153421f89e39ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf0fe45afbd61328caaceb379420a5d80f0c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2fc94428b62e7e98edc65f9d1b4508a4fd0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f5488cf3e6f5b41f507d2509830ceed50c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058b036d543de7d88cc46f9ef0aadb034680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d5d8c587b5ecd3fc034c8521e5ce45440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068d5f663be69680e8fe96982399054e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058a17651dede0cc1edee29ba146800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ad9c60b17a4ffc97a3418e6d4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000587e91567de9ccc6841957681e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069c7f16eea4269bda889701c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6e480f2cfaad57cd3c049d8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f50c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ce800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def quickSign (x q : ℕ) : ℤ := if x%q=0 then 0 else if signFlag.testBit (256*q+x%q) then -1 else 1
private def hasQ (q : ℕ) : Bool := q < 200 && primeFlag.testBit q
private def okQ (q : ℕ) : Bool := !hasQ q || (decide q.Prime && (List.range q).all fun x => quickSign x q == sign x q)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok : (List.range 200).all okQ = true := by decide +kernel
private theorem lookup_q {q : ℕ} (h : hasQ q = true) : q.Prime ∧ ∀ x, quickSign x q = sign x q := by
  have hq : q < 200 := by
    have hh := h
    simp only [hasQ, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1
  have z := (List.all_eq_true.mp ok) q (List.mem_range.mpr hq)
  simp only [okQ,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at z
  refine ⟨z.1, fun x => ?_⟩
  have v := z.2 (x%q) (Nat.mod_lt _ z.1.pos)
  have eqp : (x%q)^(q/2)%q = x^(q/2)%q := (Nat.mod_modEq x q).pow (q/2)
  simpa only [quickSign, sign, Nat.mod_mod,eqp] using v

def fastCheck (S : List ℕ) (Q : List (ℕ × ℕ × ℕ)) : Bool :=
  (Q.all fun z => hasQ z.1) && (S.all fun p => (Q.map fun z => quickSign p z.1).prod == 1) &&
    ((Q.map fun z => quickSign z.2.1 z.1).prod == -1)

theorem fastCheck_ok {S Q} (hh : fastCheck S Q=true) : check S Q=true := by
  simp only [fastCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hh
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq]
  have E (f : ℕ×ℕ×ℕ → ℕ) : (Q.map fun z => sign (f z) z.1) = Q.map fun z => quickSign (f z) z.1 := by
    apply List.map_congr_left; intro z hz; exact ((lookup_q (hh.1.1 z hz)).2 _).symm
  exact ⟨⟨fun z hz => (lookup_q (hh.1.1 z hz)).1,fun p hp => by rw [E (fun _ => p)]; exact hh.1.2 p hp⟩,
    by rw [E (fun z => z.2.1)]; exact hh.2⟩
end E931MultiLeaf

namespace E931Strip

/-- Certificate-side tests against one representative of a CRT progression. `A` is
already mask-restricted; its support hypothesis belongs to the row/offset interface.
The quotient witnesses every leaf residue simultaneously, including multi-character leaves. -/
theorem sound {n N D x c : ℕ} {A S : Finset ℕ} (Q : List (ℕ × ℕ × ℕ))
    (hn : n ≡ N [MOD D]) (hm : 0 < n+x) (hc : c ≠ 0)
    (hA : (n+x).primeFactors ⊆ A)
    (hcD : c ∣ D) (hck : c ∣ N+x)
    (hs : ∀ p∈A, p ∉ S → c*p ∣ D ∧ ¬ c*p ∣ N+x)
    (hq : ∀ qr∈Q, c*qr.1 ∣ D ∧ ((N+x)/c)%qr.1 = qr.2.1 ∧ 0 < qr.2.1) :
    ∃ u : ℕ, n+x = c*u ∧ 0 < u ∧ u.primeFactors ⊆ S ∧
      ∀ qr∈Q, u%qr.1 = qr.2.1 ∧ 0 < qr.2.1 := by
  have hmx : n+x ≡ N+x [MOD D] := hn.add_right x
  have hd : c ∣ n+x := (hmx.dvd_iff hcD).mpr hck
  obtain ⟨u, hu⟩ := hd
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · by_contra! h
    have : u = 0 := by omega
    simp [this] at hu
    omega
  · intro p hp
    have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp
    have hpm : p ∣ n+x := hu ▸ (hpu.trans (dvd_mul_left u c))
    have hpA := hA (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpm, hm.ne'⟩)
    by_contra hps
    obtain ⟨hD, hnot⟩ := hs p hpA hps
    apply hnot
    apply (hmx.dvd_iff hD).mp
    rw [hu]
    exact Nat.mul_dvd_mul_left c hpu
  · intro qr hqr
    obtain ⟨hD, hrem, hpos⟩ := hq qr hqr
    have ht := hmx.of_dvd hD
    have heq : c*u ≡ c*((N+x)/c) [MOD c*qr.1] := by
      rw [← hu, Nat.mul_div_cancel' hck]
      exact ht
    have he := Nat.ModEq.mul_left_cancel' hc heq
    exact ⟨Eq.trans (show u%qr.1 = ((N+x)/c)%qr.1 from he) hrem, hpos⟩

/-- Small numerical checker (no quantification over `n`). `A` is the initial mask-restricted
menu, `S` the remaining leaf support. Modulus and residue tests use only literal data. -/
def check (N D x c : Nat) (A S : List Nat) (Q : List (Nat × Nat × Nat)) : Bool :=
  c != 0 && D % c == 0 && (N+x) % c == 0 &&
    A.all (fun p => S.contains p || (D % (c*p) == 0 && (N+x) % (c*p) != 0)) &&
    Q.all (fun z => D % (c*z.1) == 0 && ((N+x)/c) % z.1 == z.2.1 && 0 < z.2.1)

theorem check_sound {n N D x c : Nat} (A S : List Nat) (Q : List (Nat × Nat × Nat))
    (hn : n ≡ N [MOD D]) (hm : 0 < n+x) (hA : (n+x).primeFactors ⊆ A.toFinset)
    (h : check N D x c A S Q = true) :
    ∃ u : ℕ, n+x = c*u ∧ 0 < u ∧ u.primeFactors ⊆ S.toFinset ∧
      ∀ qr∈Q, u%qr.1 = qr.2.1 ∧ 0 < qr.2.1 := by
  simp only [check, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases h with ⟨⟨⟨⟨hc,hD⟩,hN⟩, hP⟩,hQ⟩
  apply sound Q hn hm hc hA hD hN
  · intro p hp hps
    rcases hP p (List.mem_toFinset.mp hp) with he | ⟨hD',hN'⟩
    · exact (hps (List.mem_toFinset.mpr he)).elim
    · exact ⟨hD', fun hd => hN' (Nat.mod_eq_zero_of_dvd hd)⟩
  · intro z hz
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hQ z hz
    exact ⟨h₁,h₂,h₃⟩

end E931Strip


namespace E931PowerLeaf
-- Binary modular powering and correctness from @Raimo33's merged A015762 proof.
private def powMod (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      dsimp only
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m,
          Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2) % m) a m, Nat.mod_mod, ← Nat.mul_mod]

def check (S : List ℕ) (q h t : ℕ) : Bool :=
  (S.all fun p => powMod p t q == 1 % q) && !(powMod h t q == 1 % q)

private theorem lift (q t m : ℕ) (hm : m≠0) (hp : ∀p, p.Prime → p∣m → (p^t) ≡ 1 [MOD q]) :
    m^t ≡ 1 [MOD q] := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => rw [one_pow]
  | prime p h => exact hp p h dvd_rfl
  | mul a b ia ib =>
    have ha := ia (left_ne_zero_of_mul hm) (fun p gp hd => hp p gp (dvd_mul_of_dvd_left hd b))
    have hb := ib (right_ne_zero_of_mul hm) (fun p gp hd => hp p gp (dvd_mul_of_dvd_right hd a))
    simpa [mul_pow] using ha.mul hb

/-- Sound singleton leaf; q need not even be prime. -/
theorem singleton {m q h t : ℕ} {S : List ℕ} (hm:m≠0)
    (supp : ∀p∈m.primeFactors,p∈S) (res:m%q=h) (cert:check S q h t=true) : False := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,powMod_eq] at cert
  obtain ⟨good,bad⟩ := cert
  have H := lift q t m hm (fun p hp hd => good _ (supp p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩)))
  have hh : m ≡ h [MOD q] := by rw [←res]; exact (Nat.mod_modEq _ _).symm
  exact bad ((hh.pow t).symm.trans H)
end E931PowerLeaf

namespace E931Cert
structure Row where
  a : ℕ
  b : ℕ
  d : ℕ
  L : ℕ
  R : ℕ
  base : List (ℕ × ℕ × ℕ)
  deriving DecidableEq
inductive Node where
  | mismatch (x : ℕ)
  | leaf (x c : ℕ) (s : List ℕ) (qs : List (ℕ × ℕ × ℕ))
  | split (p m : ℕ) (kids : List Node)

def left (a : Row) : List ℕ := (List.range a.a).map (1+·)
def right (a : Row) : List ℕ := (List.range a.b).map (a.d+1+·)
def validX (a : Row) (x : ℕ) := (left a).contains x || (right a).contains x
def opp (a : Row) (x : ℕ) := if x ≤ a.a then right a else left a

def smallMenu : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def initial (a : Row) (x : ℕ) : List ℕ :=
  (smallMenu.filter fun p => (opp a x).any fun y => x%p == y%p) ++
    ((a.base.filter fun g => x == 1+g.2.1 || x == a.d+1+g.2.2).map Prod.fst)

def checkMismatch (a : Row) (N D p x : ℕ) : Bool :=
  validX a x && decide (p.Prime) && D%p == 0 && (N+x)%p == 0 &&
    ((opp a x).all fun y => (N+y)%p != 0)

def checkLeaf (multi : List ℕ → List (ℕ×ℕ×ℕ) → Bool) (a : Row) (N D x c : ℕ)
    (s : List ℕ) (qs : List (ℕ×ℕ×ℕ)) : Bool :=
  validX a x && E931Strip.check N D x c (initial a x) s qs &&
  match qs with
  | [(q,h,t)] => E931PowerLeaf.check s q h t
  | _ => multi s qs

/-- First candidate congruent to N mod D which is r mod m. Concrete tests in `check`
explicitly validate the representative; the choice routine is not trusted. -/
def liftN (N D m r : ℕ) := N + D*((List.range m).find? (fun k => (N+D*k)%m == r)).getD 0

def check (multi : List ℕ → List (ℕ×ℕ×ℕ) → Bool) (a : Row) : ℕ → Node → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | _+1, .mismatch x, N, D, p => checkMismatch a N D p x
  | _+1, .leaf x c s qs, N, D, _ => checkLeaf multi a N D x c s qs
  | k+1, .split p m kids, N, D, _ =>
    kids.length == m && m != 0 && decide (D.Coprime m) &&
    (List.range m).all fun r =>
      let N' := liftN N D m r
      N'%D == N%D && N'%m == r &&
        match kids[r]? with
        | none => false
        | some child => check multi a k child N' (D*m) p
end E931Cert

namespace E931Cert
theorem direct191 : check (fun _ _ => false) ⟨3,3,191,3,6,[(191,1,1),(193,0,2)]⟩ 1 (.leaf 1 1 [2,3,193] [(191,190,95)]) 18334 36863 0 = true := by decide +kernel
end E931Cert

namespace E931Cert
structure Datum where
  row : Row
  tree : Node
  N : ℕ
  D : ℕ
  fuel : ℕ

def good (b : Datum) : Bool := check E931MultiLeaf.fastCheck b.row b.fuel b.tree b.N b.D 0

def data0 : Datum := ⟨⟨3,3,101,3,6,[(101,1,1),(103,0,2)]⟩,(.split 7 7 [(.split 5 5 [(.split 13 13 [(.mismatch 104),(.mismatch 103),(.mismatch 102),(.leaf 104 1 [2,3,17,103] [(7,6,3),(5,4,2),(13,3,6)]),(.leaf 1 1 [2,3,17,103] [(7,1,3),(5,1,2),(13,5,6)]),(.leaf 1 1 [2,3,17,103] [(7,1,3),(5,1,2),(13,6,6)]),(.leaf 1 1 [2,3,17,103] [(7,1,3),(5,1,2),(13,7,6)]),(.leaf 1 1 [2,3,17,103] [(7,1,3),(5,1,2),(13,8,6)]),(.leaf 102 1 [2,3,11] [(101,100,50),(7,4,3),(13,6,6)]),(.leaf 3 1 [2,3,11] [(101,1,50),(7,3,3),(13,12,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 104),(.leaf 102 1 [2,3,11] [(101,100,50),(103,101,51),(7,4,3),(5,4,2)]),(.leaf 3 1 [2,3,11] [(101,1,50),(103,2,51),(7,3,3),(5,1,2)]),(.mismatch 1)]),(.mismatch 104),(.mismatch 103),(.mismatch 102),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5149,10403,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good0 : good data0 = true := by decide +kernel

def data1 : Datum := ⟨⟨3,3,102,3,3,[(101,1,0),(103,0,1)]⟩,(.split 5 5 [(.mismatch 105),(.mismatch 104),(.split 7 7 [(.mismatch 105),(.mismatch 104),(.mismatch 103),(.leaf 105 1 [2,3,13,17] [(101,2,50),(103,1,51),(5,2,2),(7,3,3)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 2),(.mismatch 1)]),5149,10403,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good1 : good data1 = true := by decide +kernel

def data2 : Datum := ⟨⟨3,3,102,6,6,[(101,2,1),(103,1,2)]⟩,(.split 5 5 [(.mismatch 105),(.mismatch 104),(.split 3 9 [(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 104 1 [2,17,101] [(103,102,51),(5,1,2),(3,1,1)]),(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 104 1 [2,17,101] [(103,102,51),(5,1,2),(3,1,1)]),(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 1 1 [2,13,17] [(103,102,51)]),(.leaf 104 1 [2,17,101] [(103,102,51),(5,1,2),(3,1,1)])]),(.mismatch 2),(.mismatch 1)]),5148,10403,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good2 : good data2 = true := by decide +kernel

def data3 : Datum := ⟨⟨3,3,103,6,3,[(101,2,0),(103,1,1)]⟩,(.split 5 5 [(.mismatch 105),(.mismatch 104),(.mismatch 3),(.mismatch 2),(.split 11 11 [(.leaf 3 1 [2,3,17,101] [(103,1,51),(5,2,2),(11,3,5)]),(.leaf 3 1 [2,3,17,101] [(103,1,51),(5,2,2),(11,4,5)]),(.leaf 3 1 [2,3,17,101] [(103,1,51),(5,2,2),(11,5,5)]),(.leaf 104 1 [2,3,17,101] [(103,102,51),(5,3,2),(11,8,5)]),(.mismatch 106),(.mismatch 105),(.mismatch 104),(.split 13 13 [(.mismatch 104),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,2,6)]),(.leaf 105 1 [2,3,17,103] [(101,1,50),(5,4,2),(11,2,5),(13,3,6)]),(.leaf 2 1 [2,3,17,103] [(101,100,50),(5,1,2),(11,9,5),(13,5,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,8,6)]),(.leaf 105 1 [2,3,17,103] [(101,1,50),(5,4,2),(11,2,5),(13,9,6)]),(.leaf 2 1 [2,3,17,103] [(101,100,50),(5,1,2),(11,9,5),(13,11,6)]),(.mismatch 3),(.leaf 105 1 [2,3,17,103] [(101,1,50),(5,4,2),(11,2,5),(13,12,6)]),(.leaf 106 1 [2,3,5,7] [(101,2,50),(103,1,51),(13,1,6)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),5148,10403,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good3 : good data3 = true := by decide +kernel

def data4 : Datum := ⟨⟨3,3,105,5,5,[(103,2,0),(107,0,2)]⟩,(.split 13 13 [(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,2,6)]),(.leaf 107 1 [2,3,5,7,53] [(107,106,53),(13,4,6)]),(.split 5 5 [(.split 11 11 [(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,1,2),(11,1,5)]),(.leaf 3 1 [2,3,7,103] [(13,5,6),(11,4,5)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,7,5)]),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,8,5)]),(.leaf 107 1 [2,3,7,53] [(107,106,53),(11,4,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 3 9 [(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)])]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,4,2)]),(.split 7 7 [(.split 2 8 [(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 2 [3,53,107] [(13,8,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 4 [3,53,107] [(13,4,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 2 [3,53,107] [(13,8,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 108 1 [3,53,107] [(13,6,3)])]),(.leaf 3 1 [2,3,103] [(13,5,6),(5,1,2),(7,4,3)]),(.leaf 106 1 [2,3,103] [(13,4,6),(5,4,2),(7,3,3)]),(.split 2 8 [(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 2 [3,53,107] [(13,8,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 4 [3,53,107] [(13,4,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 1 2 [3,53,107] [(13,8,3)]),(.leaf 3 1 [3,103] [(13,5,6)]),(.leaf 108 1 [3,53,107] [(13,6,3)])]),(.leaf 106 1 [2,3,103] [(13,4,6),(5,4,2),(7,5,3)]),(.leaf 3 1 [2,3,103] [(13,5,6),(5,1,2),(7,1,3)]),(.leaf 3 1 [2,3,103] [(13,5,6),(5,1,2),(7,2,3)])]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,1,2)])]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,6,6)]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,7,6)]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,8,6)]),(.leaf 107 1 [2,3,5,7,53] [(107,106,53),(13,10,6)]),(.split 5 5 [(.split 11 11 [(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,1,2),(11,1,5)]),(.leaf 3 1 [2,3,7,103] [(13,11,6),(11,4,5)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,7,5)]),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,8,5)]),(.leaf 107 1 [2,3,7,53] [(107,106,53),(11,4,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 3 9 [(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 106 1 [2,7,103] [(107,105,53),(5,2,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)]),(.leaf 3 1 [2,7,103] [(107,2,53),(5,4,2)])]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,4,2)]),(.split 7 7 [(.split 2 8 [(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 2 [3,53,107] [(13,11,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 4 [3,53,107] [(13,12,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 2 [3,53,107] [(13,11,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 108 1 [3,53,107] [(13,12,3)])]),(.leaf 3 1 [2,3,103] [(13,11,6),(5,1,2),(7,4,3)]),(.leaf 106 1 [2,3,103] [(13,10,6),(5,4,2),(7,3,3)]),(.split 2 8 [(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 2 [3,53,107] [(13,11,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 4 [3,53,107] [(13,12,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 1 2 [3,53,107] [(13,11,3)]),(.leaf 3 1 [3,103] [(13,11,6)]),(.leaf 108 1 [3,53,107] [(13,12,3)])]),(.leaf 106 1 [2,3,103] [(13,10,6),(5,4,2),(7,5,3)]),(.leaf 3 1 [2,3,103] [(13,11,6),(5,1,2),(7,1,3)]),(.leaf 3 1 [2,3,103] [(13,11,6),(5,1,2),(7,2,3)])]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,1,2)])]),(.mismatch 108),(.split 5 5 [(.split 11 11 [(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,1,2),(11,1,5)]),(.leaf 106 1 [2,3,7,103] [(13,12,6),(11,8,5)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,7,5)]),(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,8,5)]),(.leaf 107 1 [2,3,7,13,53] [(103,1,51),(5,2,2),(11,4,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 11 11 [(.leaf 2 1 [2,3,7,53] [(107,1,53),(11,2,5)]),(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,2,2),(11,2,5)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,2,2),(11,6,5)]),(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,2,2),(11,7,5)]),(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,2,2),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,4,2)]),(.split 11 11 [(.leaf 1 1 [2,3,7,53,107] [(103,101,51),(5,4,2),(11,1,5)]),(.leaf 106 1 [2,3,7,103] [(13,12,6),(11,8,5)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.split 7 7 [(.split 2 8 [(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 4 [3,53,107] [(13,6,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 2 1 [3,5,53] [(11,7,5)])]),(.split 2 8 [(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 4 [3,53,107] [(13,6,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 2 1 [3,5,53] [(11,7,5)])]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,3,3)]),(.split 2 8 [(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 4 [3,53,107] [(13,6,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 2 1 [3,5,53] [(11,7,5)])]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,5,3)]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,6,3)]),(.split 3 9 [(.leaf 2 1 [2,5,53] [(103,102,51),(11,7,5),(3,2,1)]),(.leaf 2 3 [2,5,53] [(103,34,51),(11,6,5),(3,1,1)]),(.leaf 2 1 [2,5,53] [(107,1,53),(11,7,5),(7,1,3)]),(.leaf 108 3 [2,53,107] [(7,3,3)]),(.leaf 107 3 [2,5,13,53] [(107,71,53),(11,8,5),(7,5,3)]),(.leaf 2 1 [2,5,53] [(107,1,53),(11,7,5),(7,1,3)]),(.leaf 108 3 [2,53,107] [(7,3,3)]),(.leaf 107 3 [2,5,13,53] [(107,71,53),(11,8,5),(7,5,3)]),(.leaf 2 1 [2,5,53] [(107,1,53),(11,7,5),(7,1,3)])])]),(.leaf 106 1 [2,3,7,103] [(13,12,6),(11,2,5)]),(.split 7 7 [(.split 3 9 [(.leaf 3 3 [2,13,103] [(5,2,2),(7,1,3),(3,1,1)]),(.leaf 108 1 [2,53,107] [(7,3,3)]),(.leaf 1 3 [2,53,107] [(7,5,3)]),(.leaf 107 1 [2,5,13,53] [(107,106,53),(11,4,5),(7,2,3)]),(.leaf 108 1 [2,53,107] [(7,3,3)]),(.leaf 1 3 [2,53,107] [(7,5,3)]),(.leaf 107 1 [2,5,13,53] [(107,106,53),(11,4,5),(7,2,3)]),(.leaf 108 1 [2,53,107] [(7,3,3)]),(.leaf 108 1 [2,53,107] [(7,3,3)])]),(.split 2 8 [(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 4 [3,53,107] [(13,6,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 1 2 [3,53,107] [(13,12,3)]),(.leaf 1 1 [3,53,107] [(13,11,3)]),(.leaf 3 2 [3,13,103] [(5,3,2),(7,2,3)])]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,3,3)]),(.split 3 9 [(.leaf 2 1 [2,5,53] [(107,1,53),(11,9,5),(7,5,3)]),(.leaf 108 1 [2,53,107] [(7,6,3)]),(.leaf 1 3 [2,53,107] [(7,6,3)]),(.leaf 2 1 [2,5,53] [(107,1,53),(11,9,5),(7,5,3)]),(.leaf 108 1 [2,53,107] [(7,6,3)]),(.leaf 1 3 [2,53,107] [(7,6,3)]),(.leaf 2 1 [2,5,53] [(107,1,53),(11,9,5),(7,5,3)]),(.leaf 108 1 [2,53,107] [(7,6,3)]),(.leaf 108 1 [2,53,107] [(7,6,3)])]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,5,3)]),(.leaf 106 1 [2,3,103] [(13,12,6),(5,4,2),(7,6,3)]),(.split 17 17 [(.leaf 3 1 [2,3,13,103] [(107,2,53),(11,10,5),(7,2,3),(17,3,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,3,8)]),(.leaf 3 1 [2,3,13,103] [(107,2,53),(11,10,5),(7,2,3),(17,5,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,5,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,6,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,7,8)]),(.leaf 108 1 [2,3,53,107] [(13,1,6),(11,5,5),(7,2,3),(17,12,8)]),(.leaf 3 1 [2,3,13,103] [(107,2,53),(11,10,5),(7,2,3),(17,10,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,10,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,11,8)]),(.leaf 2 1 [2,3,5,53] [(7,1,3),(17,12,8)]),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 2 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,1,2)])]),(.leaf 107 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.mismatch 1)]),5456,11021,6⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good4 : good data4 = true := by decide +kernel

def data5 : Datum := ⟨⟨3,3,107,3,6,[(107,1,1),(109,0,2)]⟩,(.split 13 13 [(.leaf 1 1 [2,3,109] [(107,106,53),(13,1,6)]),(.leaf 110 1 [2,3,109] [(107,1,53),(13,7,6)]),(.leaf 1 1 [2,3,109] [(107,106,53),(13,3,6)]),(.leaf 1 1 [2,3,109] [(107,106,53),(13,4,6)]),(.leaf 3 1 [2,3,5,7,53] [(107,1,53),(13,7,6)]),(.leaf 3 1 [2,3,5,7,53] [(107,1,53),(13,8,6)]),(.leaf 108 1 [2,3,5,7,53] [(107,106,53),(13,10,6)]),(.mismatch 110),(.mismatch 109),(.mismatch 108),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5776,11663,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good5 : good data5 = true := by decide +kernel

def data6 : Datum := ⟨⟨3,3,108,3,3,[(107,1,0),(109,0,1)]⟩,(.split 11 11 [(.mismatch 110),(.mismatch 109),(.leaf 110 1 [2,3,109] [(107,1,53),(11,2,5)]),(.leaf 3 1 [2,3,53] [(107,1,53),(11,6,5)]),(.leaf 2 1 [2,3,107] [(109,1,54),(11,6,5)]),(.leaf 2 1 [2,3,107] [(109,1,54),(11,7,5)]),(.leaf 2 1 [2,3,107] [(109,1,54),(11,8,5)]),(.leaf 3 1 [2,3,53] [(107,1,53),(11,10,5)]),(.mismatch 3),(.mismatch 2),(.leaf 3 1 [2,3,53] [(107,1,53),(11,2,5)])]),5776,11663,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good6 : good data6 = true := by decide +kernel

def data7 : Datum := ⟨⟨3,3,108,6,6,[(107,2,1),(109,1,2)]⟩,(.split 11 11 [(.mismatch 110),(.mismatch 109),(.leaf 2 1 [2,3,109] [(107,106,53),(11,4,5)]),(.leaf 2 1 [2,3,109] [(107,106,53),(11,5,5)]),(.leaf 109 1 [2,3,53] [(107,106,53),(11,3,5)]),(.leaf 1 1 [2,3,5] [(109,108,54),(11,6,5)]),(.leaf 1 1 [2,3,5] [(109,108,54),(11,7,5)]),(.leaf 1 1 [2,3,5] [(109,108,54),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.leaf 2 1 [2,3,109] [(107,106,53),(11,1,5)])]),5775,11663,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good7 : good data7 = true := by decide +kernel

def data8 : Datum := ⟨⟨3,3,109,6,3,[(107,2,0),(109,1,1)]⟩,(.split 7 7 [(.mismatch 112),(.mismatch 111),(.mismatch 110),(.split 3 9 [(.leaf 3 3 [2,107] [(109,73,36)]),(.leaf 3 1 [2,107] [(7,6,3)]),(.leaf 3 1 [2,107] [(7,6,3)]),(.leaf 3 3 [2,107] [(109,73,36)]),(.leaf 3 1 [2,107] [(7,6,3)]),(.leaf 3 1 [2,107] [(7,6,3)]),(.leaf 110 1 [2,107] [(109,108,54),(3,2,1)]),(.leaf 3 1 [2,107] [(7,6,3)]),(.leaf 3 1 [2,107] [(7,6,3)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5775,11663,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good8 : good data8 = true := by decide +kernel

def data9 : Datum := ⟨⟨3,3,111,5,5,[(109,2,0),(113,0,2)]⟩,(.split 5 5 [(.split 2 8 [(.leaf 3 1 [3,11,37,109] [(113,2,56),(5,3,2)]),(.leaf 3 4 [3,11,37,109] [(113,57,56),(5,2,2)]),(.leaf 3 1 [3,11,37,109] [(113,2,56),(5,3,2)]),(.leaf 112 1 [3,11,37,109] [(113,111,56),(5,2,2)]),(.leaf 3 1 [3,11,37,109] [(113,2,56),(5,3,2)]),(.leaf 112 1 [3,11,37,109] [(113,111,56),(5,2,2)]),(.leaf 3 1 [3,11,37,109] [(113,2,56),(5,3,2)]),(.leaf 112 1 [3,11,37,109] [(113,111,56),(5,2,2)])]),(.mismatch 114),(.split 3 9 [(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 2 3 [2,7,11,37] [(109,36,54),(113,38,56),(3,1,1)]),(.split 11 11 [(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,1,1),(11,4,5)]),(.leaf 112 3 [2,37,109] [(113,37,56),(5,3,2),(3,2,1)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,1,1),(11,1,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,1,1),(11,5,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,1,1),(11,9,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,7,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,8,5)]),(.mismatch 114),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,1,1),(11,3,5)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,2,5)]),(.mismatch 1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.split 7 7 [(.mismatch 112),(.leaf 114 1 [2,37,113] [(7,3,3)]),(.leaf 1 1 [2,37,113] [(7,3,3)]),(.leaf 112 1 [2,11,37,109] [(7,3,3)]),(.mismatch 3),(.leaf 1 1 [2,37,113] [(7,6,3)]),(.leaf 2 3 [2,11,37] [(7,5,3)])]),(.split 11 11 [(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,2,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,2,1),(11,8,5)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,6,5)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,7,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,6,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,2,1),(11,2,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,2,1),(11,6,5)]),(.mismatch 114),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,10,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,1,2),(3,2,1),(11,7,5)]),(.mismatch 1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 113 3 [2,5,7,11,37] [(109,73,54),(113,75,56),(3,1,1)]),(.split 11 11 [(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,2,5)]),(.split 7 7 [(.mismatch 112),(.leaf 2 1 [2,37] [(7,3,3)]),(.leaf 112 3 [2,37,109] [(7,3,3)]),(.leaf 2 1 [2,37] [(7,5,3)]),(.mismatch 3),(.leaf 113 1 [2,5,37] [(3,1,1),(11,4,5),(7,6,3)]),(.split 13 13 [(.leaf 2 1 [2,37] [(109,108,54),(13,2,6)]),(.leaf 112 3 [2,37,109] [(113,37,56),(11,1,5),(13,3,6)]),(.leaf 3 1 [2,5,37,109] [(113,2,56),(11,4,5),(13,5,6)]),(.mismatch 114),(.mismatch 113),(.mismatch 112),(.leaf 2 1 [2,37] [(109,108,54),(13,8,6)]),(.leaf 114 1 [2,37,113] [(109,2,54),(13,4,6)]),(.leaf 3 1 [2,5,37,109] [(113,2,56),(11,4,5),(13,11,6)]),(.leaf 2 1 [2,37] [(109,108,54),(13,11,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,6,5)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,7,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,6,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,7,5)]),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,8,5)]),(.mismatch 114),(.leaf 2 1 [2,7,37] [(113,1,56),(5,4,2),(11,10,5)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,1,2),(3,2,1),(11,2,5)]),(.mismatch 1)])]),(.split 3 9 [(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 2 3 [2,5,7,11,37] [(109,36,54),(113,38,56),(3,1,1)]),(.split 11 11 [(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,1,1),(11,8,5)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,1,1),(11,2,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,1,1),(11,6,5)]),(.mismatch 114),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,2,2),(3,2,1),(11,1,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,1,1),(11,7,5)]),(.mismatch 1)]),(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.split 7 7 [(.mismatch 112),(.leaf 114 1 [2,37,113] [(7,3,3)]),(.leaf 1 1 [2,37,113] [(7,3,3)]),(.leaf 3 1 [2,11,37,109] [(7,6,3)]),(.mismatch 3),(.leaf 1 1 [2,37,113] [(7,6,3)]),(.split 11 11 [(.leaf 2 3 [2,5,37] [(3,2,1),(7,5,3),(11,8,5)]),(.leaf 1 1 [2,7,37,113] [(109,107,54),(5,4,2),(3,2,1),(11,2,5)]),(.leaf 114 1 [2,37,113] [(109,2,54),(5,2,2),(3,1,1),(11,6,5)]),(.leaf 113 1 [2,3,7,37] [(113,112,56),(5,1,2),(11,6,5)]),(.leaf 2 3 [2,5,37] [(3,2,1),(7,5,3),(11,2,5)]),(.leaf 1 1 [2,7,37,113] [(109,107,54),(5,4,2),(3,2,1),(11,6,5)]),(.leaf 1 1 [2,7,37,113] [(109,107,54),(5,4,2),(3,2,1),(11,7,5)]),(.mismatch 114),(.leaf 2 3 [2,5,37] [(3,2,1),(7,5,3),(11,7,5)]),(.leaf 1 1 [2,7,37,113] [(109,107,54),(5,4,2),(3,2,1),(11,10,5)]),(.mismatch 1)])]),(.split 11 11 [(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,2,1),(11,4,5)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,2,1),(11,1,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,2,1),(11,5,5)]),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,2,1),(11,9,5)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.mismatch 114),(.leaf 1 3 [2,7,37,113] [(109,72,54),(5,3,2),(3,2,1),(11,3,5)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.mismatch 1)]),(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 113 3 [2,7,11,37] [(109,73,54),(113,75,56),(3,1,1)]),(.split 11 11 [(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.mismatch 114),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,2,2),(3,2,1),(11,1,5)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,1,2),(3,2,1)]),(.mismatch 1)])]),(.mismatch 1)]),6101,12317,6⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good9 : good data9 = true := by decide +kernel

def data10 : Datum := ⟨⟨3,3,129,5,5,[(127,2,0),(131,0,2)]⟩,(.split 7 7 [(.split 5 5 [(.mismatch 130),(.split 3 9 [(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)])]),(.mismatch 3),(.split 3 9 [(.leaf 1 1 [2,13,43,131] [(127,125,63),(7,1,3),(5,4,2),(3,1,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 1 1 [2,13,43,131] [(127,125,63),(7,1,3),(5,4,2),(3,1,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 1 1 [2,13,43,131] [(127,125,63),(7,1,3),(5,4,2),(3,1,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)])]),(.split 3 9 [(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 2 1 [2,13,43] [(131,1,65),(3,2,1)]),(.leaf 3 1 [2,43,127] [(7,3,3)]),(.leaf 3 1 [2,43,127] [(7,3,3)])])]),(.mismatch 132),(.mismatch 131),(.mismatch 130),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),8252,16637,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good10 : good data10 = true := by decide +kernel

def data11 : Datum := ⟨⟨3,3,137,3,6,[(137,1,1),(139,0,2)]⟩,(.split 5 5 [(.mismatch 140),(.mismatch 139),(.split 2 8 [(.leaf 1 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 140 1 [3,23,139] [(137,1,68),(5,2,2)]),(.leaf 1 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 1 4 [3,23,139] [(137,34,68),(5,2,2)]),(.leaf 1 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 140 1 [3,23,139] [(137,1,68),(5,2,2)]),(.leaf 1 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 140 1 [3,23,139] [(137,1,68),(5,2,2)])]),(.mismatch 2),(.mismatch 1)]),9451,19043,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good11 : good data11 = true := by decide +kernel

def data12 : Datum := ⟨⟨3,3,138,3,3,[(137,1,0),(139,0,1)]⟩,(.split 5 5 [(.mismatch 140),(.mismatch 139),(.mismatch 3),(.mismatch 2),(.split 3 9 [(.leaf 2 1 [2,23,137] [(5,1,2),(3,2,1)]),(.leaf 2 3 [2,23,137] [(5,2,2),(3,1,1)]),(.leaf 139 3 [2,17,23,137] [(5,1,2),(3,2,1)]),(.leaf 2 1 [2,23,137] [(5,1,2),(3,2,1)]),(.leaf 3 1 [2,17,23] [(139,2,69),(3,1,1)]),(.split 2 8 [(.leaf 141 1 [5,7,23] [(137,2,68),(3,2,1)]),(.leaf 1 6 [5,7,23,139] [(137,114,68),(3,1,1)]),(.leaf 140 2 [23,139] [(137,69,68),(5,2,2)]),(.split 13 13 [(.leaf 3 2 [17,23] [(13,8,6)]),(.leaf 3 2 [17,23] [(13,2,6)]),(.mismatch 141),(.mismatch 140),(.mismatch 139),(.leaf 140 1 [23,139] [(13,2,6)]),(.leaf 3 2 [17,23] [(13,11,6)]),(.leaf 3 2 [17,23] [(13,5,6)]),(.leaf 140 1 [23,139] [(13,5,6)]),(.leaf 3 2 [17,23] [(13,6,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 141 1 [5,7,23] [(137,2,68),(3,2,1)]),(.leaf 1 6 [5,7,23,139] [(137,114,68),(3,1,1)]),(.leaf 140 2 [23,139] [(137,69,68),(5,2,2)]),(.leaf 141 4 [5,7,23] [(137,69,68),(3,2,1)])]),(.leaf 2 1 [2,23,137] [(5,1,2),(3,2,1)]),(.leaf 3 1 [2,17,23] [(139,2,69),(3,1,1)]),(.split 7 7 [(.mismatch 140),(.mismatch 139),(.split 11 11 [(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(11,3,5)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(11,4,5)]),(.mismatch 141),(.mismatch 140),(.mismatch 139),(.leaf 140 1 [2,23,139] [(137,1,68),(5,4,2),(7,2,3),(11,2,5)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(11,9,5)]),(.leaf 141 1 [2,5,23] [(137,2,68),(3,2,1),(11,5,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 2 1 [2,23,137] [(7,5,3)]),(.mismatch 3),(.mismatch 2),(.split 13 13 [(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(7,2,3),(13,3,6)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(7,2,3),(13,4,6)]),(.mismatch 141),(.mismatch 140),(.mismatch 139),(.leaf 140 1 [2,23,139] [(137,1,68),(5,4,2),(13,2,6)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(7,2,3),(13,9,6)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(7,2,3),(13,10,6)]),(.leaf 140 1 [2,23,139] [(137,1,68),(5,4,2),(13,5,6)]),(.leaf 3 1 [2,17,23] [(137,1,68),(139,2,69),(7,2,3),(13,12,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])])])]),9451,19043,5⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good12 : good data12 = true := by decide +kernel

def data13 : Datum := ⟨⟨3,3,138,6,6,[(137,2,1),(139,1,2)]⟩,(.split 5 5 [(.mismatch 140),(.mismatch 139),(.mismatch 3),(.mismatch 2),(.leaf 139 1 [2,3,17,23] [(139,137,69),(5,3,2)])]),9450,19043,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good13 : good data13 = true := by decide +kernel

def data14 : Datum := ⟨⟨3,3,139,6,3,[(137,2,0),(139,1,1)]⟩,(.split 7 7 [(.mismatch 140),(.leaf 142 1 [2,3,5,47] [(137,2,68),(7,3,3)]),(.leaf 1 1 [2,3,5,47] [(137,135,68),(7,3,3)]),(.leaf 142 1 [2,3,5,47] [(137,2,68),(7,5,3)]),(.mismatch 3),(.leaf 1 1 [2,3,5,47] [(137,135,68),(7,6,3)]),(.split 3 9 [(.leaf 3 3 [2,23,137] [(7,3,3)]),(.leaf 142 1 [2,5,47] [(137,2,68),(139,1,69),(3,2,1)]),(.leaf 140 1 [2,23,137] [(7,6,3)]),(.leaf 3 3 [2,23,137] [(7,3,3)]),(.leaf 142 1 [2,5,47] [(137,2,68),(139,1,69),(3,2,1)]),(.leaf 140 1 [2,23,137] [(7,6,3)]),(.leaf 140 1 [2,23,137] [(7,6,3)]),(.leaf 142 1 [2,5,47] [(137,2,68),(139,1,69),(3,2,1)]),(.leaf 140 1 [2,23,137] [(7,6,3)])])]),9450,19043,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good14 : good data14 = true := by decide +kernel

def data15 : Datum := ⟨⟨3,3,149,3,6,[(149,1,1),(151,0,2)]⟩,(.split 7 7 [(.leaf 3 1 [2,3,37] [(151,2,75),(7,3,3)]),(.leaf 150 1 [2,3,37] [(151,149,75),(7,4,3)]),(.mismatch 152),(.mismatch 151),(.split 13 13 [(.leaf 1 1 [2,3,5,151] [(149,148,74),(7,5,3),(13,1,6)]),(.split 5 5 [(.mismatch 150),(.leaf 2 1 [2,3,37,149] [(151,1,75),(13,3,6),(5,3,2)]),(.mismatch 3),(.leaf 151 1 [2,3,37,149] [(151,150,75),(13,9,6),(5,4,2)]),(.split 2 8 [(.leaf 3 1 [3,7,37] [(149,1,74),(13,4,6),(5,2,2)]),(.leaf 3 4 [3,7,37] [(149,112,74),(13,1,6),(5,3,2)]),(.leaf 3 1 [3,7,37] [(149,1,74),(13,4,6),(5,2,2)]),(.leaf 150 1 [3,7,37] [(149,148,74),(13,8,6),(5,4,2)]),(.leaf 3 1 [3,7,37] [(149,1,74),(13,4,6),(5,2,2)]),(.leaf 150 1 [3,7,37] [(149,148,74),(13,8,6),(5,4,2)]),(.leaf 3 1 [3,7,37] [(149,1,74),(13,4,6),(5,2,2)]),(.leaf 150 1 [3,7,37] [(149,148,74),(13,8,6),(5,4,2)])])]),(.leaf 1 1 [2,3,5,151] [(149,148,74),(7,5,3),(13,3,6)]),(.leaf 1 1 [2,3,5,151] [(149,148,74),(7,5,3),(13,4,6)]),(.mismatch 152),(.mismatch 151),(.mismatch 150),(.split 5 5 [(.mismatch 150),(.leaf 2 1 [2,3,37,149] [(151,1,75),(13,9,6),(5,3,2)]),(.mismatch 3),(.split 2 8 [(.leaf 1 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 150 1 [3,7,37] [(149,148,74),(13,1,6),(5,3,2)]),(.leaf 1 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 1 4 [3,151] [(7,3,3),(5,1,2)]),(.leaf 1 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 150 1 [3,7,37] [(149,148,74),(13,1,6),(5,3,2)]),(.leaf 1 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 3 2 [3,7,37] [(149,75,74),(13,5,6),(5,3,2)])]),(.split 3 9 [(.leaf 2 1 [2,37,149] [(7,6,3)]),(.leaf 3 1 [2,7,37] [(13,10,6),(5,2,2)]),(.leaf 2 1 [2,37,149] [(7,6,3)]),(.leaf 2 1 [2,37,149] [(7,6,3)]),(.leaf 152 3 [2,151] [(7,3,3)]),(.leaf 2 1 [2,37,149] [(7,6,3)]),(.leaf 2 1 [2,37,149] [(7,6,3)]),(.leaf 152 3 [2,151] [(7,3,3)]),(.leaf 2 1 [2,37,149] [(7,6,3)])])]),(.leaf 1 1 [2,3,5,151] [(149,148,74),(7,5,3),(13,9,6)]),(.leaf 1 1 [2,3,5,151] [(149,148,74),(7,5,3),(13,10,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 2),(.mismatch 1)]),11173,22499,5⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good15 : good data15 = true := by decide +kernel

def data16 : Datum := ⟨⟨3,3,150,3,3,[(149,1,0),(151,0,1)]⟩,(.split 7 7 [(.split 5 5 [(.leaf 3 1 [2,3,37] [(151,2,75),(7,3,3)]),(.leaf 3 1 [2,3,37] [(151,2,75),(7,3,3)]),(.split 2 8 [(.leaf 2 2 [3,149] [(7,1,3),(5,2,2)]),(.leaf 152 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 153 1 [3,5,19] [(149,2,74),(151,1,75)]),(.leaf 3 2 [3,5,37] [(149,75,74),(151,1,75)]),(.leaf 2 2 [3,149] [(7,1,3),(5,2,2)]),(.leaf 152 1 [3,151] [(7,5,3),(5,4,2)]),(.leaf 153 1 [3,5,19] [(149,2,74),(151,1,75)]),(.leaf 3 2 [3,5,37] [(149,75,74),(151,1,75)])]),(.leaf 3 1 [2,3,37] [(151,2,75),(7,3,3)]),(.leaf 3 1 [2,3,37] [(151,2,75),(7,3,3)])]),(.mismatch 153),(.mismatch 152),(.mismatch 151),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),11173,22499,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good16 : good data16 = true := by decide +kernel

def data17 : Datum := ⟨⟨3,3,150,6,6,[(149,2,1),(151,1,2)]⟩,(.split 7 7 [(.split 5 5 [(.leaf 1 1 [2,3,19] [(149,147,74),(5,1,2)]),(.leaf 151 1 [2,3,37] [(151,149,75),(7,4,3)]),(.leaf 151 1 [2,3,37] [(151,149,75),(7,4,3)]),(.leaf 1 1 [2,3,19] [(149,147,74),(5,4,2)]),(.split 2 8 [(.leaf 2 2 [3,151] [(7,1,3),(5,3,2)]),(.leaf 1 2 [3,5,19] [(149,148,74),(151,75,75)]),(.leaf 151 1 [3,5,37] [(149,148,74),(151,149,75)]),(.leaf 152 1 [3,149] [(7,5,3),(5,1,2)]),(.leaf 2 2 [3,151] [(7,1,3),(5,3,2)]),(.leaf 1 2 [3,5,19] [(149,148,74),(151,75,75)]),(.leaf 151 1 [3,5,37] [(149,148,74),(151,149,75)]),(.leaf 152 1 [3,149] [(7,5,3),(5,1,2)])])]),(.mismatch 153),(.mismatch 152),(.mismatch 151),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),11172,22499,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good17 : good data17 = true := by decide +kernel

def data18 : Datum := ⟨⟨3,3,151,6,3,[(149,2,0),(151,1,1)]⟩,(.split 7 7 [(.mismatch 154),(.mismatch 153),(.mismatch 152),(.split 17 17 [(.mismatch 153),(.mismatch 152),(.leaf 154 1 [2,3,19] [(151,1,75),(17,3,8)]),(.leaf 1 1 [2,3,19] [(151,150,75),(17,4,8)]),(.leaf 152 1 [2,3,5,149] [(7,1,3),(17,3,8)]),(.leaf 3 1 [2,3,5,149] [(7,6,3),(17,8,8)]),(.leaf 3 1 [2,3,5,149] [(7,6,3),(17,9,8)]),(.leaf 1 1 [2,3,19] [(151,150,75),(17,8,8)]),(.leaf 1 1 [2,3,19] [(151,150,75),(17,9,8)]),(.leaf 154 1 [2,3,19] [(151,1,75),(17,10,8)]),(.leaf 3 1 [2,3,5,149] [(7,6,3),(17,13,8)]),(.leaf 152 1 [2,3,5,149] [(7,1,3),(17,10,8)]),(.leaf 1 1 [2,3,19] [(151,150,75),(17,13,8)]),(.leaf 3 1 [2,3,5,149] [(7,6,3),(17,16,8)]),(.mismatch 3),(.mismatch 2),(.leaf 3 1 [2,3,5,149] [(7,6,3),(17,2,8)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),11172,22499,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good18 : good data18 = true := by decide +kernel

def data19 : Datum := ⟨⟨3,3,165,5,5,[(163,2,0),(167,0,2)]⟩,(.split 7 7 [(.mismatch 168),(.mismatch 167),(.mismatch 166),(.split 11 11 [(.leaf 2 1 [2,3,5,41,83] [(163,162,81),(7,5,3),(11,2,5)]),(.leaf 1 1 [2,3,5,83,167] [(163,161,81),(7,4,3),(11,2,5)]),(.split 3 9 [(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)]),(.split 2 8 [(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 3 4 [5,41,163] [(7,5,3),(3,1,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 1 4 [5,83,167] [(7,1,3),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 166 1 [5,41,163] [(7,1,3),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 166 1 [5,41,163] [(7,1,3),(3,2,1)])]),(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)]),(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)]),(.split 2 8 [(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 2 3 [5,41,83] [(167,56,83),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 1 4 [5,83,167] [(7,1,3),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 2 3 [5,41,83] [(167,56,83),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 2 3 [5,41,83] [(167,56,83),(3,2,1)])]),(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)]),(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)]),(.split 2 8 [(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 3 4 [5,41,163] [(7,5,3),(3,1,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 1 4 [5,83,167] [(7,1,3),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 166 1 [5,41,163] [(7,1,3),(3,2,1)]),(.leaf 1 1 [5,83,167] [(7,4,3),(3,2,1)]),(.leaf 166 1 [5,41,163] [(7,1,3),(3,2,1)])]),(.leaf 2 1 [2,5,41,83] [(167,1,83),(7,5,3)])]),(.leaf 168 1 [2,3,5,83,167] [(163,2,81),(7,3,3),(11,6,5)]),(.leaf 2 1 [2,3,5,41,83] [(163,162,81),(7,5,3),(11,6,5)]),(.leaf 1 1 [2,3,5,83,167] [(163,161,81),(7,4,3),(11,6,5)]),(.leaf 1 1 [2,3,5,83,167] [(163,161,81),(7,4,3),(11,7,5)]),(.leaf 1 1 [2,3,5,83,167] [(163,161,81),(7,4,3),(11,8,5)]),(.leaf 2 1 [2,3,5,41,83] [(163,162,81),(7,5,3),(11,10,5)]),(.leaf 1 1 [2,3,5,83,167] [(163,161,81),(7,4,3),(11,10,5)]),(.leaf 168 1 [2,3,5,83,167] [(163,2,81),(7,3,3),(11,2,5)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),13526,27221,5⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good19 : good data19 = true := by decide +kernel

def data20 : Datum := ⟨⟨3,3,179,3,6,[(179,1,1),(181,0,2)]⟩,(.split 7 7 [(.mismatch 182),(.mismatch 181),(.mismatch 180),(.split 3 9 [(.leaf 1 1 [2,5,181] [(179,178,89),(7,4,3),(3,1,1)]),(.leaf 3 1 [2,59,89] [(179,1,89),(7,6,3),(3,1,1)]),(.leaf 182 1 [2,5,181] [(179,1,89),(7,3,3),(3,1,1)]),(.leaf 1 1 [2,5,181] [(179,178,89),(7,4,3),(3,1,1)]),(.leaf 3 1 [2,59,89] [(179,1,89),(7,6,3),(3,1,1)]),(.leaf 1 3 [2,5,181] [(179,119,89),(7,6,3),(3,2,1)]),(.leaf 1 1 [2,5,181] [(179,178,89),(7,4,3),(3,1,1)]),(.leaf 3 1 [2,59,89] [(179,1,89),(7,6,3),(3,1,1)]),(.leaf 182 1 [2,5,181] [(179,1,89),(7,3,3),(3,1,1)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),16108,32399,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good20 : good data20 = true := by decide +kernel

def data21 : Datum := ⟨⟨3,3,180,3,3,[(179,1,0),(181,0,1)]⟩,(.leaf 183 1 [2,3,5,7,13] [(179,2,89),(181,1,90)]),16108,32399,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good21 : good data21 = true := by decide +kernel

def data22 : Datum := ⟨⟨3,3,180,6,6,[(179,2,1),(181,1,2)]⟩,(.split 7 7 [(.mismatch 182),(.mismatch 181),(.split 5 5 [(.leaf 1 1 [2,3,13] [(179,177,89),(7,3,3),(5,1,2)]),(.leaf 183 1 [2,3,13,181] [(179,1,89),(7,3,3),(5,4,2)]),(.leaf 2 1 [2,3,181] [(179,178,89),(7,4,3),(5,4,2)]),(.leaf 1 1 [2,3,13] [(179,177,89),(7,3,3),(5,4,2)]),(.leaf 2 1 [2,3,181] [(179,178,89),(7,4,3),(5,1,2)])]),(.split 5 5 [(.leaf 2 1 [2,3,181] [(179,178,89),(7,5,3),(5,2,2)]),(.leaf 1 1 [2,3,13] [(179,177,89),(7,4,3),(5,2,2)]),(.leaf 1 1 [2,3,13] [(179,177,89),(7,4,3),(5,3,2)]),(.leaf 181 1 [2,3,89] [(181,179,90),(7,2,3),(5,4,2)]),(.leaf 183 1 [2,3,13,181] [(179,1,89),(7,4,3),(5,2,2)])]),(.mismatch 3),(.mismatch 2),(.split 5 5 [(.split 3 9 [(.leaf 182 1 [2,179] [(7,6,3)]),(.leaf 181 1 [2,89] [(179,178,89),(5,1,2)]),(.leaf 182 1 [2,179] [(7,6,3)]),(.leaf 182 1 [2,179] [(7,6,3)]),(.leaf 2 3 [2,181] [(5,4,2),(3,2,1)]),(.leaf 182 1 [2,179] [(7,6,3)]),(.leaf 182 1 [2,179] [(7,6,3)]),(.leaf 181 1 [2,89] [(179,178,89),(5,1,2)]),(.leaf 182 1 [2,179] [(7,6,3)])]),(.leaf 181 1 [2,3,89] [(181,179,90),(7,5,3),(5,2,2)]),(.leaf 2 1 [2,3,181] [(179,178,89),(7,1,3),(5,4,2)]),(.split 3 9 [(.leaf 181 1 [2,89] [(179,178,89),(5,4,2)]),(.leaf 181 1 [2,89] [(179,178,89),(5,4,2)]),(.leaf 2 1 [2,5,181] [(179,178,89),(7,1,3),(3,1,1)]),(.leaf 3 3 [2,89,179] [(181,121,90),(3,2,1)]),(.leaf 2 3 [2,5,181] [(179,119,89),(7,5,3),(3,2,1)]),(.leaf 2 1 [2,5,181] [(179,178,89),(7,1,3),(3,1,1)]),(.leaf 181 1 [2,89] [(179,178,89),(5,4,2)]),(.leaf 181 1 [2,89] [(179,178,89),(5,4,2)]),(.leaf 2 1 [2,5,181] [(179,178,89),(7,1,3),(3,1,1)])]),(.leaf 2 1 [2,3,181] [(179,178,89),(7,1,3),(5,1,2)])])]),16107,32399,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good22 : good data22 = true := by decide +kernel

def data23 : Datum := ⟨⟨3,3,181,6,3,[(179,2,0),(181,1,1)]⟩,(.split 5 5 [(.split 7 7 [(.mismatch 182),(.leaf 2 1 [2,3,13,181] [(179,178,89),(5,2,2),(7,3,3)]),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,1,2),(7,3,3)]),(.leaf 2 1 [2,3,13,181] [(179,178,89),(5,2,2),(7,5,3)]),(.mismatch 3),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,1,2),(7,6,3)]),(.split 2 8 [(.leaf 3 1 [3,179] [(5,3,2),(7,2,3)]),(.leaf 184 1 [3,13,61] [(179,2,89)]),(.leaf 3 1 [3,179] [(5,3,2),(7,2,3)]),(.leaf 184 1 [3,13,61] [(179,2,89)]),(.leaf 184 4 [3,13,61] [(179,90,89)]),(.leaf 184 1 [3,13,61] [(179,2,89)]),(.leaf 3 1 [3,179] [(5,3,2),(7,2,3)]),(.leaf 184 1 [3,13,61] [(179,2,89)])])]),(.mismatch 184),(.split 7 7 [(.mismatch 182),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,3,2),(7,2,3)]),(.leaf 2 1 [2,3,13,181] [(179,178,89),(5,4,2),(7,4,3)]),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,3,2),(7,4,3)]),(.mismatch 3),(.split 3 9 [(.leaf 182 1 [2,179] [(7,5,3)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 182 1 [2,179] [(7,5,3)]),(.leaf 182 1 [2,179] [(7,5,3)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 182 1 [2,179] [(7,5,3)]),(.leaf 182 1 [2,179] [(7,5,3)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 182 1 [2,179] [(7,5,3)])]),(.leaf 2 1 [2,3,13,181] [(179,178,89),(5,4,2),(7,1,3)])]),(.split 7 7 [(.mismatch 182),(.split 3 9 [(.leaf 3 3 [2,179] [(7,6,3)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 3 1 [2,179] [(181,1,90),(3,2,1)]),(.leaf 3 3 [2,179] [(7,6,3)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 1 3 [2,13,61] [(179,59,89),(3,2,1)]),(.leaf 182 1 [2,5,179] [(181,180,90),(7,1,3),(3,2,1)]),(.leaf 1 1 [2,13,61] [(179,177,89),(3,2,1)]),(.leaf 3 1 [2,179] [(181,1,90),(3,2,1)])]),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,4,2),(7,3,3)]),(.split 2 8 [(.leaf 3 1 [3,179] [(5,1,2),(7,6,3)]),(.leaf 1 2 [3,13,61] [(179,178,89)]),(.leaf 3 1 [3,179] [(5,1,2),(7,6,3)]),(.leaf 184 1 [3,13,61] [(179,2,89)]),(.leaf 184 4 [3,13,61] [(179,90,89)]),(.leaf 1 2 [3,13,61] [(179,178,89)]),(.leaf 3 1 [3,179] [(5,1,2),(7,6,3)]),(.leaf 184 1 [3,13,61] [(179,2,89)])]),(.mismatch 3),(.leaf 1 1 [2,3,13,61] [(181,180,90),(5,4,2),(7,6,3)]),(.leaf 184 1 [2,3,13,61] [(181,1,90),(5,2,2),(7,1,3)])]),(.mismatch 1)]),16107,32399,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good23 : good data23 = true := by decide +kernel

def data24 : Datum := ⟨⟨3,3,191,3,6,[(191,1,1),(193,0,2)]⟩,(.leaf 1 1 [2,3,193] [(191,190,95)]),18334,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good24 : good data24 = true := by decide +kernel

def data25 : Datum := ⟨⟨3,3,192,3,3,[(191,1,0),(193,0,1)]⟩,(.leaf 1 1 [2,3,97,193] [(191,190,95)]),18334,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good25 : good data25 = true := by decide +kernel

def data26 : Datum := ⟨⟨3,3,192,6,6,[(191,2,1),(193,1,2)]⟩,(.leaf 1 1 [2,3,97] [(191,189,95)]),18333,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good26 : good data26 = true := by decide +kernel

def data27 : Datum := ⟨⟨3,3,193,6,3,[(191,2,0),(193,1,1)]⟩,(.leaf 1 1 [2,3,5,13,97] [(191,189,95)]),18333,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good27 : good data27 = true := by decide +kernel

def data28 : Datum := ⟨⟨3,3,195,5,5,[(193,2,0),(197,0,2)]⟩,(.split 5 5 [(.split 3 9 [(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 2 3 [2,7,13,97] [(193,64,96),(197,66,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,2,2),(3,1,1)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 1 3 [2,13,197] [(193,128,96),(5,2,2),(3,1,1)]),(.leaf 2 1 [2,13,97] [(5,2,2),(3,1,1),(7,1,3)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 197 3 [2,7,13,97] [(193,129,96),(197,131,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 2 1 [2,13,97] [(5,2,2),(3,1,1),(7,4,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.split 2 8 [(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 1 12 [13,197] [(7,4,2)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 197 2 [13,97] [(3,2,1)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 197 4 [13,97] [(7,5,2)])]),(.leaf 2 1 [2,13,97] [(5,2,2),(3,1,1),(7,1,3)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.split 2 8 [(.leaf 196 4 [13,97,193] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 3 2 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 3 2 [13,97,193] [(3,2,1)])]),(.split 2 8 [(.leaf 2 2 [7,13,97] [(3,2,1)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 2 2 [7,13,97] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)])])]),(.split 3 9 [(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 2 3 [2,7,13,97] [(193,64,96),(197,66,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 2 1 [2,13,97] [(5,3,2),(3,1,1),(7,4,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.split 2 8 [(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 1 12 [13,197] [(7,4,2)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 197 2 [13,97] [(3,2,1)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 197 4 [13,97] [(7,5,2)])]),(.leaf 2 1 [2,13,97] [(5,3,2),(3,1,1),(7,1,3)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 197 3 [2,7,13,97] [(193,129,96),(197,131,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,4,2),(3,2,1)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 1 3 [2,13,197] [(193,128,96),(5,4,2),(3,2,1)]),(.leaf 2 1 [2,13,97] [(5,3,2),(3,1,1),(7,1,3)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.split 2 8 [(.leaf 196 4 [13,97,193] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 3 2 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 3 2 [13,97,193] [(3,2,1)])]),(.split 2 8 [(.leaf 2 2 [7,13,97] [(3,2,1)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 2 2 [7,13,97] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)])])]),(.split 3 9 [(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 2 3 [2,7,13,97] [(193,64,96),(197,66,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 197 1 [2,13,97] [(5,4,2),(3,1,1),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 197 1 [2,13,97] [(5,4,2),(3,1,1),(7,6,3)]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 198 1 [2,5,13,197] [(193,2,96),(3,2,1),(11,3,5)]),(.leaf 2 1 [2,13,97] [(197,1,98),(11,6,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,2,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,6,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,10,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 197 3 [2,7,13,97] [(193,129,96),(197,131,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,13,197] [(193,128,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,1,2),(3,2,1)]),(.leaf 1 3 [2,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 1 3 [2,13,197] [(193,128,96),(5,1,2),(3,2,1)]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 198 1 [2,5,13,197] [(193,2,96),(3,2,1),(11,3,5)]),(.leaf 2 1 [2,13,97] [(197,1,98),(11,6,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,2,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,6,5)]),(.leaf 1 3 [2,7,13,197] [(5,1,2),(11,10,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.split 2 8 [(.leaf 196 4 [13,97,193] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)]),(.leaf 197 3 [7,13,97] [(3,2,1)]),(.leaf 196 1 [13,97,193] [(3,2,1)])]),(.split 7 7 [(.mismatch 196),(.leaf 2 1 [2,13,97] [(5,4,2),(3,1,1),(7,3,3)]),(.leaf 197 1 [2,13,97] [(5,4,2),(3,1,1),(7,3,3)]),(.leaf 2 1 [2,13,97] [(5,4,2),(3,1,1),(7,5,3)]),(.mismatch 3),(.leaf 197 1 [2,13,97] [(5,4,2),(3,1,1),(7,6,3)]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 196 3 [2,13,97,193] [(197,65,98),(5,1,2),(3,2,1),(7,2,3),(11,4,5)]),(.leaf 2 1 [2,13,97] [(197,1,98),(11,6,5)]),(.leaf 2 1 [2,13,97] [(197,1,98),(11,7,5)]),(.leaf 2 1 [2,13,97] [(197,1,98),(11,8,5)]),(.leaf 196 3 [2,13,97,193] [(197,65,98),(5,1,2),(3,2,1),(7,2,3),(11,9,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])])]),(.split 19 19 [(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,3,9)]),(.split 7 7 [(.mismatch 196),(.split 2 8 [(.leaf 1 1 [3,13,197] [(19,2,9),(7,2,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,3,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,2,3)]),(.leaf 1 4 [3,13,197] [(19,10,9),(7,4,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,2,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,3,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,2,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,3,3)])]),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 2 1 [2,5,13,97] [(19,3,9),(7,4,3),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 2 1 [2,5,13,97] [(19,3,9),(7,4,3),(3,1,1)])]),(.split 2 8 [(.leaf 1 1 [3,13,197] [(19,2,9),(7,4,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,5,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,4,3)]),(.leaf 1 4 [3,13,197] [(19,10,9),(7,1,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,4,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,5,3)]),(.leaf 1 1 [3,13,197] [(19,2,9),(7,4,3)]),(.leaf 198 1 [3,13,197] [(19,9,9),(7,5,3)])]),(.mismatch 3),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 1 3 [2,13,197] [(5,3,2),(11,5,5)]),(.leaf 1 3 [2,13,197] [(5,3,2),(11,9,5)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,1,2),(7,1,3),(3,2,1),(11,8,5)]),(.leaf 196 3 [2,13,97,193] [(197,65,98),(5,3,2),(7,4,3),(3,1,1),(11,5,5)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,1,2),(7,1,3),(3,2,1),(11,10,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 2 8 [(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)])])]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,3,9),(7,1,3),(11,5,5)]),(.split 13 13 [(.leaf 2 1 [2,3,5,97] [(193,192,96),(197,1,98),(7,1,3),(13,2,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,2,6)]),(.leaf 3 1 [2,3,97,193] [(5,1,2),(7,2,3),(11,7,5)]),(.leaf 2 1 [2,3,5,97] [(193,192,96),(197,1,98),(7,1,3),(13,5,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,5,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,6,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,7,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,8,6)]),(.leaf 3 1 [2,3,97,193] [(5,1,2),(7,2,3),(11,7,5)]),(.leaf 2 1 [2,3,5,97] [(193,192,96),(197,1,98),(7,1,3),(13,11,6)]),(.leaf 1 1 [2,3,7,197] [(11,5,5),(13,11,6)]),(.leaf 3 1 [2,3,97,193] [(5,1,2),(7,2,3),(11,7,5)]),(.leaf 3 1 [2,3,97,193] [(5,1,2),(7,2,3),(11,7,5)])]),(.split 3 9 [(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,7,5),(3,1,1)]),(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,7,5),(3,1,1)]),(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 1 1 [2,7,13,197] [(5,4,2),(11,6,5)]),(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,7,5),(3,1,1)])]),(.leaf 198 1 [2,3,13,197] [(193,2,96),(5,1,2),(7,1,3),(11,6,5)]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,3,9),(7,1,3),(11,9,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 196 1 [2,3,13,97,193] [(5,4,2),(19,8,9)]),(.split 7 7 [(.mismatch 196),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,5,9),(7,3,3),(11,5,5)]),(.leaf 197 1 [2,3,5,13,97] [(193,1,96),(19,10,9),(7,2,3),(11,3,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,6,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,7,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 198 1 [2,13,197] [(193,2,96),(5,1,2),(3,2,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 198 1 [2,13,197] [(193,2,96),(5,1,2),(3,2,1)])]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,5,9),(7,5,3),(11,5,5)]),(.leaf 197 1 [2,3,5,13,97] [(193,1,96),(19,10,9),(7,4,3),(11,3,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,6,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,7,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 3),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 1 3 [2,13,197] [(5,3,2),(11,5,5)]),(.leaf 1 3 [2,13,197] [(5,3,2),(11,9,5)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,1,2),(7,1,3),(3,2,1),(11,8,5)]),(.leaf 196 3 [2,13,97,193] [(197,65,98),(5,3,2),(7,4,3),(3,1,1),(11,5,5)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,1,2),(7,1,3),(3,2,1),(11,10,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 2 8 [(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)])])]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.split 3 9 [(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,5,5),(3,2,1)]),(.leaf 196 1 [2,13,97,193] [(197,195,98),(5,4,2),(7,6,3),(11,1,5),(3,2,1)]),(.leaf 1 3 [2,7,13,197] [(5,3,2),(11,5,5)]),(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,5,5),(3,2,1)]),(.leaf 2 3 [2,5,13,97] [(193,64,96),(11,9,5),(3,2,1)]),(.leaf 1 3 [2,7,13,197] [(5,3,2),(11,5,5)]),(.leaf 2 1 [2,5,13,97] [(193,192,96),(11,5,5),(3,2,1)]),(.leaf 196 1 [2,13,97,193] [(197,195,98),(5,4,2),(7,6,3),(11,1,5),(3,2,1)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,1,2),(7,2,3),(11,6,5),(3,2,1)])]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,5,9),(7,1,3),(11,6,5)]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,5,9),(7,1,3),(11,7,5)]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,5,9),(7,1,3),(11,8,5)]),(.leaf 198 1 [2,3,13,197] [(193,2,96),(5,1,2),(7,1,3),(11,7,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 196 1 [2,3,13,97,193] [(5,4,2),(19,10,9)]),(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,8,9)]),(.leaf 196 1 [2,3,13,97,193] [(5,4,2),(19,12,9)]),(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,10,9)]),(.leaf 196 1 [2,3,13,97,193] [(5,4,2),(19,14,9)]),(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,12,9)]),(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,13,9)]),(.mismatch 198),(.mismatch 197),(.mismatch 196),(.split 7 7 [(.mismatch 196),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,16,9),(7,3,3),(11,5,5)]),(.leaf 197 1 [2,3,5,13,97] [(193,1,96),(19,2,9),(7,2,3),(11,3,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,6,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,7,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,2,3),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 198 1 [2,13,197] [(193,2,96),(5,1,2),(3,2,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,3,3)]),(.leaf 198 1 [2,13,197] [(193,2,96),(5,1,2),(3,2,1)])]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,16,9),(7,5,3),(11,5,5)]),(.leaf 197 1 [2,3,5,13,97] [(193,1,96),(19,2,9),(7,4,3),(11,3,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,6,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,7,5)]),(.leaf 1 1 [2,3,13,197] [(193,191,96),(5,4,2),(7,4,3),(11,8,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 3),(.split 3 9 [(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 3 [2,13,197] [(193,128,96),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 2 8 [(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 1 12 [13,197] [(7,4,2)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 1 6 [13,197] [(193,64,96),(19,12,9)]),(.leaf 1 3 [13,197] [(7,2,2)]),(.leaf 198 1 [7,13,197] [(193,2,96),(19,3,9)])]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.leaf 1 1 [2,13,197] [(193,191,96),(7,6,3)]),(.split 2 8 [(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 3 4 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)]),(.leaf 3 1 [13,97,193] [(3,2,1)]),(.leaf 196 3 [13,97,193] [(3,2,1)])])]),(.split 11 11 [(.mismatch 198),(.mismatch 197),(.mismatch 196),(.split 2 8 [(.leaf 1 1 [3,7,13,197] [(193,191,96),(5,4,2),(19,15,9),(11,4,5)]),(.leaf 198 1 [3,13,197] [(19,3,9),(7,1,3)]),(.leaf 1 1 [3,7,13,197] [(193,191,96),(5,4,2),(19,15,9),(11,4,5)]),(.leaf 1 4 [3,7,13,197] [(193,96,96),(5,1,2),(19,18,9),(11,1,5)]),(.leaf 1 1 [3,7,13,197] [(193,191,96),(5,4,2),(19,15,9),(11,4,5)]),(.leaf 198 1 [3,13,197] [(19,3,9),(7,1,3)]),(.leaf 1 1 [3,7,13,197] [(193,191,96),(5,4,2),(19,15,9),(11,4,5)]),(.leaf 198 1 [3,13,197] [(19,3,9),(7,1,3)])]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,16,9),(7,1,3),(11,6,5)]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,16,9),(7,1,3),(11,7,5)]),(.leaf 2 1 [2,3,5,13,97] [(193,192,96),(19,16,9),(7,1,3),(11,8,5)]),(.leaf 198 1 [2,3,13,197] [(193,2,96),(5,1,2),(7,1,3),(11,7,5)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 3 1 [2,3,13,97,193] [(5,1,2),(19,18,9)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 3 9 [(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 2 3 [2,7,13,97] [(193,64,96),(197,66,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,5,13,197] [(193,128,96),(7,3,3)]),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,3,3)]),(.leaf 1 3 [2,5,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,6,3)]),(.split 17 17 [(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,3,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,3,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,6,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,7,8)]),(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,11,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,12,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,14,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,14,8)]),(.leaf 197 1 [2,7,13,97] [(197,196,98),(5,1,2),(17,6,8)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.leaf 197 3 [2,7,13,97] [(193,129,96),(197,131,98),(3,1,1)]),(.split 7 7 [(.mismatch 196),(.leaf 1 3 [2,5,13,197] [(193,128,96),(7,3,3)]),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,3,3)]),(.leaf 1 3 [2,5,13,197] [(193,128,96),(7,6,3)]),(.mismatch 3),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,6,3)]),(.split 17 17 [(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,3,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,3,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,6,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,7,8)]),(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,11,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,12,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,14,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,14,8)]),(.leaf 197 1 [2,7,13,97] [(197,196,98),(5,1,2),(17,6,8)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])]),(.leaf 2 1 [2,7,13,97] [(193,192,96),(197,1,98),(3,2,1)]),(.split 7 7 [(.mismatch 196),(.leaf 197 3 [2,13,97] [(5,2,2),(3,2,1),(7,3,3)]),(.leaf 1 1 [2,5,13,197] [(193,191,96),(7,3,3)]),(.leaf 197 3 [2,13,97] [(5,2,2),(3,2,1),(7,6,3)]),(.mismatch 3),(.leaf 1 1 [2,5,13,197] [(193,191,96),(7,6,3)]),(.leaf 198 1 [2,13,197] [(193,2,96),(5,2,2),(3,1,1)])]),(.split 7 7 [(.mismatch 196),(.leaf 2 1 [2,13,97] [(5,1,2),(3,1,1),(7,3,3)]),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,3,3)]),(.leaf 2 1 [2,13,97] [(5,1,2),(3,1,1),(7,5,3)]),(.mismatch 3),(.leaf 197 1 [2,13,97] [(5,1,2),(3,1,1),(7,6,3)]),(.split 17 17 [(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,3,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,3,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,5,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,6,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,7,8)]),(.mismatch 198),(.mismatch 197),(.mismatch 196),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,11,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,12,8)]),(.leaf 3 1 [2,13,97,193] [(197,2,98),(5,2,2),(17,14,8)]),(.leaf 2 1 [2,13,97] [(193,192,96),(7,1,3),(17,14,8)]),(.leaf 197 1 [2,7,13,97] [(197,196,98),(5,1,2),(17,6,8)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)])])])]),18911,38021,6⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good28 : good data28 = true := by decide +kernel

def data29 : Datum := ⟨⟨4,3,102,6,6,[(101,2,1),(103,1,2)]⟩,(.split 7 7 [(.mismatch 105),(.mismatch 104),(.mismatch 103),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5148,10403,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good29 : good data29 = true := by decide +kernel

def data30 : Datum := ⟨⟨4,3,103,6,3,[(101,2,0),(103,1,1)]⟩,(.split 13 13 [(.mismatch 104),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,2,6)]),(.leaf 4 1 [2,3,5,17] [(101,1,50),(103,2,51),(13,6,6)]),(.leaf 4 1 [2,3,5,17] [(101,1,50),(103,2,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7] [(101,99,50),(103,102,51),(13,8,6)]),(.leaf 106 1 [2,3,5,7,17] [(101,2,50),(103,1,51),(13,10,6)]),(.mismatch 4),(.mismatch 3),(.leaf 4 1 [2,3,5,17] [(101,1,50),(103,2,51),(13,2,6)]),(.leaf 106 1 [2,3,5,7,17] [(101,2,50),(103,1,51),(13,1,6)])]),5148,10403,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good30 : good data30 = true := by decide +kernel

def data31 : Datum := ⟨⟨4,3,108,6,6,[(107,2,1),(109,1,2)]⟩,(.split 11 11 [(.mismatch 110),(.mismatch 109),(.leaf 2 1 [2,3,109] [(107,106,53),(11,4,5)]),(.leaf 2 1 [2,3,109] [(107,106,53),(11,5,5)]),(.split 3 9 [(.leaf 110 1 [2,53,107] [(109,108,54),(3,2,1)]),(.leaf 1 1 [2,5] [(107,105,53),(3,2,1)]),(.leaf 3 1 [2,53,107] [(109,1,54),(3,2,1)]),(.leaf 3 3 [2,53,107] [(109,73,54),(3,2,1)]),(.leaf 1 1 [2,5] [(107,105,53),(3,2,1)]),(.leaf 1 3 [2,5] [(107,35,53),(3,2,1)]),(.leaf 110 1 [2,53,107] [(109,108,54),(3,2,1)]),(.leaf 1 1 [2,5] [(107,105,53),(3,2,1)]),(.leaf 3 1 [2,53,107] [(109,1,54),(3,2,1)])]),(.leaf 1 1 [2,3,5] [(109,108,54),(11,6,5)]),(.leaf 1 1 [2,3,5] [(109,108,54),(11,7,5)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.leaf 2 1 [2,3,109] [(107,106,53),(11,1,5)])]),5775,11663,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good31 : good data31 = true := by decide +kernel

def data32 : Datum := ⟨⟨4,3,109,6,3,[(107,2,0),(109,1,1)]⟩,(.split 7 7 [(.mismatch 112),(.mismatch 111),(.mismatch 110),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5775,11663,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good32 : good data32 = true := by decide +kernel

def data33 : Datum := ⟨⟨4,3,138,6,6,[(137,2,1),(139,1,2)]⟩,(.split 5 5 [(.mismatch 140),(.split 2 8 [(.leaf 1 1 [3,7,23] [(137,135,68),(139,138,69)]),(.leaf 2 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 1 1 [3,7,23] [(137,135,68),(139,138,69)]),(.leaf 1 4 [3,7,23] [(137,68,68),(139,104,69)]),(.leaf 1 1 [3,7,23] [(137,135,68),(139,138,69)]),(.leaf 2 1 [3,23,139] [(137,136,68),(5,3,2)]),(.leaf 1 1 [3,7,23] [(137,135,68),(139,138,69)]),(.leaf 2 1 [3,23,139] [(137,136,68),(5,3,2)])]),(.mismatch 3),(.mismatch 2),(.leaf 139 1 [2,3,17,23] [(139,137,69),(5,3,2)])]),9450,19043,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good33 : good data33 = true := by decide +kernel

def data34 : Datum := ⟨⟨4,3,139,6,3,[(137,2,0),(139,1,1)]⟩,(.split 5 5 [(.mismatch 140),(.mismatch 4),(.mismatch 3),(.split 11 11 [(.leaf 4 1 [2,3,17,23] [(137,1,68),(139,2,69),(11,4,5)]),(.mismatch 142),(.mismatch 141),(.mismatch 140),(.split 17 17 [(.leaf 1 1 [2,3,7,47] [(139,138,69),(11,5,5),(17,1,8)]),(.leaf 1 1 [2,3,7,47] [(139,138,69),(11,5,5),(17,2,8)]),(.leaf 4 1 [2,3,23] [(137,1,68),(17,6,8)]),(.leaf 1 1 [2,3,7,47] [(139,138,69),(11,5,5),(17,4,8)]),(.leaf 140 1 [2,3,23,137] [(139,138,69),(11,1,5),(17,8,8)]),(.leaf 3 1 [2,3,23,137] [(139,1,69),(11,7,5),(17,8,8)]),(.leaf 3 1 [2,3,23,137] [(139,1,69),(11,7,5),(17,9,8)]),(.leaf 1 1 [2,3,7,47] [(139,138,69),(11,5,5),(17,8,8)]),(.leaf 1 1 [2,3,7,47] [(139,138,69),(11,5,5),(17,9,8)]),(.leaf 140 1 [2,3,23,137] [(139,138,69),(11,1,5),(17,13,8)]),(.leaf 3 1 [2,3,23,137] [(139,1,69),(11,7,5),(17,13,8)]),(.mismatch 142),(.mismatch 141),(.leaf 3 1 [2,3,23,137] [(139,1,69),(11,7,5),(17,16,8)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 1 1 [2,3,7,47] [(137,135,68),(5,4,2),(11,6,5)]),(.leaf 1 1 [2,3,7,47] [(137,135,68),(5,4,2),(11,7,5)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.split 7 7 [(.mismatch 140),(.split 13 13 [(.leaf 1 1 [2,3,5,47] [(137,135,68),(139,138,69),(13,1,6)]),(.mismatch 142),(.mismatch 141),(.mismatch 140),(.leaf 2 1 [2,3,23,139] [(137,136,68),(5,1,2),(13,6,6)]),(.leaf 2 1 [2,3,23,139] [(137,136,68),(5,1,2),(13,7,6)]),(.leaf 2 1 [2,3,23,139] [(137,136,68),(5,1,2),(13,8,6)]),(.leaf 142 1 [2,3,23,47] [(137,2,68),(139,1,69),(13,6,6)]),(.leaf 1 1 [2,3,5,47] [(137,135,68),(139,138,69),(13,9,6)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.leaf 1 1 [2,3,5,47] [(137,135,68),(7,3,3)]),(.mismatch 4),(.mismatch 3),(.leaf 1 1 [2,3,5,47] [(137,135,68),(7,6,3)]),(.split 3 9 [(.leaf 3 3 [2,23,137] [(7,3,3)]),(.leaf 2 3 [2,23,139] [(5,2,2),(3,1,1)]),(.leaf 1 3 [2,5,7,47] [(137,45,68),(139,46,69),(3,1,1)]),(.leaf 3 3 [2,23,137] [(7,3,3)]),(.leaf 3 1 [2,23,137] [(5,2,2),(3,1,1)]),(.leaf 142 3 [2,23,47] [(5,2,2),(3,1,1)]),(.leaf 1 1 [2,5,7,47] [(137,135,68),(139,138,69),(3,1,1)]),(.leaf 3 1 [2,23,137] [(5,2,2),(3,1,1)]),(.leaf 142 3 [2,23,47] [(139,93,69),(5,2,2),(7,5,3)])])])]),9450,19043,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good34 : good data34 = true := by decide +kernel

def data35 : Datum := ⟨⟨4,3,150,6,6,[(149,2,1),(151,1,2)]⟩,(.split 5 5 [(.leaf 1 1 [2,3,19] [(149,147,74),(5,1,2)]),(.mismatch 4),(.split 3 9 [(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 1 3 [2,19] [(151,50,15)]),(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 1 3 [2,19] [(151,50,15)]),(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 1 1 [2,19] [(151,150,15)]),(.leaf 4 3 [2,7,37] [(149,50,74),(3,1,1)])]),(.leaf 1 1 [2,3,19] [(149,147,74),(5,4,2)]),(.split 19 19 [(.mismatch 152),(.mismatch 151),(.leaf 3 1 [2,3,37,149] [(5,2,2),(19,5,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,4,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,5,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,6,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,7,9)]),(.leaf 153 1 [2,3,151] [(149,1,74),(19,8,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,9,9)]),(.leaf 153 1 [2,3,151] [(149,1,74),(19,10,9)]),(.leaf 1 1 [2,3,5] [(149,147,74),(19,11,9)]),(.leaf 2 1 [2,3,151] [(149,148,74),(19,13,9)]),(.leaf 2 1 [2,3,151] [(149,148,74),(19,14,9)]),(.leaf 2 1 [2,3,151] [(149,148,74),(19,15,9)]),(.leaf 3 1 [2,3,37,149] [(5,2,2),(19,17,9)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.leaf 152 1 [2,3,37,149] [(5,1,2),(19,18,9)])])]),11172,22499,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good35 : good data35 = true := by decide +kernel

def data36 : Datum := ⟨⟨4,3,151,6,3,[(149,2,0),(151,1,1)]⟩,(.split 3 9 [(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 4 3 [2,5,37] [(151,51,75)]),(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 154 3 [2,5,17,19] [(151,101,75)]),(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 1 1 [2,17,19] [(151,150,75)]),(.leaf 4 3 [2,5,37] [(151,51,75)])]),11172,22499,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good36 : good data36 = true := by decide +kernel

def data37 : Datum := ⟨⟨4,3,180,6,6,[(179,2,1),(181,1,2)]⟩,(.split 11 11 [(.leaf 181 1 [2,3,5,59,89] [(179,178,89),(11,5,5)]),(.split 2 8 [(.leaf 2 2 [3,5,181] [(11,7,5)]),(.leaf 182 1 [3,5,89,179] [(11,7,5)]),(.leaf 4 2 [3,59,89] [(179,90,89)]),(.leaf 3 2 [3,5,89,179] [(11,2,5)]),(.leaf 2 2 [3,5,181] [(11,7,5)]),(.leaf 182 1 [3,5,89,179] [(11,7,5)]),(.leaf 4 2 [3,59,89] [(179,90,89)]),(.leaf 3 2 [3,5,89,179] [(11,2,5)])]),(.leaf 4 1 [2,3,59,89] [(179,1,89),(11,6,5)]),(.leaf 4 1 [2,3,59,89] [(179,1,89),(11,7,5)]),(.mismatch 183),(.mismatch 182),(.mismatch 181),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),16107,32399,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good37 : good data37 = true := by decide +kernel

def data38 : Datum := ⟨⟨4,3,181,6,3,[(179,2,0),(181,1,1)]⟩,(.split 11 11 [(.split 13 13 [(.mismatch 182),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,2,6)]),(.leaf 184 1 [2,3,5,7,61] [(181,1,90),(11,8,5)]),(.leaf 184 1 [2,3,5,7,61] [(181,1,90),(11,8,5)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,5,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,6,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,7,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,8,6)]),(.leaf 184 1 [2,3,5,7,61] [(181,1,90),(11,8,5)]),(.mismatch 4),(.mismatch 3),(.split 5 5 [(.leaf 183 1 [2,3,7,181] [(11,7,5),(13,12,6)]),(.leaf 183 1 [2,3,7,181] [(11,7,5),(13,12,6)]),(.split 3 9 [(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 2 1 [2,7,13,181] [(11,2,5),(5,4,2)]),(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 2 1 [2,7,13,181] [(11,2,5),(5,4,2)]),(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 1 1 [2,7,61] [(179,177,89),(5,3,2)]),(.leaf 2 1 [2,7,13,181] [(11,2,5),(5,4,2)])]),(.leaf 183 1 [2,3,7,181] [(11,7,5),(13,12,6)]),(.mismatch 1)]),(.leaf 184 1 [2,3,5,7,61] [(181,1,90),(11,8,5)])]),(.split 13 13 [(.mismatch 182),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,2,6)]),(.leaf 1 1 [2,3,7,61] [(181,180,90),(11,2,5)]),(.leaf 1 1 [2,3,7,61] [(181,180,90),(11,2,5)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,5,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,6,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,7,6)]),(.leaf 1 1 [2,3,7,61] [(179,177,89),(13,8,6)]),(.leaf 1 1 [2,3,7,61] [(181,180,90),(11,2,5)]),(.mismatch 4),(.mismatch 3),(.leaf 1 1 [2,3,7,61] [(181,180,90),(11,2,5)]),(.split 5 5 [(.leaf 3 1 [2,3,179] [(11,4,5),(13,2,6)]),(.leaf 3 1 [2,3,179] [(11,4,5),(13,2,6)]),(.leaf 4 1 [2,3,89] [(181,2,90),(13,3,6)]),(.leaf 3 1 [2,3,179] [(11,4,5),(13,2,6)]),(.mismatch 1)])]),(.leaf 4 1 [2,3,5,89] [(179,1,89),(11,6,5)]),(.mismatch 184),(.mismatch 183),(.mismatch 182),(.leaf 4 1 [2,3,5,89] [(179,1,89),(11,10,5)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),16107,32399,5⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good38 : good data38 = true := by decide +kernel

def data39 : Datum := ⟨⟨4,3,192,6,6,[(191,2,1),(193,1,2)]⟩,(.leaf 1 1 [2,3,97] [(191,189,95)]),18333,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good39 : good data39 = true := by decide +kernel

def data40 : Datum := ⟨⟨4,3,193,6,3,[(191,2,0),(193,1,1)]⟩,(.leaf 1 1 [2,3,5,13,97] [(191,189,95)]),18333,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good40 : good data40 = true := by decide +kernel

def data41 : Datum := ⟨⟨4,4,102,6,6,[(101,2,1),(103,1,2)]⟩,(.split 7 7 [(.mismatch 105),(.mismatch 104),(.mismatch 103),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.split 5 5 [(.mismatch 105),(.leaf 103 1 [2,3,11,17] [(101,100,50),(103,101,51),(7,4,3),(5,4,2)]),(.leaf 4 1 [2,3,11,17] [(101,1,50),(103,2,51),(7,3,3),(5,1,2)]),(.mismatch 2),(.split 13 13 [(.mismatch 104),(.mismatch 103),(.leaf 105 1 [2,3,17,103] [(7,6,3),(5,4,2),(13,3,6)]),(.leaf 2 1 [2,3,17,103] [(7,1,3),(5,1,2),(13,5,6)]),(.leaf 1 1 [2,3,5,7,17] [(101,99,50),(103,102,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7,17] [(101,99,50),(103,102,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7,17] [(101,99,50),(103,102,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7,17] [(101,99,50),(103,102,51),(13,8,6)]),(.leaf 105 1 [2,3,17,103] [(7,6,3),(5,4,2),(13,9,6)]),(.mismatch 4),(.mismatch 3),(.leaf 105 1 [2,3,17,103] [(7,6,3),(5,4,2),(13,12,6)]),(.leaf 106 1 [2,3,5,7,17] [(101,2,50),(103,1,51),(13,1,6)])])])]),5148,10403,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good41 : good data41 = true := by decide +kernel

def data42 : Datum := ⟨⟨4,4,104,13,11,[(101,3,0),(103,2,1),(107,0,3)]⟩,(.split 13 13 [(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,2,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,2,6)]),(.split 5 5 [(.mismatch 105),(.mismatch 4),(.leaf 2 1 [2,3,7,53] [(101,99,50),(5,4,2)]),(.split 3 9 [(.leaf 4 1 [2,17,101] [(107,3,53),(5,2,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)]),(.leaf 4 1 [2,17,101] [(107,3,53),(5,2,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)]),(.leaf 4 1 [2,17,101] [(107,3,53),(5,2,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)]),(.leaf 3 1 [2,7,17,103] [(107,2,53),(5,1,2)])]),(.leaf 2 1 [2,3,7,53] [(101,99,50),(5,1,2)])]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,8,6)]),(.leaf 108 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,12,6)]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,11,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 107 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.leaf 108 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)])]),556506,1113121,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good42 : good data42 = true := by decide +kernel

def data43 : Datum := ⟨⟨4,4,106,11,13,[(103,3,0),(107,1,2),(109,0,3)]⟩,(.split 13 13 [(.leaf 1 1 [2,3,53,109] [(107,106,53),(13,1,6)]),(.leaf 110 1 [2,3,53,109] [(107,1,53),(13,7,6)]),(.leaf 1 1 [2,3,53,109] [(107,106,53),(13,3,6)]),(.leaf 1 1 [2,3,53,109] [(107,106,53),(13,4,6)]),(.leaf 3 1 [2,3,5,7,53] [(107,1,53),(13,7,6)]),(.leaf 3 1 [2,3,5,7,53] [(107,1,53),(13,8,6)]),(.leaf 108 1 [2,3,5,7,53] [(107,106,53),(13,10,6)]),(.mismatch 110),(.mismatch 109),(.leaf 1 1 [2,3,53,109] [(107,106,53),(13,10,6)]),(.leaf 108 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.mismatch 2),(.mismatch 1)]),600589,1201289,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good43 : good data43 = true := by decide +kernel

def data44 : Datum := ⟨⟨4,4,108,6,6,[(107,2,1),(109,1,2)]⟩,(.split 7 7 [(.mismatch 112),(.mismatch 111),(.mismatch 110),(.split 3 9 [(.leaf 110 1 [2,53,107] [(109,108,54),(3,2,1)]),(.leaf 3 1 [2,53,107] [(7,6,3)]),(.leaf 3 1 [2,53,107] [(7,6,3)]),(.leaf 3 3 [2,53,107] [(109,73,54),(3,2,1)]),(.leaf 3 1 [2,53,107] [(7,6,3)]),(.leaf 3 1 [2,53,107] [(7,6,3)]),(.leaf 110 1 [2,53,107] [(109,108,54),(3,2,1)]),(.leaf 3 1 [2,53,107] [(7,6,3)]),(.leaf 3 1 [2,53,107] [(7,6,3)])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),5775,11663,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good44 : good data44 = true := by decide +kernel

def data45 : Datum := ⟨⟨4,4,110,13,11,[(107,3,0),(109,2,1),(113,0,3)]⟩,(.split 5 5 [(.leaf 2 1 [2,3,7,11,37] [(107,105,53),(113,1,56),(5,2,2)]),(.leaf 2 1 [2,3,7,11,37] [(107,105,53),(113,1,56),(5,3,2)]),(.split 3 9 [(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 2 3 [2,7,11,37] [(109,36,54),(113,38,56),(3,1,1)]),(.leaf 4 3 [2,11,107] [(109,73,54),(3,2,1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 4 1 [2,11,107] [(109,1,54),(3,2,1)]),(.leaf 111 1 [2,11,107] [(109,108,54),(3,2,1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 4 1 [2,11,107] [(109,1,54),(3,2,1)]),(.leaf 111 1 [2,11,107] [(109,108,54),(3,2,1)])]),(.leaf 113 1 [2,3,7,11,37] [(107,2,53),(113,112,56),(5,1,2)]),(.split 11 11 [(.leaf 2 1 [2,3,7,37] [(107,105,53),(11,2,5)]),(.leaf 3 1 [2,3,37,109] [(107,106,53),(11,4,5)]),(.leaf 3 1 [2,3,37,109] [(107,106,53),(11,5,5)]),(.leaf 4 1 [2,3,107] [(109,1,54),(11,7,5)]),(.leaf 2 1 [2,3,7,37] [(107,105,53),(11,6,5)]),(.leaf 2 1 [2,3,7,37] [(107,105,53),(11,7,5)]),(.leaf 2 1 [2,3,7,37] [(107,105,53),(11,8,5)]),(.leaf 111 1 [2,3,5,107] [(109,108,54),(11,8,5)]),(.leaf 2 1 [2,3,7,37] [(107,105,53),(11,10,5)]),(.leaf 3 1 [2,3,37,109] [(107,106,53),(11,1,5)]),(.split 3 9 [(.leaf 2 1 [2,7,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 2 3 [2,7,37] [(109,36,54),(113,38,56),(3,1,1)]),(.leaf 4 3 [2,107] [(109,73,36)]),(.leaf 2 1 [2,7,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,2,2),(3,1,1)]),(.leaf 114 1 [2,7,37,113] [(109,2,54),(5,3,2),(11,3,5),(3,2,1)]),(.leaf 2 1 [2,7,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 3 1 [2,37,109] [(113,2,56),(5,2,2),(3,1,1)]),(.leaf 4 3 [2,107] [(109,73,36)])])])]),658902,1317919,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good45 : good data45 = true := by decide +kernel

def data46 : Datum := ⟨⟨4,4,138,6,6,[(137,2,1),(139,1,2)]⟩,(.split 5 5 [(.mismatch 140),(.split 11 11 [(.leaf 1 1 [2,3,7,23,47] [(137,135,68),(5,2,2),(11,1,5)]),(.mismatch 142),(.mismatch 141),(.mismatch 140),(.mismatch 139),(.leaf 142 1 [2,3,7,23,47] [(137,2,68),(5,3,2),(11,4,5)]),(.leaf 142 1 [2,3,7,23,47] [(137,2,68),(5,3,2),(11,5,5)]),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),(.mismatch 3),(.leaf 139 1 [2,3,17,23] [(139,137,69),(5,2,2)]),(.leaf 139 1 [2,3,17,23] [(139,137,69),(5,3,2)])]),9450,19043,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good46 : good data46 = true := by decide +kernel

def data47 : Datum := ⟨⟨4,4,150,6,6,[(149,2,1),(151,1,2)]⟩,(.split 7 7 [(.mismatch 154),(.mismatch 153),(.mismatch 152),(.split 3 9 [(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.leaf 154 3 [2,5,17,19] [(151,101,75)]),(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.leaf 154 3 [2,5,17,19] [(151,101,75)]),(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.leaf 1 1 [2,5,17,19] [(151,150,75)]),(.split 2 8 [(.leaf 4 12 [5,7,37] [(149,87,74)]),(.leaf 4 3 [5,7,37] [(149,50,74)]),(.leaf 151 3 [5,7,37] [(149,99,74)]),(.leaf 4 3 [5,7,37] [(149,50,74)]),(.leaf 151 3 [5,7,37] [(149,99,74)]),(.leaf 4 3 [5,7,37] [(149,50,74)]),(.leaf 151 3 [5,7,37] [(149,99,74)]),(.leaf 4 3 [5,7,37] [(149,50,74)])])]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),11172,22499,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good47 : good data47 = true := by decide +kernel

def data48 : Datum := ⟨⟨4,4,180,6,6,[(179,2,1),(181,1,2)]⟩,(.split 11 11 [(.leaf 181 1 [2,3,5,59,89] [(179,178,89),(11,5,5)]),(.split 2 8 [(.leaf 181 1 [3,5,59,89] [(179,178,89)]),(.leaf 182 1 [3,5,89,179] [(11,7,5)]),(.leaf 4 2 [3,5,59,89] [(179,90,89)]),(.leaf 3 2 [3,5,89,179] [(11,2,5)]),(.leaf 181 1 [3,5,59,89] [(179,178,89)]),(.leaf 182 1 [3,5,89,179] [(11,7,5)]),(.leaf 4 2 [3,5,59,89] [(179,90,89)]),(.leaf 3 2 [3,5,89,179] [(11,2,5)])]),(.leaf 4 1 [2,3,5,59,89] [(179,1,89),(11,6,5)]),(.mismatch 184),(.mismatch 183),(.mismatch 182),(.mismatch 181),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),16107,32399,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good48 : good data48 = true := by decide +kernel

def data49 : Datum := ⟨⟨4,4,192,6,6,[(191,2,1),(193,1,2)]⟩,(.leaf 1 1 [2,3,5,13,97] [(191,189,95)]),18333,36863,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good49 : good data49 = true := by decide +kernel

def data50 : Datum := ⟨⟨4,4,194,13,11,[(191,3,0),(193,2,1),(197,0,3)]⟩,(.leaf 3 1 [2,3,5,13,97,193] [(191,190,95)]),3630906,7262011,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good50 : good data50 = true := by decide +kernel

def data51 : Datum := ⟨⟨5,4,104,13,11,[(101,3,0),(103,2,1),(107,0,3)]⟩,(.split 13 13 [(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,2,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,2,6)]),(.leaf 5 1 [2,3,5,17] [(101,1,50),(103,2,51),(13,7,6)]),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,8,6)]),(.mismatch 5),(.leaf 2 1 [2,3,5,7,53] [(107,1,53),(13,11,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 107 1 [2,3,5,7,17,53] [(101,2,50),(103,1,51),(13,1,6)]),(.leaf 108 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)])]),556506,1113121,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good51 : good data51 = true := by decide +kernel

def data52 : Datum := ⟨⟨5,4,107,22,13,[(103,4,0),(107,2,2),(109,1,3)]⟩,(.split 3 9 [(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 2 1 [2,53,109] [(103,100,51),(107,106,53),(3,1,1)]),(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 2 1 [2,53,109] [(103,100,51),(107,106,53),(3,1,1)]),(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,5,11] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 2 1 [2,53,109] [(103,100,51),(107,106,53),(3,1,1)])]),600588,1201289,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good52 : good data52 = true := by decide +kernel

def data53 : Datum := ⟨⟨5,4,110,13,11,[(107,3,0),(109,2,1),(113,0,3)]⟩,(.split 5 5 [(.mismatch 5),(.leaf 2 1 [2,3,7,11,37] [(107,105,53),(113,1,56),(5,3,2)]),(.split 3 9 [(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 5 3 [2,53] [(113,39,28)]),(.leaf 4 3 [2,11,107] [(109,73,54),(3,2,1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 4 1 [2,11,107] [(109,1,54),(3,2,1)]),(.leaf 5 1 [2,53] [(109,2,54),(3,1,1)]),(.leaf 2 1 [2,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 5 3 [2,53] [(113,39,28)]),(.leaf 5 1 [2,53] [(109,2,54),(3,1,1)])]),(.leaf 113 1 [2,3,7,11,37] [(107,2,53),(113,112,56),(5,1,2)]),(.leaf 5 1 [2,3,53] [(109,2,54),(113,4,56),(5,4,2)])]),658902,1317919,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good53 : good data53 = true := by decide +kernel

def data54 : Datum := ⟨⟨5,4,194,13,11,[(191,3,0),(193,2,1),(197,0,3)]⟩,(.leaf 3 1 [2,3,5,13,97,193] [(191,190,95)]),3630906,7262011,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good54 : good data54 = true := by decide +kernel

def data55 : Datum := ⟨⟨5,5,103,13,22,[(101,3,1),(103,2,2),(107,0,4)]⟩,(.split 13 13 [(.mismatch 104),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,2,6)]),(.split 7 7 [(.mismatch 105),(.mismatch 104),(.mismatch 5),(.mismatch 4),(.leaf 4 1 [2,3,5,17,101] [(103,1,51),(107,3,53),(13,6,6),(7,1,3)]),(.leaf 4 1 [2,3,5,17,101] [(103,1,51),(107,3,53),(13,6,6),(7,2,3)]),(.leaf 5 1 [2,3,5,11,17] [(103,2,51),(107,4,53),(13,7,6),(7,4,3)])]),(.leaf 2 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,8,6)]),(.mismatch 5),(.leaf 2 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,11,6)]),(.leaf 1 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 107 1 [2,3,5,7,17,53] [(101,2,50),(103,1,51),(13,1,6)]),(.leaf 108 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)])]),556506,1113121,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good55 : good data55 = true := by decide +kernel

def data56 : Datum := ⟨⟨5,5,105,27,27,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]⟩,(.split 13 13 [(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,1,6)]),(.leaf 110 1 [2,3,5,7,53,109] [(107,1,53),(13,7,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,3,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,4,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,8,6)]),(.mismatch 110),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,9,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,10,6)]),(.leaf 108 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,12,6)]),(.mismatch 1)]),60665039,121330189,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good56 : good data56 = true := by decide +kernel

def data57 : Datum := ⟨⟨5,5,107,22,13,[(103,4,0),(107,2,2),(109,1,3)]⟩,(.split 13 13 [(.split 5 5 [(.leaf 4 1 [2,3,7,53] [(103,102,51),(107,1,53),(5,4,2)]),(.leaf 111 1 [2,3,11,53,109] [(103,3,51),(13,7,6),(5,2,2)]),(.leaf 2 1 [2,3,11,53,109] [(103,100,51),(13,2,6),(5,4,2)]),(.split 3 9 [(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 3 [2,11,37] [(103,33,51),(5,3,2),(3,1,1)]),(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 3 1 [2,7,53,107] [(109,1,54),(3,2,1)]),(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 1 1 [2,11,37] [(103,99,51),(107,105,53),(109,108,54)]),(.leaf 3 1 [2,7,53,107] [(109,1,54),(3,2,1)])]),(.leaf 2 1 [2,3,11,53,109] [(103,100,51),(13,2,6),(5,1,2)])]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,6,6)]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,7,6)]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,8,6)]),(.mismatch 112),(.mismatch 111),(.mismatch 110),(.split 7 7 [(.mismatch 112),(.mismatch 111),(.leaf 112 1 [2,3,5,11,37] [(103,4,51),(107,2,53),(13,3,6),(7,2,3)]),(.leaf 1 1 [2,3,5,11,37] [(103,99,51),(107,105,53),(13,9,6),(7,4,3)]),(.leaf 112 1 [2,3,5,11,37] [(103,4,51),(107,2,53),(13,3,6),(7,4,3)]),(.mismatch 2),(.mismatch 1)]),(.leaf 109 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),600588,1201289,4⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good57 : good data57 = true := by decide +kernel

def data58 : Datum := ⟨⟨5,5,109,13,22,[(107,3,1),(109,2,2),(113,0,4)]⟩,(.split 3 9 [(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 2 3 [2,5,7,11,37] [(109,36,54),(113,38,56),(3,1,1)]),(.leaf 5 1 [2,5,7,53] [(109,2,54),(113,4,56),(3,1,1)]),(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 110 3 [2,5,7,53] [(109,72,54),(113,74,56),(3,2,1)]),(.leaf 5 1 [2,5,7,53] [(109,2,54),(113,4,56),(3,1,1)]),(.leaf 2 1 [2,5,7,11,37] [(109,108,54),(113,1,56),(3,2,1)]),(.leaf 113 3 [2,5,7,11,37] [(109,73,54),(113,75,56),(3,1,1)]),(.leaf 5 1 [2,5,7,53] [(109,2,54),(113,4,56),(3,1,1)])]),658902,1317919,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good58 : good data58 = true := by decide +kernel

def data59 : Datum := ⟨⟨5,5,193,13,22,[(191,3,1),(193,2,2),(197,0,4)]⟩,(.leaf 3 1 [2,3,5,13,97,193] [(191,190,95)]),3630906,7262011,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good59 : good data59 = true := by decide +kernel

def data60 : Datum := ⟨⟨6,5,105,27,27,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]⟩,(.split 11 11 [(.mismatch 110),(.mismatch 109),(.mismatch 108),(.mismatch 107),(.mismatch 106),(.mismatch 6),(.mismatch 5),(.mismatch 4),(.mismatch 3),(.mismatch 2),(.mismatch 1)]),60665039,121330189,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good60 : good data60 = true := by decide +kernel

def data61 : Datum := ⟨⟨6,5,106,54,27,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]⟩,(.leaf 1 1 [2,3,5,11,53] [(101,96,50),(103,99,51),(107,105,53)]),60665038,121330189,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good61 : good data61 = true := by decide +kernel

def data62 : Datum := ⟨⟨6,6,104,27,54,[(101,4,1),(103,3,2),(107,1,4),(109,0,5)]⟩,(.split 13 13 [(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,1,6)]),(.leaf 110 1 [2,3,5,7,53,109] [(107,1,53),(13,7,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,3,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,4,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.leaf 2 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,8,6)]),(.leaf 109 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,12,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,9,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,10,6)]),(.leaf 108 1 [2,3,5,7,17,53] [(101,2,50),(103,1,51),(13,1,6)]),(.leaf 1 1 [2,3,5,7,53,109] [(107,106,53),(13,12,6)]),(.leaf 3 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,2,6)])]),60665039,121330189,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good62 : good data62 = true := by decide +kernel

def data63 : Datum := ⟨⟨6,6,105,27,27,[(101,4,0),(103,3,1),(107,1,3),(109,0,4)]⟩,(.leaf 111 1 [2,3,5,7,11,53] [(101,5,50),(103,4,51),(107,2,53)]),60665039,121330189,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good63 : good data63 = true := by decide +kernel

def data64 : Datum := ⟨⟨6,6,105,54,54,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]⟩,(.leaf 1 1 [2,3,5,7,11,53] [(101,96,50),(103,99,51),(107,105,53)]),60665038,121330189,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good64 : good data64 = true := by decide +kernel

def data65 : Datum := ⟨⟨6,6,106,54,27,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]⟩,(.split 13 13 [(.split 11 11 [(.mismatch 110),(.mismatch 109),(.mismatch 108),(.mismatch 107),(.leaf 1 1 [2,3,5,37,53] [(101,96,50),(103,99,51),(13,1,6)]),(.mismatch 6),(.mismatch 5),(.mismatch 4),(.mismatch 3),(.leaf 1 1 [2,3,5,37,53] [(101,96,50),(103,99,51),(13,1,6)]),(.leaf 112 1 [2,3,5,37,53] [(101,5,50),(103,4,51),(13,8,6)])]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.mismatch 112),(.mismatch 111),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,11,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 109 1 [2,3,5,7,53] [(107,106,53),(13,1,6)]),(.leaf 110 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)]),(.mismatch 2),(.mismatch 1)]),60665038,121330189,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good65 : good data65 = true := by decide +kernel

def data66 : Datum := ⟨⟨6,6,108,45,45,[(103,5,0),(107,3,2),(109,2,3),(113,0,5)]⟩,(.split 11 11 [(.mismatch 110),(.mismatch 109),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)]),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)]),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)]),(.mismatch 6),(.mismatch 5),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)]),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)]),(.split 3 9 [(.leaf 1 1 [2,5,7,37,113] [(103,98,51),(109,107,54),(3,1,1)]),(.leaf 2 3 [2,5,7,11,37] [(109,36,54),(113,38,56),(3,1,1)]),(.leaf 5 1 [2,5,7,13,53] [(107,1,53),(109,2,54),(11,3,5),(3,1,1)]),(.leaf 1 1 [2,5,7,37,113] [(103,98,51),(109,107,54),(3,1,1)]),(.leaf 3 1 [2,5,37,53,109] [(103,100,51),(107,106,53),(113,2,56),(3,1,1)]),(.leaf 1 3 [2,5,7,37,113] [(103,67,51),(109,72,54),(3,2,1)]),(.leaf 1 1 [2,5,7,37,113] [(103,98,51),(109,107,54),(3,1,1)]),(.leaf 3 1 [2,5,37,53,109] [(103,100,51),(107,106,53),(113,2,56),(3,1,1)]),(.leaf 5 1 [2,5,7,13,53] [(107,1,53),(109,2,54),(11,3,5),(3,1,1)])]),(.leaf 2 1 [2,3,5,7,37] [(103,99,51),(113,1,56)])]),67872771,135745657,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good66 : good data66 = true := by decide +kernel

def data67 : Datum := ⟨⟨7,5,106,54,27,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]⟩,(.leaf 1 1 [2,3,5,11,53] [(101,96,50),(103,99,51),(107,105,53)]),60665038,121330189,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good67 : good data67 = true := by decide +kernel

def data68 : Datum := ⟨⟨7,6,105,54,54,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]⟩,(.leaf 1 1 [2,3,5,7,11,53] [(101,96,50),(103,99,51),(107,105,53)]),60665038,121330189,1⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good68 : good data68 = true := by decide +kernel

def data69 : Datum := ⟨⟨7,6,106,54,27,[(101,5,0),(103,4,1),(107,2,3),(109,1,4)]⟩,(.split 13 13 [(.leaf 7 1 [2,3,5,7,17] [(101,1,50),(103,2,51),(13,7,6)]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.mismatch 112),(.leaf 110 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,12,6)]),(.leaf 4 1 [2,3,5,7,53] [(107,1,53),(13,11,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 109 1 [2,3,5,7,17,53] [(101,2,50),(103,1,51),(13,1,6)]),(.leaf 110 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)]),(.mismatch 2),(.mismatch 1)]),60665038,121330189,2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good69 : good data69 = true := by decide +kernel

def data70 : Datum := ⟨⟨7,7,105,54,54,[(101,5,1),(103,4,2),(107,2,4),(109,1,5)]⟩,(.split 13 13 [(.split 11 11 [(.mismatch 110),(.mismatch 109),(.mismatch 108),(.mismatch 107),(.leaf 1 1 [2,3,5,7,37,53] [(101,96,50),(103,99,51),(13,1,6)]),(.mismatch 6),(.mismatch 5),(.mismatch 4),(.mismatch 3),(.leaf 1 1 [2,3,5,7,37,53] [(101,96,50),(103,99,51),(13,1,6)]),(.leaf 7 1 [2,3,5,7,17] [(101,1,50),(103,2,51),(13,7,6)])]),(.leaf 4 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,5,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,6,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,7,6)]),(.mismatch 112),(.leaf 110 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,12,6)]),(.leaf 4 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,11,6)]),(.leaf 3 1 [2,3,5,7,53,107] [(101,98,50),(103,101,51),(13,11,6)]),(.leaf 109 1 [2,3,5,7,17,53] [(101,2,50),(103,1,51),(13,1,6)]),(.leaf 110 1 [2,3,5,7,53,107] [(101,3,50),(103,2,51),(13,3,6)]),(.leaf 4 1 [2,3,5,7,17,53] [(101,99,50),(103,102,51),(13,2,6)]),(.mismatch 1)]),60665038,121330189,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good70 : good data70 = true := by decide +kernel

def data71 : Datum := ⟨⟨7,7,107,109,91,[(101,6,0),(103,5,1),(107,3,3),(109,2,4),(113,0,6)]⟩,(.split 7 7 [(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,2,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,2,3)]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,4,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,4,3)]),(.split 2 8 [(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 113 1 [3,5,11,37,53] [(103,4,51),(109,1,54),(7,5,3)]),(.leaf 110 1 [3,5,13,53] [(103,1,51),(109,107,54),(7,2,3)]),(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 110 4 [3,5,13,53] [(103,26,51),(109,54,54),(7,4,3)]),(.leaf 110 1 [3,5,13,53] [(103,1,51),(109,107,54),(7,2,3)])]),(.split 3 9 [(.leaf 1 1 [2,5,11,37,113] [(101,95,50),(7,6,3),(3,1,1)]),(.leaf 2 3 [2,5,7,11,37,53] [(109,36,54),(113,38,56),(3,1,1)]),(.leaf 1 3 [2,5,11,37,113] [(101,99,50),(7,2,3),(3,1,1)]),(.leaf 1 1 [2,5,11,37,113] [(101,95,50),(7,6,3),(3,1,1)]),(.leaf 3 1 [2,5,11,37,53,109] [(103,100,51),(107,106,53),(113,2,56),(3,1,1)]),(.leaf 1 3 [2,5,11,37,113] [(103,67,51),(107,106,53),(109,72,54)]),(.leaf 1 1 [2,5,11,37,113] [(101,95,50),(7,6,3),(3,1,1)]),(.leaf 3 1 [2,5,11,37,53,109] [(103,100,51),(107,106,53),(113,2,56),(3,1,1)]),(.leaf 4 3 [2,5,11,13,53,107] [(109,73,54),(7,3,3),(3,1,1)])]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,1,3)])]),6855155621,13710311357,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good71 : good data71 = true := by decide +kernel

def data72 : Datum := ⟨⟨8,7,107,109,91,[(101,6,0),(103,5,1),(107,3,3),(109,2,4),(113,0,6)]⟩,(.split 7 7 [(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,2,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,2,3)]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,4,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,4,3)]),(.split 2 8 [(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 113 1 [3,5,11,37,53] [(103,4,51),(109,1,54),(7,5,3)]),(.leaf 8 1 [3,5,13,17,53] [(103,2,51),(109,5,54),(7,5,3)]),(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 110 4 [3,5,13,17,53] [(103,26,51),(109,54,54),(7,4,3)]),(.leaf 8 1 [3,5,13,17,53] [(103,2,51),(109,5,54),(7,5,3)])]),(.split 2 8 [(.leaf 2 2 [3,5,7,11,37,53] [(101,48,50),(107,106,53),(109,54,54),(113,57,56)]),(.leaf 8 1 [3,5,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 5 1 [3,5,13,53] [(103,102,51),(109,2,54),(7,3,3)]),(.leaf 8 1 [3,5,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 2 2 [3,5,7,11,37,53] [(101,48,50),(107,106,53),(109,54,54),(113,57,56)]),(.leaf 8 1 [3,5,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 5 1 [3,5,13,53] [(103,102,51),(109,2,54),(7,3,3)]),(.leaf 5 4 [3,5,13,53] [(103,77,51),(109,55,54),(7,6,3)])]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,1,3)])]),6855155621,13710311357,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good72 : good data72 = true := by decide +kernel

def data73 : Datum := ⟨⟨8,8,106,109,182,[(101,6,1),(103,5,2),(107,3,4),(109,2,5),(113,0,7)]⟩,(.split 7 7 [(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,2,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,2,3)]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,4,3)]),(.leaf 113 1 [2,3,5,11,37,53] [(101,5,50),(103,4,51),(107,2,53),(113,112,56),(7,4,3)]),(.split 2 8 [(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,17,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 113 1 [3,5,11,37,53] [(103,4,51),(109,1,54),(7,5,3)]),(.leaf 8 1 [3,5,11,13,17,53] [(103,2,51),(109,5,54),(7,5,3)]),(.leaf 2 2 [3,5,11,37,53] [(103,101,51),(109,54,54),(7,3,3)]),(.leaf 5 2 [3,5,13,17,53] [(103,51,51),(109,1,54),(7,1,3)]),(.leaf 110 4 [3,5,13,17,53] [(103,26,51),(109,54,54),(7,4,3)]),(.leaf 8 1 [3,5,11,13,17,53] [(103,2,51),(109,5,54),(7,5,3)])]),(.split 2 8 [(.leaf 2 2 [3,5,7,11,37,53] [(101,48,50),(107,106,53),(109,54,54),(113,57,56)]),(.leaf 8 1 [3,5,11,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 5 1 [3,5,13,17,53] [(103,102,51),(109,2,54),(7,3,3)]),(.leaf 8 1 [3,5,11,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 2 2 [3,5,7,11,37,53] [(101,48,50),(107,106,53),(109,54,54),(113,57,56)]),(.leaf 8 1 [3,5,11,13,17,53] [(103,2,51),(109,5,54),(7,6,3)]),(.leaf 5 1 [3,5,13,17,53] [(103,102,51),(109,2,54),(7,3,3)]),(.leaf 5 4 [3,5,13,17,53] [(103,77,51),(109,55,54),(7,6,3)])]),(.leaf 2 1 [2,3,5,11,37,53] [(101,96,50),(103,99,51),(107,105,53),(113,1,56),(7,1,3)])]),6855155621,13710311357,3⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem good73 : good data73 = true := by decide +kernel

def data : List Datum := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23,data24,data25,data26,data27,data28,data29,data30,data31,data32,data33,data34,data35,data36,data37,data38,data39,data40,data41,data42,data43,data44,data45,data46,data47,data48,data49,data50,data51,data52,data53,data54,data55,data56,data57,data58,data59,data60,data61,data62,data63,data64,data65,data66,data67,data68,data69,data70,data71,data72,data73]
theorem all_good : data.all good = true := by
  simp only [data, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11,good12,good13,good14,good15,good16,good17,good18,good19,good20,good21,good22,good23,good24,good25,good26,good27,good28,good29,good30,good31,good32,good33,good34,good35,good36,good37,good38,good39,good40,good41,good42,good43,good44,good45,good46,good47,good48,good49,good50,good51,good52,good53,good54,good55,good56,good57,good58,good59,good60,good61,good62,good63,good64,good65,good66,good67,good68,good69,good70,good71,good72,good73]
end E931Cert




namespace E931Cert
abbrev InitTriple := ℕ × ℕ × ℕ

def baseProd (l : List InitTriple) := (l.map Prod.fst).prod

def pristine (N : ℕ) : List InitTriple → Bool
  | [] => true
  | t :: ts => decide (t.1.Coprime (baseProd ts)) && ((N+1+t.2.1)%t.1 == 0) && pristine N ts

def initOK (base : List InitTriple) (N D : ℕ) : Bool := D == baseProd base && pristine N base

private theorem congr_prod {n N : ℕ} (ts : List InitTriple)
    (active : ∀t∈ts,t.1∣n+1+t.2.1) (h : pristine N ts=true) : n ≡ N [MOD baseProd ts] := by
  induction ts with
  | nil => simp [baseProd,Nat.ModEq] <;> omega
  | cons t ts ih =>
    simp only [pristine,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have hd := Nat.dvd_of_mod_eq_zero h.1.2
    have hsum : n+1+t.2.1 ≡ N+1+t.2.1 [MOD t.1] :=
      (Nat.modEq_zero_iff_dvd.mpr (active t (by simp))).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    have hp : n ≡ N [MOD t.1] := by
      apply Nat.ModEq.add_right_cancel' (1+t.2.1)
      simpa only [←Nat.add_assoc] using hsum
    exact (Nat.modEq_and_modEq_iff_modEq_mul h.1.1).mp ⟨hp,ih (fun u hu => active u (by simp [hu])) h.2⟩

theorem initSound {base : List InitTriple} {n N D : ℕ}
    (active : ∀t∈base,t.1∣n+1+t.2.1) (cert:initOK base N D=true) : n ≡ N [MOD D] := by
  simp only [initOK,Bool.and_eq_true,beq_iff_eq] at cert
  rw [cert.1]; exact congr_prod base active cert.2
end E931Cert



namespace E931Cert
def toForced (b : Datum) : E931Masks.MaskRow × List (ℕ×ℕ×ℕ) :=
  (⟨b.row.a,b.row.b,b.row.d,b.row.L,b.row.R⟩, b.row.base)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allInit : data.all (fun b => initOK b.row.base b.N b.D) = true ∧ data.map toForced = E931Forced.rows := by
  decide +kernel
end E931Cert


namespace E931Cert
/-- Lookup each expected row with its actual certificate, base, all numerical checks,
and the precise row (no transports through hand-matched lists are required). -/
theorem data_lookup {r : E931Masks.MaskRow} (h : r ∈ E931Masks.expected) :
    ∃ b ∈ data, (r,b.row.base) ∈ E931Forced.rows ∧ b.row.a = r.a ∧ b.row.b = r.b ∧
      b.row.d = r.d ∧ b.row.L = r.left ∧ b.row.R = r.right ∧
      initOK b.row.base b.N b.D = true ∧ good b = true := by
  rw [← E931Forced.rows_match, ← allInit.2, List.map_map] at h
  obtain ⟨b,hb,e⟩ := List.mem_map.mp h
  change (toForced b).1 = r at e
  subst r
  refine ⟨b,hb,?_,rfl,rfl,rfl,rfl,rfl, (List.all_eq_true.mp allInit.1) b hb,
    (List.all_eq_true.mp all_good) b hb⟩
  rw [← allInit.2]
  exact List.mem_map.mpr ⟨b,hb,rfl⟩
end E931Cert



namespace E931Cert
open Finset
private theorem memLeft {a : Row} {x : ℕ} : x ∈ left a ↔ 1 ≤ x ∧ x ≤ a.a := by
  simp only [left,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨x-1,by omega,by omega⟩
private theorem memRight {a : Row} {x : ℕ} : x ∈ right a ↔ a.d+1 ≤ x ∧ x ≤ a.d+a.b := by
  simp only [right,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · intro h; exact ⟨x-(a.d+1),by omega,by omega⟩
private theorem chooseSide {a : Row} {x : ℕ} (h:validX a x=true) : x∈left a ∨ x∈right a := by simpa [validX] using h

theorem opp_witness {a : Row} {x p n : ℕ} (had : a.a≤a.d) (hv:validX a x=true) (hp:p.Prime) (hd:p∣n+x)
    (hb : (∏ i ∈ Icc 1 a.a, (n+i)).primeFactors = (∏ j ∈ Icc 1 a.b, (n+a.d+j)).primeFactors) :
    ∃ y∈opp a x, p∣n+y := by
  have hm := E931OccurrenceMatching.matching hp hb
  rcases chooseSide hv with hl|hr
  · obtain ⟨h1,h2⟩ := memLeft.mp hl
    obtain ⟨j,hj,hpj⟩ := hm.mp ⟨x,mem_Icc.mpr ⟨h1,h2⟩,hd⟩
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    exact ⟨a.d+j,by simpa [opp,h2] using ((memRight (a:=a) (x:=a.d+j)).mpr ⟨by omega,by omega⟩),by simpa [Nat.add_assoc] using hpj⟩
  · obtain ⟨h1,h2⟩ := memRight.mp hr
    have he : n+a.d+(x-a.d)=n+x := by omega
    obtain ⟨i,hi,hpi⟩ := hm.mpr ⟨x-a.d,mem_Icc.mpr ⟨by omega,by omega⟩,he.symm ▸ hd⟩
    have hh : ¬x≤a.a := by omega
    exact ⟨i,by simpa [opp,hh] using ((memLeft (a:=a) (x:=i)).mpr (mem_Icc.mp hi)),hpi⟩

theorem frozen_initial {a : Row} {x n : ℕ} (had:a.a≤a.d) (hv:validX a x=true)
    (hb : (∏ i ∈ Icc 1 a.a, (n+i)).primeFactors = (∏ j ∈ Icc 1 a.b, (n+a.d+j)).primeFactors)
    (hl : ∀ p, p.Prime → 100<p → ∀ i<a.a, p∣n+1+i → ∃ j,(p,i,j)∈a.base)
    (hr : ∀ p, p.Prime → 100<p → ∀ j<a.b, p∣n+a.d+1+j → ∃ i,(p,i,j)∈a.base) :
    (n+x).primeFactors ⊆ (initial a x).toFinset := by
  intro p hpf
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
  rw [List.mem_toFinset,initial,List.mem_append]
  by_cases h : p ≤ 100
  · left
    have tab : ∀ z : Fin 101, z.val.Prime → z.val∈smallMenu := by decide +kernel
    obtain ⟨y,hy,hdy⟩ := opp_witness had hv hp hd hb
    have he : x ≡ y [MOD p] := Nat.ModEq.add_left_cancel' n (hd.modEq_zero_nat.trans hdy.modEq_zero_nat.symm)
    exact List.mem_filter.mpr ⟨tab ⟨p,by omega⟩ hp,List.any_eq_true.mpr ⟨y,hy,beq_iff_eq.mpr he⟩⟩
  · right
    rcases chooseSide hv with hL|hR
    · obtain ⟨h1,h2⟩ := memLeft.mp hL
      have hi : n+1+(x-1)=n+x := by omega
      obtain ⟨j,hj⟩ := hl p hp (by omega) (x-1) (by omega) (hi.symm ▸ hd)
      apply List.mem_map.mpr
      refine ⟨(p,x-1,j),List.mem_filter.mpr ⟨hj,?_⟩,rfl⟩
      have he : 1 + (x-1) = x := by omega
      simp [he]
    · obtain ⟨h1,h2⟩ := memRight.mp hR
      have hi : n+a.d+1+(x-(a.d+1))=n+x := by omega
      obtain ⟨i,hi'⟩ := hr p hp (by omega) (x-(a.d+1)) (by omega) (hi.symm ▸ hd)
      apply List.mem_map.mpr
      refine ⟨(p,i,x-(a.d+1)),List.mem_filter.mpr ⟨hi',?_⟩,rfl⟩
      have he : a.d+1+(x-(a.d+1)) = x := by omega
      simp [he]

theorem frozen_mismatch {a : Row} {x N D p n : ℕ} (had:a.a≤a.d) (hn:n≡N [MOD D])
    (hb : (∏ i ∈ Icc 1 a.a, (n+i)).primeFactors = (∏ j ∈ Icc 1 a.b, (n+a.d+j)).primeFactors)
    (hc:checkMismatch a N D p x=true) : False := by
  simp only [checkMismatch,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨hv,hp⟩,hm⟩,hx⟩,ho⟩
  have hcon := hn.of_dvd (Nat.dvd_of_mod_eq_zero hm)
  have hd : p∣n+x := Nat.dvd_of_mod_eq_zero (Eq.trans (show (n+x)%p=(N+x)%p from hcon.add_right x) hx)
  obtain ⟨y,hy,hd'⟩ := opp_witness had hv hp hd hb
  have hzero : (N+y)%p=0 := Eq.trans (show (N+y)%p=(n+y)%p from (hcon.add_right y).symm) (Nat.mod_eq_zero_of_dvd hd')
  simpa [hzero] using ho y hy
end E931Cert



namespace E931Cert

/-- The two blocks use positive one-based offsets, even when the start is zero. -/
private theorem pos_of_validX {a : Row} {x : Nat} (h : validX a x = true) : 0 < x := by
  simp only [validX, left, right, Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
  rcases h with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega

/-- Soundness of the frozen leaf opcode, without a numerical bound on n. `support`
is supplied by the geometric support inclusion for valid entries. -/
theorem checkLeaf_false (a : Row) (n N D x c : Nat) (s : List Nat)
    (qs : List (Nat × Nat × Nat)) (hn : n ≡ N [MOD D])
    (support : validX a x = true → (n+x).primeFactors ⊆ (initial a x).toFinset)
    (h : checkLeaf E931MultiLeaf.fastCheck a N D x c s qs = true) : False := by
  simp only [checkLeaf, Bool.and_eq_true] at h
  rcases h with ⟨⟨hx, hstrip⟩, hchar⟩
  have hp := pos_of_validX hx
  obtain ⟨u, _, hu, hS, hQ⟩ := E931Strip.check_sound (initial a x) s qs hn (by omega) (support hx) hstrip
  have hR : ∀ z∈qs, u%z.1=z.2.1 := fun z hz => (hQ z hz).1
  cases qs with
  | nil => exact E931MultiLeaf.sound s [] hu.ne' hS hR (E931MultiLeaf.fastCheck_ok hchar)
  | cons z zs =>
    rcases z with ⟨q, h, t⟩
    cases zs with
    | nil => exact E931PowerLeaf.singleton hu.ne' (fun p hmem => List.mem_toFinset.mp (hS hmem))
                 (hR (q,h,t) (by simp)) hchar
    | cons z' l => exact E931MultiLeaf.sound s _ hu.ne' hS hR (E931MultiLeaf.fastCheck_ok hchar)

end E931Cert



namespace E931Cert

/-- Fuel induction on the actual serialized checker. At a split follow only
`n % m`; the checker supplies both CRT congruences for that child's representative. -/
theorem traverse {n : ℕ} (multi : List ℕ → List (ℕ×ℕ×ℕ) → Bool) (a : Row)
    (mis : ∀ N D p x, Nat.ModEq D n N → checkMismatch a N D p x = true → False)
    (leaf : ∀ N D x c s qs, Nat.ModEq D n N → checkLeaf multi a N D x c s qs = true → False)
    (k : ℕ) (node : Node) (N D lastP : ℕ) (hn : Nat.ModEq D n N)
    (ok : check multi a k node N D lastP = true) : False := by
  induction k generalizing node N D lastP with
  | zero => simp [check] at ok
  | succ k ih =>
    cases node with
    | mismatch x => exact mis N D lastP x hn ok
    | leaf x c s qs => exact leaf N D x c s qs hn ok
    | split p m kids =>
      simp only [check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
        List.all_eq_true] at ok
      obtain ⟨⟨⟨_, hpos⟩, hcop⟩, hall⟩ := ok
      let r := n % m
      let N' := liftN N D m r
      obtain ⟨⟨hD, hm⟩, hkid⟩ := hall r (List.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hpos)))
      have hn' : Nat.ModEq (D*m) n N' :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨Eq.trans hn hD.symm, hm.symm⟩
      cases e : kids[r]? with
      | none => simp [e] at hkid
      | some child =>
        exact ih child N' (D*m) p hn' (by simpa only [e] using hkid)

end E931Cert



namespace E931Cert
open E931Masks Finset

/-- The verified tree at the datum selected by this actual row rules out the original, unbounded n. -/
theorem eliminates {n : ℕ} {r : MaskRow} (had : r.a≤r.d) (hr : r∈expected.toFinset) (realized : Realizes r n) : False := by
  obtain ⟨z,_,hrow,ha,hb,hd,hl,hr',hinit,hgood⟩ := data_lookup (List.mem_toFinset.mp hr)
  have e : (toForced z).1 = r := by cases r; simp_all only [toForced,Prod.fst,MaskRow.mk.injEq, and_self]
  subst r
  have active := E931Forced.all74 hrow realized
  have hN := initSound (fun t ht => ((active t).mpr ht).2.2.2.1) hinit
  have proj := fun (p : ℕ) (hp : p.Prime) (hlarge : 100<p) => E931Forced.projections hrow realized hp hlarge
  apply traverse E931MultiLeaf.fastCheck z.row (n:=n) _ _ z.fuel z.tree z.N z.D 0 hN hgood
  · intro N D p x hn cert
    exact frozen_mismatch had hn realized.1 cert
  · intro N D x c s qs hn cert
    apply checkLeaf_false z.row n N D x c s qs hn _ cert
    intro hx
    exact frozen_initial had hx realized.1 (fun p hp hbig i hi hpi => ((proj p hp hbig).1 i hi).mp hpi)
      (fun p hp hbig j hj hpj => ((proj p hp hbig).2 j hj).mp hpj)
end E931Cert

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1.H2 := by
  intro n d a b hb hba had heq hd hu
  by_contra noHit
  obtain ⟨r,hr,ha,_,hD,hReal⟩ := E931Masks.sourceToRow hb hba had heq hd hu noHit
  exact E931Cert.eliminates (by omega) hr hReal

