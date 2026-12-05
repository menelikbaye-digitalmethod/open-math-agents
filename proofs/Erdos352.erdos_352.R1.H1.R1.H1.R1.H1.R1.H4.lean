import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Colour each vertical column by the ordinate modulo a common stride.
Every colour gives a collinear set all of whose pairs are high at a single
extreme-column apex. The number of colours is linear in the area target. -/
namespace Fan352
open Finset
abbrev Site := ℤ × ℤ
def det (p q r : Site) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def axis (vertical : Bool) (p : Site) : ℤ := if vertical then p.1 else p.2
lemma by_axis (v : Bool) (p q r : Site) (eq : axis v p=axis v q) :
    |det p q r| = |axis (!v) q-axis (!v) p| * |axis v r-axis v p| := by
  cases v <;> simp only [axis,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at *
  · simp [det,eq,abs_mul]
  · simp [det,eq,abs_mul]
lemma axis_inj (v : Bool) {p q : Site} (h : axis v p=axis v q) (h' : axis (!v) p=axis (!v) q) : p=q := by
  cases v
  · exact Prod.ext h' h
  · exact Prod.ext h h'

lemma large_fan {E : Finset Site} (ne : E.Nonempty) (v : Bool) {t : ℤ} (ht : 0<t)
    (diam : ∀ p ∈ E, ∀ q ∈ E, |axis v p-axis v q| < t)
    (other : ∀ p ∈ E, ∀ q ∈ E, |axis (!v) p-axis (!v) q| < t)
    {K : ℕ} (large : 12*(K:ℤ)*t < E.card) :
    ∃ a ∈ E, ∃ U ⊆ E, K ≤ U.card ∧
      (∀ p ∈ U, ∀ q ∈ U, axis v p=axis v q) ∧
      ∀ p ∈ U, ∀ q ∈ U, p ≠ q → t < |det p q a| := by
  classical
  obtain ⟨l,hl,hmin⟩ := E.exists_min_image (axis v) ne
  obtain ⟨r,hr,hmax⟩ := E.exists_max_image (axis v) ne
  let W := axis v r - axis v l
  have w0 : 0 ≤ W := sub_nonneg.mpr (hmax l hl)
  have wt : W<t := (le_abs_self _).trans_lt (diam r hr l hl)
  by_cases zero : W=0
  · have col (p : Site) (hp : p ∈ E) : axis v p=axis v l := by
      have a := hmin p hp
      have b := hmax p hp
      dsimp [W] at zero; omega
    obtain ⟨b,hb,min'⟩ := E.exists_min_image (axis (!v)) ne
    have c : E.card ≤ (Icc (axis (!v) b) (axis (!v) b+t-1)).card := by
      apply card_le_card_of_injOn (axis (!v))
      · intro x hx
        have h := (le_abs_self _).trans_lt (other x hx b hb)
        exact mem_Icc.mpr ⟨min' x hx,by omega⟩
      · intro x hx y hy eq
        exact axis_inj v ((col x hx).trans (col y hy).symm) eq
    have z := Int.ofNat_le.mpr c
    rw [Int.card_Icc_of_le (a := axis (!v) b) (b := axis (!v) b+t-1) (by omega)] at z
    by_cases k0 : K=0
    · exact ⟨l,hl,∅,empty_subset _,by simp [k0],by simp,by simp⟩
    · have k1 : 1 ≤ (K:ℤ) := by omega
      nlinarith only [large,z,mul_le_mul_of_nonneg_right k1 ht.le,ht]
  have wp : 0<W := by omega
  let d := (2*t)/W+1
  have dp : 0<d := by dsimp [d]; have := Int.ediv_nonneg (show 0 ≤ 2*t by omega) wp.le; omega
  have rem := Int.emod_add_ediv_mul (2*t) W
  have rem0 := Int.emod_nonneg (2*t) wp.ne'
  have remw := Int.emod_lt_of_pos (2*t) wp
  have bounds : 2*t < d*W ∧ d*W ≤ 2*t+W := by dsimp [d]; constructor <;> nlinarith only [rem,rem0,remw]
  have dcap : d ≤ d*W := by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ W by omega) dp.le
  have rect : (W+1)*d ≤ 12*t := by nlinarith only [bounds.2,dcap,wt,ht]
  let label := fun p : Site => (axis v p,axis (!v) p % d)
  let I := E.image label
  have number : (I.card:ℤ) ≤ (W+1)*d := by
    let G := Icc (axis v l) (axis v r) ×ˢ Icc 0 (d-1)
    have sub : I ⊆ G := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmin _ hp,hmax _ hp⟩,
        mem_Icc.mpr ⟨Int.emod_nonneg _ dp.ne',by change axis (!v) p % d ≤ d-1; have := Int.emod_lt_of_pos (axis (!v) p) dp; omega⟩⟩
    have h := Int.ofNat_le.mpr (card_le_card sub)
    dsimp [G] at h
    rw [card_product,Nat.cast_mul,Int.card_Icc_of_le (a := axis v l) (b := axis v r)
      (by dsimp [W] at w0; omega),Int.card_Icc_of_le (a := 0) (b := d-1) (by omega)] at h
    dsimp [W]
    convert h using 1 <;> ring
  let C (z : Site) := E.filter fun p => label p=z
  obtain ⟨z,hz,big⟩ := I.exists_max_image (fun z => (C z).card) (ne.image _)
  have size : E.card ≤ I.card*(C z).card := by
    calc
      E.card = _ := card_eq_sum_card_image label E
      _ ≤ ∑ _ ∈ I, (C z).card := sum_le_sum big
      _ = _ := by simp
  have rich : K ≤ (C z).card := by
    by_contra! tiny
    have a : (E.card:ℤ) ≤ (I.card:ℤ)*((C z).card:ℤ) := by exact_mod_cast size
    have b : ((C z).card:ℤ) ≤ K := by omega
    have c := mul_le_mul (number.trans rect) b (by positivity) (by omega)
    nlinarith only [a,c,large]
  have first {p : Site} (hp : p ∈ C z) : axis v p=z.1 := congrArg Prod.fst (mem_filter.mp hp).2
  have second {p : Site} (hp : p ∈ C z) : axis (!v) p % d=z.2 := congrArg Prod.snd (mem_filter.mp hp).2
  obtain ⟨a,ha,far⟩ : ∃ a ∈ E, W ≤ 2*|axis v a-z.1| := by
    have tri := abs_sub_le (axis v r) z.1 (axis v l)
    rw [abs_sub_comm z.1 (axis v l)] at tri
    change |W| ≤ _ at tri
    rw [abs_of_nonneg w0] at tri
    by_cases h : W ≤ 2*|axis v r-z.1|
    · exact ⟨r,hr,h⟩
    · exact ⟨l,hl,by omega⟩
  refine ⟨a,ha,C z,filter_subset _ _,rich,fun _ hp _ hq => (first hp).trans (first hq).symm,?_⟩
  intro p hp q hq neq
  have same := (first hp).trans (first hq).symm
  rw [by_axis v p q a same,first hp]
  have diff : axis (!v) q-axis (!v) p ≠ 0 := by
    intro eq
    exact neq (axis_inj v same (sub_eq_zero.mp eq).symm)
  have mod := (second hq).trans (second hp).symm
  have div : d ∣ axis (!v) q-axis (!v) p := by
    exact Int.modEq_iff_dvd.mp mod.symm
  have cap : d ≤ |axis (!v) q-axis (!v) p| := Int.le_of_dvd (abs_pos.mpr diff) (by
    rcases le_total 0 (axis (!v) q-axis (!v) p) with h|h
    · rwa [abs_of_nonneg h]
    · simpa only [abs_of_nonpos h,dvd_neg] using div)
  have h1 := mul_le_mul_of_nonneg_left far dp.le
  have h2 := mul_le_mul_of_nonneg_right cap (abs_nonneg (axis v a-z.1))
  nlinarith only [bounds.1,h1,h2]

end Fan352
open Fan352 in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro m hm S gap K large E sub half vertical
  let t := 2*(m:ℤ)^2
  have ht : 0<t := by dsimp [t]; positivity
  have diam (v : Bool) (p : Site) (hp : p∈E) (q : Site) (hq : q∈E) : |axis v p-axis v q| < t := by
    have h := gap q (sub hq) p (sub hp) q (sub hq)
    have b : max |p.1-q.1| |p.2-q.2| < t := by simpa [t,abs_mul,sq_nonneg] using h
    cases v
    · exact (le_max_right _ _).trans_lt b
    · exact (le_max_left _ _).trans_lt b
  have need : 12*(K:ℤ)*t < E.card := by
    have k : 48*K ≤ 1024*(K+1)^2 := by nlinarith [Nat.zero_le (K^2)]
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right (m^2) k) large
    have n : 24*K*m^2 < E.card := by nlinarith only [h,half]
    dsimp [t]
    exact_mod_cast (show 12*K*(2*m^2) < E.card by nlinarith only [n])
  have ne : E.Nonempty := by
    by_contra! empty
    simp [empty] at need
    exact (not_lt_of_ge (mul_nonneg (by positivity) ht.le)) need
  obtain ⟨a,ha,U,hU,size,col,high⟩ := large_fan ne vertical ht (diam _) (diam _) need
  refine ⟨a,ha,U,hU,size,?_,high⟩
  intro p hp q hq
  have h := col p hp q hq
  cases vertical <;> exact h
