import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Pairs of occupied heights avoid an entire interval of differences.
Count rows in bins of length L, using a common width and row mesh. -/
namespace Rows352
open Finset
abbrev Site := ℤ × ℤ
def det (p q r : Site) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def span (p q : Site) := max |q.1-p.1| |q.2-p.2|
def point (flip : Bool) (o i y : ℤ) : Site := if flip then (y,o+i) else (o+i,y)

lemma unsigned {t : ℤ} {S : Finset Site}
    (avoid : ∀ p∈S, ∀ q∈S, ∀ r∈S, span p q < |det p q r-t|)
    {p q r : Site} (hp : p∈S) (hq : q∈S) (hr : r∈S) :
    span p q < abs (|det p q r|-t) := by
  by_cases sign : 0 ≤ det p q r
  · rw [abs_of_nonneg sign]; exact avoid _ hp _ hq _ hr
  · have sym : det q p r= -det p q r := by dsimp [det];ring
    have s : span q p=span p q := by simp only [span,abs_sub_comm]
    have h := avoid _ hq _ hp _ hr
    rwa [abs_of_neg (lt_of_not_ge sign),← sym,← s]

lemma row_bound {t w g L o : ℤ} (hw : 0 < w) (hg : 0 < g) (hl : 0 < L)
    (mesh : g*L ≤ w) (flip : Bool) {S : Finset Site}
    (avoid : ∀ p∈S, ∀ q∈S, ∀ r∈S, span p q < |det p q r-t|)
    (pos : 0 < t) (Y : Finset ℤ) (ne : Y.Nonempty)
    (height : ∀ y∈Y, ∀ z∈Y, |y-z| ≤ w)
    (rows : ∀ y∈Y, point flip o w y∈S ∧ ∀ j∈Set.Icc 0 w, ∃ i∈Set.Icc 0 w,
      i≤j ∧ j < i+g ∧ point flip o i y∈S) : (L+1)*(Y.card:ℤ) ≤ 8*t := by
  classical
  have left (y : ℤ) (hy : y∈Y) : point flip o 0 y∈S := by
    obtain ⟨i,hi,ij,_,hin⟩ := (rows y hy).2 0 ⟨le_rfl,hw.le⟩
    have eq : i=0 := le_antisymm ij hi.1
    rwa [eq] at hin
  have base (y z : ℤ) : w ≤ span (point flip o 0 y) (point flip o w z) := by
    cases flip <;> simp [span,point,abs_of_pos hw]
  have wt : w < t := by
    obtain ⟨y,hy⟩ := ne
    have h := avoid _ (left y hy) _ (rows y hy).1 _ (left y hy)
    have eq : det (point flip o 0 y) (point flip o w y) (point flip o 0 y)=0 := by simp [det]
    rw [eq,zero_sub,abs_neg,abs_of_pos pos] at h
    exact (base _ _).trans_lt h
  have gap (y z : ℤ) (hy : y∈Y) (hz : z∈Y) (small : z-y ≤ L) : w*(z-y) ≤ t := by
    by_contra! large
    let d := z-y
    have dp : 0 < d := by
      by_contra! neg
      exact large.not_ge ((mul_nonpos_of_nonneg_of_nonpos hw.le neg).trans pos.le)
    let j := t/d
    have j0 : 0≤j := Int.ediv_nonneg pos.le dp.le
    have jw : j < w := (Int.ediv_lt_iff_lt_mul dp).mpr large
    obtain ⟨i,hi,ij,ji,hit⟩ := (rows y hy).2 j ⟨j0,jw.le⟩
    have discr := unsigned avoid (left y hy) (rows z hz).1 hit
    have id : |det (point flip o 0 y) (point flip o w z) (point flip o i y)|=i*d := by
      cases flip <;> simp [point,det,d,abs_mul,abs_of_nonneg hi.1,abs_of_pos dp,mul_comm]
    have rem := Int.emod_add_ediv_mul t d
    change t%d+j*d=t at rem
    have rl := Int.emod_nonneg t dp.ne'
    have ru := Int.emod_lt_of_pos t dp
    have step0 := mul_le_mul_of_nonneg_right ij dp.le
    have step1 := mul_le_mul_of_nonneg_right (show j ≤ i+g-1 by omega) dp.le
    have mesh' := (mul_le_mul_of_nonneg_left small hg.le).trans mesh
    change g*d ≤ w at mesh'
    have close : |i*d-t| ≤ w := abs_le.mpr ⟨by nlinarith only [rem,ru,step1,mesh'],
      by nlinarith only [rem,rl,step0,hw]⟩
    rw [id] at discr
    exact (not_lt_of_ge close) ((base _ _).trans_lt discr)
  obtain ⟨y0,hy0,min0⟩ := Y.exists_min_image id ne
  let bin (y : ℤ) := (y-y0)/L
  let I := Y.image bin
  let C (b : ℤ) := Y.filter fun y => bin y=b
  have isize : (I.card:ℤ) ≤ w/L+1 := by
    have sub : I ⊆ Icc 0 (w/L) := by
      intro b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (sub_nonneg.mpr (min0 y hy)) hl.le,
        Int.ediv_le_ediv hl ((le_abs_self _).trans (height y hy y0 hy0))⟩
    have h := Int.ofNat_le.mpr (card_le_card sub)
    rw [Int.card_Icc_of_le (a := 0) (b := w/L) (by have := Int.ediv_nonneg hw.le hl.le;omega)] at h
    omega
  obtain ⟨k,hk,most⟩ := I.exists_max_image (fun b => (C b).card) (ne.image _)
  obtain ⟨y,hy,hybin⟩ := mem_image.mp hk
  have cne : (C k).Nonempty := ⟨y,mem_filter.mpr ⟨hy,hybin⟩⟩
  obtain ⟨lo,hlo,low⟩ := (C k).exists_min_image id cne
  obtain ⟨hi,hhi,high⟩ := (C k).exists_max_image id cne
  have same := (mem_filter.mp hlo).2.trans (mem_filter.mp hhi).2.symm
  change (lo-y0)/L = (hi-y0)/L at same
  have er := Int.emod_add_ediv_mul (hi-y0) L
  have el := Int.emod_add_ediv_mul (lo-y0) L
  rw [same] at el
  have diff : hi-lo ≤ L := by
    have a := Int.emod_nonneg (lo-y0) hl.ne'
    have b := Int.emod_lt_of_pos (hi-y0) hl
    omega
  have width := gap lo hi (mem_filter.mp hlo).1 (mem_filter.mp hhi).1 diff
  have csize : ((C k).card:ℤ) ≤ hi-lo+1 := by
    have sub : C k ⊆ Icc lo hi := by intro x hx; exact mem_Icc.mpr ⟨low x hx,high x hx⟩
    have h := Int.ofNat_le.mpr (card_le_card sub)
    have lh : lo ≤ hi := low _ hhi
    rw [Int.card_Icc_of_le (a := lo) (b := hi) (by omega)] at h
    omega
  have ycount : Y.card ≤ I.card*(C k).card := by
    calc
      Y.card = _ := card_eq_sum_card_image bin Y
      _ ≤ ∑ _ ∈ I,(C k).card := sum_le_sum most
      _ = _ := by simp
  have l_le : L ≤ w := by
    have h := mul_le_mul_of_nonneg_right (show 1≤g by omega) hl.le
    simpa using h.trans mesh
  have a := mul_le_mul_of_nonneg_right isize hl.le
  have b := Int.emod_add_ediv_mul w L
  have c := Int.emod_nonneg w hl.ne'
  have bins : (L+1)*(I.card:ℤ) ≤ 4*w := by
    have b1 : (I.card:ℤ)*L ≤ 2*w := by nlinarith only [a,b,c,l_le]
    have b2 := mul_le_mul_of_nonneg_left (show 1≤L by omega) (Int.natCast_nonneg I.card)
    nlinarith only [b1,b2]
  have v0 : 0 ≤ hi-lo+1 := by have : lo≤hi := low _ hhi;omega
  have h := mul_le_mul bins csize (by positivity) (by omega)
  have yy : (Y.card:ℤ) ≤ (I.card:ℤ)*(C k).card := by exact_mod_cast ycount
  nlinarith only [mul_le_mul_of_nonneg_left yy (show 0≤L+1 by omega),h,width,wt]

end Rows352
open Rows352 in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro m hm S avoid cert
  obtain ⟨flip,o,w,g,L,Y,hw,hg,hL,mesh,height,rows,size⟩ := cert
  by_cases ne : Y.Nonempty
  · have h := row_bound hw hg hL mesh flip avoid (by positivity) Y ne height rows
    have last : (S.card:ℤ) ≤ 32*(m:ℤ)^2 := by nlinarith only [h,size]
    exact_mod_cast last
  · have eq := Finset.not_nonempty_iff_eq_empty.mp ne
    have z : (S.card:ℤ) ≤ 0 := by simpa only [eq,Finset.card_empty,Nat.cast_zero,mul_zero] using size
    omega
