import OMAStatements.S_mo_368080
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
-- Credit: @jaredwilder
-- Uniform residue discrepancy; classify via m=1; powers of two have logarithmic local count.
namespace MSLDistribution
open OMA.S_mo_368080
open Finset
open scoped Classical
lemma int_mem_interval (a b : ℝ) (x : ℤ) : x ∈ interval a b ↔ a < (x : ℝ) ∧ (x : ℝ) ≤ b := by
  simp [interval, Int.floor_lt, Int.le_floor]
lemma count_one (S : Set ℤ) (a b : ℝ) :
    count S 1 0 a b = ((interval a b).filter fun x => x ∈ S).card := by
  classical
  simp [count]
lemma interval_error (a b : ℝ) (hab : a ≤ b) :
    |((interval a b).card : ℝ) - (b-a)| ≤ 1 := by
  have hfl : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  rw [interval,Int.card_Ioc, ← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le a,Int.floor_le b,Int.lt_floor_add_one a,Int.lt_floor_add_one b]
lemma count_partition (S : Set ℤ) (a b : ℝ) :
    count S 1 0 a b + count Sᶜ 1 0 a b = (interval a b).card := by
  classical
  simp only [count_one,Set.mem_compl_iff]
  exact Finset.card_filter_add_card_filter_not (s:=interval a b) (fun x => x ∈ S)
lemma finite_of_bound (S : Set ℤ)
    (B : ℕ) (h : ∀ a b : ℝ, 1 ≤ b-a → count S 1 0 a b ≤ B) : S.Finite := by
  classical
  by_contra hf
  obtain ⟨t,ht,hc⟩ := (show S.Infinite from hf).exists_subset_card_eq (B+1)
  have hn : t.Nonempty := Finset.card_pos.mp (by omega)
  let a : ℝ := (t.min' hn : ℝ)-1
  let b : ℝ := (t.max' hn : ℝ)
  have hab : 1 ≤ b-a := by
    have hx := Finset.min'_le t _ (Finset.max'_mem t hn)
    have hx' : (t.min' hn : ℝ) ≤ (t.max' hn : ℝ) := by exact_mod_cast hx
    dsimp [a,b]; linarith
  have hsub : t ⊆ (interval a b).filter (fun x => x ∈ S) := by
    intro x hx
    have hl : (t.min' hn : ℝ) ≤ (x : ℝ) := by exact_mod_cast Finset.min'_le t x hx
    have hh : (x : ℝ) ≤ (t.max' hn : ℝ) := by exact_mod_cast Finset.le_max' t x hx
    exact Finset.mem_filter.mpr ⟨(int_mem_interval _ _ _).2 ⟨by dsimp [a]; linarith, hh⟩,ht hx⟩
  have he := Finset.card_le_card hsub
  rw [← count_one S] at he
  have := h a b hab
  omega
lemma residue_card (m : ℕ) (hm : 0 < m) (r : ℤ) (a b : ℝ) (hab : 1 ≤ b-a) :
    |(count Set.univ m r a b : ℝ) - (b-a)/(m:ℝ)| ≤ 1 := by
  classical
  let u := (a-(r:ℝ))/(m:ℝ)
  let v := (b-(r:ℝ))/(m:ℝ)
  have huv : u ≤ v := by
    dsimp [u, v]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (by linarith) _) (by positivity)
  have he : count Set.univ m r a b = (interval u v).card := by
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [count, interval, Set.mem_univ, true_and]
    simp_rw [← Int.modEq_iff_dvd, @Int.modEq_comm _ r]
    rw [Int.Ioc_filter_modEq_card _ _ (by exact_mod_cast hm), Int.card_Ioc, Int.toNat_eq_max]
    simp only [u, v, ← Int.cast_sub, Int.floor_div_cast_of_nonneg (Int.natCast_nonneg m),
      Int.floor_intCast, Int.floor_div_natCast, Int.floor_sub_intCast]
  simpa only [← he, show v-u = (b-a)/(m:ℝ) by dsimp [u, v]; ring]
    using interval_error u v huv
lemma missing_bound (S : Set ℤ) (m : ℕ) (r : ℤ) (a b : ℝ) :
    count S m r a b ≤ count Set.univ m r a b ∧
    count Set.univ m r a b ≤ count S m r a b + count Sᶜ 1 0 a b := by
  classical
  unfold count
  constructor
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter,Set.mem_univ,true_and] at *
    exact ⟨hx.1,hx.2.2⟩
  · let t := (interval a b).filter (fun x => (m:ℤ) ∣ x-r)
    have hh := Finset.card_filter_add_card_filter_not (s:=t) (fun x => x∈S)
    have h1 : t.filter (fun x => x ∈ S) = (interval a b).filter (fun x => x∈S ∧ (m:ℤ) ∣ x-r) := by
      ext x; simp [t]; tauto
    have h2 : (t.filter fun x => x ∉ S) ⊆ (interval a b).filter (fun x => x ∈ Sᶜ ∧ (1:ℤ) ∣ x-0) := by
      intro x hx; simp [t] at hx ⊢; exact ⟨hx.1.1,hx.2⟩
    have h3 := Finset.card_le_card h2
    rw [h1] at hh
    simp only [Set.mem_univ,true_and,Nat.cast_one,one_dvd,and_true] at *
    change t.card ≤ _
    omega
lemma admissible_id : Admissible (fun n => (n:ℝ)) := by
  refine ⟨by norm_num,?_,0,?_⟩
  · intro m n h; push_cast; rfl
  · intro p k hp hk; push_cast; simp
lemma finite_well (S : Set ℤ) (hf : S.Finite) : WellDistributed S := by
  classical
  refine ⟨_,admissible_id,?_⟩
  intro e he
  refine ⟨0,by norm_num,?_⟩
  intro m hm r
  left
  refine ⟨hf.toFinset.card,?_⟩
  intro a b hab
  unfold count
  apply Finset.card_le_card
  intro x hx
  exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2.1
lemma sparse_well (S : Set ℤ) (hs : SparseComplement S) : WellDistributed S := by
  refine ⟨_,admissible_id,?_⟩
  intro e he
  obtain ⟨C,hC,h⟩ := hs e he
  refine ⟨C+1,by linarith,?_⟩
  intro m hm r
  right
  intro a b hab
  have h1 := residue_card m hm r a b hab
  have h2 := missing_bound S m r a b
  have h3 := h a b hab
  have h4 := Real.one_le_rpow hab he.le
  have h5 : (count S m r a b : ℝ) ≤ count Set.univ m r a b := by exact_mod_cast h2.1
  have h6 : (count Set.univ m r a b : ℝ) ≤ count S m r a b + count Sᶜ 1 0 a b := by exact_mod_cast h2.2
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith
lemma well_class (S : Set ℤ) (hw : WellDistributed S) : S.Finite ∨ SparseComplement S := by
  by_cases hf : S.Finite
  · exact Or.inl hf
  right
  obtain ⟨g,hg,hw⟩ := hw
  intro e he
  obtain ⟨C,hC,h⟩ := hw e he
  rcases h 1 (by norm_num) 0 with ⟨B,hB⟩ | hB
  · exact (hf (finite_of_bound S B hB)).elim
  refine ⟨C+1,by linarith,?_⟩
  intro a b hab
  have h1 := hB a b hab
  rw [hg.1,div_one,abs_le] at h1
  have h2 := interval_error a b (by linarith)
  rw [abs_le] at h2
  have h3 : (count S 1 0 a b : ℝ) + count Sᶜ 1 0 a b = (interval a b).card := by exact_mod_cast count_partition S a b
  have h4 := Real.one_le_rpow hab he.le
  nlinarith
noncomputable def powerIndex (x : ℤ) : ℕ := if h : x ∈ powersOfTwo then Classical.choose h else 0
lemma powerIndex_spec (x : ℤ) (hx : x ∈ powersOfTwo) : x = (2:ℤ)^powerIndex x := by
  unfold powerIndex
  rw [dif_pos hx]
  exact Classical.choose_spec hx
lemma sparse_powers : SparseComplement powersOfTwoᶜ := by
  intro e he
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+ (2:ℝ)^e / (e * Real.log 2), by positivity, ?_⟩
  intro a b hab
  rw [compl_compl,count_one]
  let t := (interval a b).filter fun x => x ∈ powersOfTwo
  change (t.card:ℝ) ≤ _
  by_cases ht : t.Nonempty
  · let x := t.min' ht
    have hx : x ∈ t := Finset.min'_mem _ _
    have hxpow := powerIndex_spec x (Finset.mem_filter.mp hx).2
    let u := powerIndex x
    let D := Real.log (b-a+1) / Real.log 2
    have hD : 0 ≤ D := by
      dsimp [D]
      exact div_nonneg (Real.log_nonneg (by linarith)) hlog.le
    have hm : ∀ y ∈ t, u ≤ powerIndex y := by
      intro y hy
      have hxy := Finset.min'_le t y hy
      have hpow := powerIndex_spec y (Finset.mem_filter.mp hy).2
      by_contra! hh
      have hh' := pow_lt_pow_right₀ (a := (2:ℤ)) (by norm_num) hh
      change (2:ℤ)^powerIndex y < (2:ℤ)^powerIndex x at hh'
      omega
    have hbd : ∀ y ∈ t, ((powerIndex y-u : ℕ):ℝ) ≤ D := by
      intro y hy
      have hxy := hm y hy
      have hy1 := powerIndex_spec y (Finset.mem_filter.mp hy).2
      have hxi := (int_mem_interval a b x).1 (Finset.mem_filter.mp hx).1
      have hyi := (int_mem_interval a b y).1 (Finset.mem_filter.mp hy).1
      have hx' : (x:ℝ) = (2:ℝ)^u := by exact_mod_cast hxpow
      have hy' : (y:ℝ) = (2:ℝ)^powerIndex y := by exact_mod_cast hy1
      have hsplit : (2:ℝ)^powerIndex y = 2^u * 2^(powerIndex y-u) := by
        rw [← pow_add, Nat.add_sub_of_le hxy]
      have hpu : (1:ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
      have hpd : (1:ℝ) ≤ 2^(powerIndex y-u) := one_le_pow₀ (by norm_num)
      have hp : (2:ℝ)^(powerIndex y-u) ≤ b-a+1 := by
        rw [hy',hsplit] at hyi
        rw [hx'] at hxi
        nlinarith
      have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^(powerIndex y-u)) hp
      rw [Real.log_pow] at hl
      dsimp [D]
      exact (le_div_iff₀ hlog).2 hl
    have hc : t.card ≤ (Finset.range (⌊D⌋₊+1)).card := by
      apply Finset.card_le_card_of_injOn (fun y => powerIndex y-u)
      · intro y hy
        simp only [Finset.coe_range,Set.mem_Iio]
        have h := Nat.le_floor (hbd y hy)
        omega
      · intro y hy z hz heq
        change powerIndex y-u = powerIndex z-u at heq
        have hy' := hm y hy
        have hz' := hm z hz
        have h : powerIndex y = powerIndex z := by omega
        rw [powerIndex_spec y (Finset.mem_filter.mp hy).2, powerIndex_spec z (Finset.mem_filter.mp hz).2,h]
    have hc' : (t.card:ℝ) ≤ D+1 := by
      rw [Finset.card_range] at hc
      have hc'' : (t.card:ℝ) ≤ (⌊D⌋₊:ℝ)+1 := by exact_mod_cast hc
      linarith [Nat.floor_le hD]
    have hl := Real.log_le_rpow_div (x:=b-a+1) (by linarith) he
    have hp := Real.rpow_le_rpow (x:=b-a+1) (y:=2*(b-a)) (by linarith) (by linarith) he.le
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ b-a)] at hp
    have h1 : 1 ≤ (b-a)^e := Real.one_le_rpow hab he.le
    have h2 : D ≤ ((2:ℝ)^e * (b-a)^e)/(e*Real.log 2) := by
      dsimp [D]
      apply (div_le_iff₀ hlog).2
      have ha := (le_div_iff₀ he).1 (hl.trans (div_le_div_of_nonneg_right hp he.le))
      field_simp
      nlinarith
    calc
      (t.card:ℝ) ≤ D+1 := hc'
      _ ≤ _ := by
        rw [add_mul,one_mul]
        have h3 : ((2:ℝ)^e * (b-a)^e)/(e*Real.log 2) = ((2:ℝ)^e/(e*Real.log 2))*(b-a)^e := by ring
        rw [h3] at h2
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp
    positivity
end MSLDistribution

open MSLDistribution
open OMA.S_mo_368080
theorem OMA.solution : type_of% @OMA.S_mo_368080.main := by
  refine ⟨?_,sparse_well _ sparse_powers⟩
  intro S
  exact ⟨well_class S, fun h => h.elim (finite_well S) (sparse_well S)⟩
