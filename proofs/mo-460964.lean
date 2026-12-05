import OMAStatements.S_mo_460964
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The minimum number of swaps is the number of misplaced ones. At the
midpoint of the traversal, the imbalance is the number of open ancestors.
Their distinct depths give a logarithmic bound, uniformly in the cutoff. -/

open Finset Filter OMA.S_mo_460964
open scoped Topology

namespace OMA.PrimeTreeSeparation
noncomputable section

private lemma swap_lower {α : Type*} [DecidableEq α] {t s : Finset α} {k : ℕ}
    (h : Swaps t k s) : (s \ t).card ≤ k := by
  induction h with
  | done => simp
  | @move k s x y hx hy rest ih =>
    have hsub : s \ t ⊆ insert x (insert y (s.erase x) \ t) := by
      intro z hz
      obtain ⟨hzs, hzt⟩ := mem_sdiff.mp hz
      by_cases he : z = x
      · simp [he]
      · exact mem_insert_of_mem (mem_sdiff.mpr
          ⟨mem_insert_of_mem (mem_erase.mpr ⟨he, hzs⟩), hzt⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ih))

private lemma swaps_exist {α : Type*} [DecidableEq α] (s t : Finset α) (h : s.card = t.card) :
    Swaps t (s \ t).card s := by
  by_cases he : s = t
  · subst s
    simpa using (Swaps.done (target := t))
  have hs : ¬ s ⊆ t := fun hs => he (eq_of_subset_of_card_le hs h.ge)
  have ht : ¬ t ⊆ s := fun ht => he (eq_of_subset_of_card_le ht h.le).symm
  obtain ⟨x, hxs, hxt⟩ := Finset.not_subset.mp hs
  obtain ⟨y, hyt, hys⟩ := Finset.not_subset.mp ht
  let s' := insert y (s.erase x)
  have hye : y ∉ s.erase x := fun hy => hys (mem_of_mem_erase hy)
  have hs' : s'.card = t.card := by
    simp only [s', card_insert_of_notMem hye]
    rw [card_erase_add_one hxs, h]
  have hdiff : s' \ t = (s \ t).erase x := by
    ext z
    by_cases hz : z = y
    · subst z
      simp [s', hyt]
    · simp [s', hz, and_assoc]
  have hdec : (s' \ t).card + 1 = (s \ t).card := by
    rw [hdiff, card_erase_add_one (mem_sdiff.mpr ⟨hxs, hxt⟩)]
  rw [← hdec]
  exact Swaps.move x y hxs hys (swaps_exist s' t hs')
termination_by (s \ t).card
decreasing_by exact Nat.lt_of_succ_le hdec.le

private lemma swap_distance {α : Type*} [DecidableEq α] (s t : Finset α)
    (h : s.card = t.card) : sInf {k | Swaps t k s} = (s \ t).card :=
  le_antisymm (Nat.sInf_le (show Swaps t (s \ t).card s from swaps_exist s t h))
    (swap_lower (Nat.sInf_mem (show {k | Swaps t k s}.Nonempty from ⟨_, swaps_exist s t h⟩)))

private lemma path_inj {n : ℕ} : Function.Injective (@path n) := by
  intro v w h
  have hp := congrArg List.prod h
  simp only [path, Nat.prod_primeFactorsList (Nat.succ_ne_zero _)] at hp
  exact Fin.ext (by omega)

private lemma key_inj {n : ℕ} : Function.Injective (@key n) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  have hpath : path v = path w := by simpa [key] using congrArg List.dropLast h
  have hv := path_inj hpath
  subst w
  cases b <;> cases c <;> simp_all [key]

private lemma rank_lt {n : ℕ} {a b : Event n} (h : key a < key b) : rank a < rank b := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩
  · intro he
    have ha : a ∈ univ.filter fun e : Event n => key e < key b := by simp [h]
    rw [← he] at ha
    simp at ha

private lemma early_card (n : ℕ) : (early n).card = n := by
  have hc : Fintype.card (Event n) = 2*n := by simp [Event, Nat.mul_comm]
  have bound (a : Event n) : rank a < 2*n := by
    rw [← hc, ← card_univ]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
    intro he
    have hm : a ∈ univ.filter (fun b : Event n => key b < key a) := by rw [he]; exact mem_univ _
    simp at hm
  have inj : Function.Injective (@rank n) := by
    intro a b hab
    rcases lt_trichotomy (key a) (key b) with h | h | h
    · exact False.elim ((rank_lt h).ne hab)
    · exact key_inj h
    · exact False.elim ((rank_lt h).ne hab.symm)
  let f : Event n → Fin (2*n) := fun a => ⟨rank a, bound a⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h => inj (congrArg Fin.val h), by simpa using hc⟩
  calc
    (early n).card = (range n).card := by
      apply card_bij (fun a _ => rank a)
      · exact fun _ ha => mem_range.mpr (mem_filter.mp ha).2
      · exact fun _ _ _ _ he => inj he
      · intro j hj
        have hj' := mem_range.mp hj
        obtain ⟨a, ha⟩ := hbij.surjective ⟨j, by omega⟩
        have he : rank a = j := congrArg Fin.val ha
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, by omega⟩, he⟩
    _ = n := card_range _

private lemma prefix_lt (p : List ℕ) {a b : List ℕ} (h : a < b) : p++a < p++b := by
  induction p with
  | nil => exact h
  | cons x p ih => exact List.Lex.cons ih

private lemma open_lt_close {n : ℕ} (v : Fin n) :
    rank (v,false) < rank (v,true) := by
  apply rank_lt
  exact prefix_lt (path v) (List.Lex.rel (show 0 < n+2 by omega))

private lemma disjoint_depth (a b : List ℕ) (hl : a.length = b.length) (hne : a ≠ b) :
    (∀ x y : ℕ, a++[x] < b++[y]) ∨ (∀ x y : ℕ, b++[x] < a++[y]) := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all
  | cons p a ih =>
    cases b with
    | nil => simp at hl
    | cons q b =>
      rcases lt_trichotomy p q with h | h | h
      · exact Or.inl fun _ _ => List.Lex.rel h
      · subst q
        have he : a ≠ b := fun h => hne (by rw [h])
        rcases ih b (by simpa using hl) he with hab | hba
        · exact Or.inl fun x y => List.Lex.cons (hab x y)
        · exact Or.inr fun x y => List.Lex.cons (hba x y)
      · exact Or.inr fun _ _ => List.Lex.rel h

private lemma pow_length_le_prod (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private lemma depth_bound {n : ℕ} (v : Fin n) : (path v).length ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  have hb := pow_length_le_prod (path v) (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [path, Nat.prod_primeFactorsList (Nat.succ_ne_zero _)] at hb
  exact hb.trans v.isLt

private def seen (n : ℕ) (b : Bool) : Finset (Fin n) :=
  univ.filter fun v => rank (v,b) < n

private def tag {n : ℕ} (b : Bool) : Fin n ↪ Event n :=
  ⟨fun v => (v,b), fun _ _ h => congrArg Prod.fst h⟩

private lemma tagged {n : ℕ} (s : Finset (Fin n)) (a : Fin n) (b c : Bool) :
    (a,c) ∈ s.map (tag b) ↔ a ∈ s ∧ c = b := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp h
    change (v,b) = (a,c) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hv,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact Finset.mem_map.mpr ⟨a,ha,rfl⟩

private lemma ones_eq (n : ℕ) : ones n = univ.map (tag false) := by
  ext ⟨v,b⟩
  rw [tagged]
  simp [ones]

private lemma early_eq (n : ℕ) :
    early n = (seen n false).map (tag false) ∪ (seen n true).map (tag true) := by
  ext ⟨v,b⟩
  rw [mem_union, tagged, tagged]
  cases b <;> simp [early, seen]

private lemma early_parts (n : ℕ) :
    (seen n false).card + (seen n true).card = n := by
  have hd : Disjoint ((seen n false).map (tag false)) ((seen n true).map (tag true)) := by
    rw [disjoint_left]
    rintro ⟨v,b⟩ hf ht
    obtain ⟨_,rfl⟩ := (tagged _ _ _ _).mp hf
    have hbad := ((tagged _ _ _ _).mp ht).2
    contradiction
  have h := early_card n
  rwa [early_eq, card_union_of_disjoint hd, card_map, card_map] at h

private lemma closed_subset (n : ℕ) : seen n true ⊆ seen n false := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (open_lt_close v).trans (mem_filter.mp hv).2⟩

private lemma separation_eq (n : ℕ) : separation n = (seen n false).card := by
  have h : (ones n).card = ((early n)ᶜ).card := by
    rw [ones_eq, card_map, card_compl, early_card]
    simp [Event]
    omega
  have heq : ones n \ (early n)ᶜ = (seen n false).map (tag false) := by
    ext ⟨v,b⟩
    rw [tagged]
    cases b <;> simp [ones, early, seen]
  rw [separation, swap_distance _ _ h, heq, card_map]

private lemma stack_bound (n : ℕ) :
    (seen n false \ seen n true).card ≤ 1 + Nat.log 2 n := by
  let active := seen n false \ seen n true
  let depth := fun v : Fin n => (path v).length
  have hinj : Set.InjOn depth (active : Set (Fin n)) := by
    intro a ha b hb hl
    by_contra hne
    have hp : path a ≠ path b := fun he => hne (path_inj he)
    have ha' : rank (a,false) < n ∧ n ≤ rank (a,true) := by
      simpa [active, seen] using ha
    have hb' : rank (b,false) < n ∧ n ≤ rank (b,true) := by
      simpa [active, seen] using hb
    rcases disjoint_depth (path a) (path b) hl hp with hab | hba
    · have h := rank_lt (a := (a,true)) (b := (b,false)) (hab (n+2) 0)
      omega
    · have h := rank_lt (a := (b,true)) (b := (a,false)) (hba (n+2) 0)
      omega
  have hs : active.image depth ⊆ range (1 + Nat.log 2 n) := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by dsimp [depth]; have := depth_bound v; omega)
  calc
    active.card = (active.image depth).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (1 + Nat.log 2 n)).card := card_le_card hs
    _ = _ := card_range _

private lemma error_bounds (n : ℕ) :
    3*n ≤ scaledError n + (1 + Nat.log 2 n) ∧ scaledError n ≤ 3*n := by
  have h1 := early_parts n
  have h2 := card_le_card (closed_subset n)
  have h3 := stack_bound n
  rw [card_sdiff_of_subset (closed_subset n)] at h3
  rw [scaledError, separation_eq]
  omega

private lemma count_bounds (N k : ℕ) (hk : k ≤ N) :
    k ≤ countBelow N k ∧ countBelow N k ≤ k + (1 + Nat.log 2 N) := by
  have hlo : range k ⊆ (range N).filter (fun j => scaledError (j+1) ≤ 3*k) := by
    intro j hj
    have hj' := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (error_bounds (j+1)).2.trans (by omega)⟩
  have hup : (range N).filter (fun j => scaledError (j+1) ≤ 3*k) ⊆
      range (k + (1 + Nat.log 2 N)) := by
    intro j hj
    obtain ⟨hj, hq⟩ := mem_filter.mp hj
    have hN := mem_range.mp hj
    have hlog : Nat.log 2 (j+1) ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
    have := (error_bounds (j+1)).1
    exact mem_range.mpr (by omega)
  exact ⟨by simpa [countBelow] using card_le_card hlo,
    by simpa [countBelow] using card_le_card hup⟩

private lemma uniform_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, |(countBelow N k : ℝ) / N - (k : ℝ) / N| < ε := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => 1 / (N : ℝ) +
      (Real.log (N : ℝ) / (N : ℝ)) / Real.log 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add (hlog.div_const (Real.log 2))
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop 0] with N hN hpos
  intro k hk
  obtain ⟨hl, hu⟩ := count_bounds N k hk
  have hpos' : 0 ≤ (N : ℝ) := by positivity
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hpos')]
  apply lt_of_le_of_lt _ hN
  calc
    ((countBelow N k : ℝ) - k) / N ≤ (1 + (Nat.log 2 N : ℝ)) / N := by
      apply div_le_div_of_nonneg_right _ hpos'
      have h : (countBelow N k : ℝ) ≤ k + (1 + (Nat.log 2 N : ℝ)) := by exact_mod_cast hu
      linarith
    _ ≤ (1 + Real.log (N : ℝ) / Real.log 2) / N := by
      apply div_le_div_of_nonneg_right _ hpos'
      apply add_le_add_right
      simpa [Real.logb] using Real.natLog_le_logb N 2
    _ = _ := by ring

theorem answer : type_of% @OMA.S_mo_460964.main :=
  ⟨error_bounds, count_bounds, uniform_limit⟩

end
end OMA.PrimeTreeSeparation

theorem OMA.solution : type_of% @OMA.S_mo_460964.main := OMA.PrimeTreeSeparation.answer
