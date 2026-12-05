import OMAStatements.S_oeis_a373097
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # Two conjectures on first differences of OEIS A373097

Clark Kimberling conjectured that the sequence has infinitely many first
differences equal to one and unbounded first differences. We prove the first
assertion by isolating paths to ceilings of powers of 3/2, and the second
by bounding growth from below via the recurrence.

Source: https://oeis.org/A373097. Credit: @jiyongparkphysics.
-/

namespace A373097Path

def rise (m j : ℕ) : ℕ := ⌈(m : ℚ) * (3/2 : ℚ)^j⌉₊

def endpoint (ws : List ℕ) := ws.foldl rise 1

def Admissible : List ℕ → Prop
  | [] => True
  | j :: rest => 2 ≤ j ∧ ∀ k ∈ rest, 1 ≤ k

end A373097Path

namespace A373097Path

abbrev ratio : ℚ := 3/2

theorem lowerRise (m j : ℕ) : (m : ℚ) * ratio^j ≤ rise m j := Nat.le_ceil _

theorem upperRise (m j : ℕ) : (rise m j : ℚ) < (m:ℚ)*ratio^j+1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem lowerWord (m : ℕ) (ws : List ℕ) :
    (m : ℚ)*ratio^ws.sum ≤ ws.foldl rise m := by
  induction ws generalizing m with
  | nil => simp
  | cons j ws ih =>
    simp only [List.foldl_cons, List.sum_cons, pow_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (lowerRise m j) (by positivity)).trans (ih _)

private def unit (m : ℕ) := rise m 1

private lemma unitMono : Monotone unit := by
  intro m n h
  apply Nat.ceil_le_ceil
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private lemma unitBound (m : ℕ) : (unit m : ℚ)+1 ≤ ratio*((m:ℚ)+1) := by
  have hx : (2 : ℚ)*unit m < 3*m+2 := by
    have := upperRise m 1
    change (rise m 1 : ℚ) < _ at this
    unfold unit
    norm_num [ratio] at this ⊢
    linarith
  have hi : 2*unit m < 3*m+2 := by exact_mod_cast hx
  have hj : 2*unit m ≤ 3*m+1 := by omega
  have hq : (2:ℚ)*unit m ≤ 3*m+1 := by exact_mod_cast hj
  dsimp [ratio]
  linarith

private lemma iterLower (m j : ℕ) : (m : ℚ)*ratio^j ≤ unit^[j] m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans (by simpa [unit] using lowerRise (unit^[j] m) 1)

private lemma iterUpper (m j : ℕ) : (unit^[j] m : ℚ)+1 ≤ ratio^j*((m : ℚ)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      _ ≤ ratio * ((unit^[j] m : ℚ)+1) := unitBound _
      _ ≤ ratio * (ratio^j*((m : ℚ)+1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

private lemma wordIter (ws : List ℕ) (m : ℕ) : ws.foldl rise m ≤ unit^[ws.sum] m := by
  induction ws generalizing m with
  | nil => simp
  | cons j ws ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [Nat.add_comm j, Function.iterate_add_apply]
    exact (ih _).trans ((unitMono.iterate _) (Nat.ceil_le.mpr (iterLower m j)))

theorem upperWord (ws : List ℕ) (m : ℕ) :
    ((ws.foldl rise m : ℕ) : ℚ) < ratio^ws.sum * ((m : ℚ)+1) := by
  have h : ((ws.foldl rise m : ℕ) : ℚ) ≤ unit^[ws.sum] m := by exact_mod_cast wordIter ws m
  linarith [iterUpper m ws.sum]

theorem globalUpper (d : ℕ) (ws : List ℕ) (hd : 2 ≤ d) :
    (endpoint (d::ws) : ℚ) < 2*ratio^(d+ws.sum) := by
  have hh : ratio^2 ≤ ratio^d := pow_le_pow_right₀ (by norm_num) hd
  have h0 := upperRise 1 d
  have h1 := upperWord ws (rise 1 d)
  have hcoeff : (rise 1 d : ℚ)+1 ≤ 2*ratio^d := by
    norm_num [ratio] at hh h0 ⊢
    linarith
  change ((ws.foldl rise (rise 1 d) : ℕ) : ℚ) < _
  rw [pow_add]
  calc
    _ < ratio^ws.sum*((rise 1 d:ℚ)+1) := h1
    _ ≤ ratio^ws.sum*(2*ratio^d) := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = _ := by ring

theorem alternativeFirst (d : ℕ) (ws : List ℕ) (hd : 3 ≤ d) (hlen : 6 ≤ d+ws.sum) :
    (endpoint (d::ws) : ℚ) < (4/3:ℚ)*ratio^(d+ws.sum) := by
  change ((ws.foldl rise (rise 1 d) : ℕ) : ℚ) < _
  by_cases hlarge : 5 ≤ d
  · have hp : ratio^5 ≤ ratio^d := pow_le_pow_right₀ (by norm_num) hlarge
    have hx := upperRise 1 d
    have hc : (rise 1 d : ℚ)+1 ≤ (4/3:ℚ)*ratio^d := by
      norm_num [ratio] at hp hx ⊢
      linarith
    rw [pow_add]
    calc
      _ < ratio^ws.sum*((rise 1 d : ℚ)+1) := upperWord _ _
      _ ≤ ratio^ws.sum*((4/3:ℚ)*ratio^d) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  · let t := d+ws.sum-6
    have split : ws.sum = t+(6-d) := by dsimp [t]; omega
    have weight : d+ws.sum = 6+t := by dsimp [t]; omega
    have small : unit^[6-d] (rise 1 d) = 14 := by
      interval_cases d <;> decide +kernel
    have h := wordIter ws (rise 1 d)
    rw [split, Function.iterate_add_apply, small] at h
    have hq : ((ws.foldl rise (rise 1 d) : ℕ) : ℚ) ≤ unit^[t] 14 := by exact_mod_cast h
    have hh := iterUpper 14 t
    rw [weight, pow_add]
    have hp : 0 < ratio^t := by positivity
    norm_num [ratio] at hh hp ⊢
    linarith

end A373097Path

namespace A373097Path

private abbrev r : ℚ := 3/2

def excess (j : ℕ) : ℚ := (rise 3 j : ℚ) / r^j - 3

theorem positiveExcess {j : ℕ} (hj : 1 ≤ j) : 0 < excess j := by
  have h0 : (3:ℚ)*r^j ≤ rise 3 j := Nat.le_ceil _
  have hne : (3:ℚ)*r^j ≠ rise 3 j := by
    intro he
    have heq : (3:ℚ)*3^j = rise 3 j * (2:ℚ)^j := by
      dsimp [r] at he
      rw [div_pow] at he
      field_simp at he
      linarith
    have heqn : 3*3^j = rise 3 j * 2^j := by exact_mod_cast heq
    have hdiv : 2 ∣ rise 3 j * 2^j :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j ≠ 0)) _
    rw [← heqn] at hdiv
    have odd : Odd ((3:ℕ)*3^j) := (by decide : Odd (3:ℕ)).mul ((by decide : Odd (3:ℕ)).pow)
    exact odd.not_two_dvd_nat hdiv
  unfold excess
  exact sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (lt_of_le_of_ne h0 hne))

private theorem excessBound (j : ℕ) : excess j < (2/3:ℚ)^j := by
  have hi : (rise 3 j : ℚ) < (3:ℚ)*r^j+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : (2/3:ℚ)^j = (r^j)⁻¹ := by
    rw [← inv_pow]; norm_num [r]
  rw [hpow, excess]
  have hp : 0 < r^j := by positivity
  apply (sub_lt_iff_lt_add).mpr
  apply (div_lt_iff₀ hp).mpr
  rw [add_mul, inv_mul_cancel₀ hp.ne']
  linarith

private lemma positiveLower (k : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → δ ≤ excess i := by
  induction k with
  | zero => exact ⟨1, by norm_num, by omega⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hi⟩ := ih
    exact ⟨min δ (excess (k+1)), lt_min hδ (positiveExcess (by omega)), by
      intro i hil hiu
      rcases Nat.eq_or_lt_of_le hiu with he | hl
      · rw [he]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hi i hil (by omega))⟩

theorem recordsUnbounded (k : ℕ) :
    ∃ j : ℕ, k < j ∧ ∀ t : ℕ, 1 ≤ t → t < j → excess j < excess t := by
  obtain ⟨δ, hδ, hfinite⟩ := positiveLower k
  obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2/3:ℚ)<1)
  have existsSmall : ∃ q : ℕ, 1 ≤ q ∧ excess q < δ := by
    refine ⟨v+1, by omega, (excessBound _).trans_le ?_⟩
    rw [pow_succ]
    have hp : 0 ≤ (2/3:ℚ)^v := by positivity
    linarith
  let j := Nat.find existsSmall
  have hj := Nat.find_spec existsSmall
  change 1 ≤ j ∧ excess j < δ at hj
  refine ⟨j, ?_, ?_⟩
  · by_contra! hk
    exact (not_le.mpr hj.2) (hfinite j hj.1 hk)
  · intro t ht hlt
    have hn := Nat.find_min existsSmall hlt
    exact hj.2.trans_le (le_of_not_gt (fun h => hn ⟨ht, h⟩))

theorem linearGrowth (j : ℕ) : (j:ℚ)+1 ≤ 3*r^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp : (1:ℚ) ≤ r^j := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    dsimp [r] at ih hp ⊢
    linarith

end A373097Path

namespace A373097Path

private theorem fixedWord {j d : ℕ} {ws : List ℕ} (hj : 4 ≤ j)
    (ha : Admissible (d::ws)) (hab : endpoint (d::ws) = rise 3 j)
    (hr : ∀ t : ℕ, 1 ≤ t → t < j → excess j < excess t) :
    d::ws = [2,j] := by
  obtain ⟨hd, hw⟩ := ha
  have hLo : ratio^(d+ws.sum) ≤ (rise 3 j : ℚ) := by
    have h := lowerWord 1 (d::ws)
    change 1*ratio^(d+ws.sum) ≤ (endpoint (d::ws) : ℚ) at h
    simpa [hab] using h
  have hHi := globalUpper d ws hd
  rw [hab] at hHi
  have htLo := lowerRise 3 j
  have htHi := upperRise 3 j
  have L : d+ws.sum = j+2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ ratio) (by omega : d+ws.sum≤j+1)
      rw [pow_succ] at hp
      norm_num [ratio] at hp hHi htLo
      linarith
    · have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ ratio) (by omega : j+3≤d+ws.sum)
      have hg := pow_le_pow_right₀ (by norm_num : 1 ≤ ratio) hj
      rw [pow_add] at hp
      norm_num [ratio] at hp hg hLo htHi
      linarith
  have hd2 : d=2 := by
    by_contra hne
    have h := alternativeFirst d ws (by omega) (by omega)
    rw [hab, L, pow_add] at h
    norm_num [ratio] at h htLo
    linarith
  subst d
  cases ws with
  | nil => simp at L; omega
  | cons t rest =>
    have ht : 1 ≤ t := hw t (by simp)
    have hsum : t + rest.sum = j := by simp only [List.sum_cons] at L; omega
    cases rest with
    | nil =>
      simp at hsum
      simp [hsum]
    | cons s tail =>
      have hs : 1 ≤ s := hw s (by simp)
      have htj : t < j := by simp at hsum; omega
      have hstrict := hr t ht htj
      unfold excess at hstrict
      have hdiv : (rise 3 j : ℚ)/ratio^j < (rise 3 t : ℚ)/ratio^t := by linarith
      have hmul := (div_lt_div_iff₀ (by positivity : 0<ratio^j) (by positivity : 0<ratio^t)).mp hdiv
      have hpEq : ratio^j = ratio^t * ratio^(s::tail).sum := by rw [← hsum, pow_add]
      rw [hpEq] at hmul
      have hcast : (rise 3 j : ℚ) < (rise 3 t : ℚ)*ratio^(s::tail).sum := by
        apply lt_of_mul_lt_mul_right (a := ratio^t) _ (by positivity)
        calc
          _ < (rise 3 t : ℚ)*(ratio^t*ratio^(s::tail).sum) := hmul
          _ = _ := by ring
      have hlow := lowerWord (rise 3 t) (s::tail)
      have hreach : (s::tail).foldl rise (rise 3 t) = rise 3 j := by
        change (s::tail).foldl rise (rise (rise 1 2) t) = rise 3 j at hab
        rw [show rise 1 2 = 3 by decide +kernel] at hab
        exact hab
      rw [hreach] at hlow
      exact False.elim (not_lt_of_ge hlow hcast)

theorem isolated_unbounded (B : ℕ) :
    ∃ N, B < N ∧ ∃! ws : List ℕ, Admissible ws ∧ endpoint ws = N := by
  obtain ⟨j, hj, hr⟩ := recordsUnbounded (B+4)
  have ht := lowerRise 3 j
  have h1 := linearGrowth j
  have hbig : (B:ℚ) < rise 3 j := by
    have hbj : (B:ℚ) < j := by exact_mod_cast (by omega : B < j)
    norm_num [ratio] at ht h1
    linarith
  refine ⟨rise 3 j, by exact_mod_cast hbig, [2,j], ⟨?_, ?_⟩, ?_⟩
  · simp [Admissible]; omega
  · change rise (rise 1 2) j = rise 3 j
    rw [show rise 1 2 = 3 by decide +kernel]
  · intro ws h
    cases ws with
    | nil =>
      have hgt : 1 < rise 3 j := by
        have hgtq : (1:ℚ) < rise 3 j := by
          have p : (1:ℚ) ≤ ratio^j := one_le_pow₀ (by norm_num)
          norm_num [ratio] at p ht
          linarith
        exact_mod_cast hgtq
      have heq : 1 = rise 3 j := h.2
      omega
    | cons d ws => exact fixedWord (by omega) h.1 h.2 hr

end A373097Path

namespace A373097Path

open OMA.S_oeis_a373097

private def cutoff (n j : ℕ) := n*2^j/3^j

private theorem smallCut {n j : ℕ} (hn : 0 < n) : cutoff n (j+1) < n := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero _)) hn

private theorem adjunction (m j n : ℕ) : rise m j ≤ n ↔ m ≤ cutoff n j := by
  unfold rise cutoff
  rw [Nat.ceil_le, Nat.le_div_iff_mul_le (by positivity), div_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private theorem rise_ge_start (m j : ℕ) : m ≤ rise m j := by
  have hh : (m : ℚ) ≤ (rise m j : ℚ) := calc
    (m : ℚ) ≤ m * (3/2 : ℚ)^j := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hh

private theorem fold_ge (xs : List ℕ) (m : ℕ) : m ≤ xs.foldl rise m := by
  induction xs generalizing m with
  | nil => rfl
  | cons j xs ih => exact (rise_ge_start m j).trans (ih _)

private theorem rise_ge_weight (m j : ℕ) (hm : 1 ≤ m) : j ≤ rise m j := by
  have hj : (j : ℚ) ≤ (3/2 : ℚ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rcases j with _ | j
      · norm_num
      rcases j with _ | j
      · norm_num
      rw [pow_succ]
      push_cast at ih ⊢
      linarith
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have he : (j : ℚ) ≤ (rise m j : ℚ) := calc
    (j : ℚ) ≤ (3/2 : ℚ)^j := hj
    _ ≤ m * (3/2 : ℚ)^j := le_mul_of_one_le_left (by positivity) hm'
    _ ≤ _ := Nat.le_ceil _
  exact_mod_cast he

private theorem adm_snoc (w : List ℕ) (j : ℕ) :
    Admissible (w ++ [j]) ↔ Admissible w ∧ 1 ≤ j ∧ (w = [] → 2 ≤ j) := by
  cases w with
  | nil => simp [Admissible]; omega
  | cons k ks =>
    simp [Admissible, List.mem_append, and_assoc]
    intro _
    constructor
    · intro h
      exact ⟨fun x hx => h x (Or.inl hx), h j (Or.inr rfl)⟩
    · rintro ⟨hk,hj⟩ x (hx | rfl)
      · exact hk x hx
      · exact hj

private theorem end_snoc (w : List ℕ) (j : ℕ) :
    endpoint (w ++ [j]) = rise (endpoint w) j := by simp [endpoint, List.foldl_append]

/-- Attaching the unit edge to an empty word retains the empty word. For
    positive endpoints this gives the single empty word exactly once. -/
private def attach (p : Σ _ : ℕ, List ℕ) : List ℕ :=
  if p.1 = 0 ∧ p.2 = [] then [] else p.2 ++ [p.1+1]

private theorem attach_inj : Function.Injective attach := by
  rintro ⟨j,w⟩ ⟨k,v⟩ he
  by_cases hw : j = 0 ∧ w = []
  · obtain ⟨rfl,rfl⟩ := hw
    by_cases hv : k = 0 ∧ v = []
    · obtain ⟨rfl,rfl⟩ := hv
      rfl
    · simpa [attach,hv] using he
  · by_cases hv : k = 0 ∧ v = []
    · obtain ⟨rfl,rfl⟩ := hv
      simpa [attach,hw] using he
    · have eq : w.concat (j+1) = v.concat (k+1) := by simpa [attach,hw,hv] using he
      obtain ⟨rfl, hjk⟩ := List.concat_inj.mp eq
      obtain rfl : j = k := by omega
      rfl

private def words (n : ℕ) : Finset (List ℕ) :=
  if hn : n = 0 then ∅ else if n = 1 then {[]} else
    ((Finset.range n).sigma (fun j => words (cutoff n (j+1)))).image attach
termination_by n
decreasing_by exact smallCut (Nat.pos_of_ne_zero hn)

private theorem card_words (n : ℕ) : (words n).card = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      rw [words, a]
      simp
    by_cases h1 : n = 1
    · subst n
      rw [words, a]
      simp
    rw [words, a]
    simp only [h0, h1, ↓reduceDIte, ↓reduceIte, Finset.card_image_of_injective _ attach_inj,
      Finset.card_sigma]
    exact Finset.sum_congr rfl (fun j _ => ih _ (smallCut (Nat.pos_of_ne_zero h0)))

private theorem mem_words (n : ℕ) (w : List ℕ) :
    w ∈ words n ↔ Admissible w ∧ endpoint w ≤ n := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      have : 1 ≤ endpoint w := fold_ge w 1
      rw [words]
      simp [show ¬ endpoint w ≤ 0 by omega]
    by_cases h1 : n = 1
    · subst n
      rw [words]
      cases w with
      | nil => simp [Admissible, endpoint]
      | cons j js =>
        simp only [Nat.one_ne_zero, ↓reduceDIte, if_true, Finset.mem_singleton,
          List.cons_ne_nil, false_iff, not_and]
        intro hj
        have hh := (rise_ge_weight 1 j (by decide)).trans (fold_ge js (rise 1 j))
        change 2 ≤ j ∧ _ at hj
        change ¬ js.foldl rise (rise 1 j) ≤ 1
        omega
    have hn : 2 ≤ n := by omega
    rw [words]
    simp only [h0,h1,↓reduceDIte,↓reduceIte,Finset.mem_image,Finset.mem_sigma,Finset.mem_range]
    constructor
    · rintro ⟨⟨j,v⟩, ⟨hj,hv⟩, rfl⟩
      have hmem := (ih _ (smallCut (by omega)) v).mp hv
      by_cases hspecial : j = 0 ∧ v = []
      · obtain ⟨rfl,rfl⟩ := hspecial
        simp [attach,Admissible,endpoint,show 1 ≤ n by omega]
      · simp only [attach,hspecial,↓reduceIte,end_snoc,adm_snoc]
        exact ⟨⟨hmem.1,by omega,fun hnil => by
          have : j ≠ 0 := fun hj0 => hspecial ⟨hj0,hnil⟩
          omega⟩,(adjunction _ _ _).mpr hmem.2⟩
    · rintro ⟨hw,he⟩
      rcases List.eq_nil_or_concat' w with rfl | ⟨v,j,rfl⟩
      · refine ⟨⟨0,[]⟩, ⟨by change 0 < n; omega,(ih _ (smallCut (by omega)) []).mpr ⟨trivial,?_⟩⟩,rfl⟩
        change 1 ≤ n * 2^1 / 3^1
        omega
      · obtain ⟨hv,hj,hjv⟩ := (adm_snoc v j).mp hw
        rw [end_snoc] at he
        have hjn := (rise_ge_weight _ j (fold_ge v 1)).trans he
        obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
        have hsp : ¬ (k=0 ∧ v=[]) := by
          rintro ⟨rfl,rfl⟩
          have := hjv rfl
          omega
        exact ⟨⟨k,v⟩, ⟨by change k < n; omega,(ih _ (smallCut (by omega)) v).mpr
          ⟨hv,(adjunction _ _ _).mp he⟩⟩,by simp [attach,hsp]⟩

theorem unit_jump_of_unique {N : ℕ} (hN : 1 ≤ N)
    (h : ∃! w : List ℕ, Admissible w ∧ endpoint w = N) : a N = a (N-1) + 1 := by
  obtain ⟨w, haw, unique⟩ := h
  have hw : w ∉ words (N-1) := by
    intro hm
    obtain ⟨_,he⟩ := (mem_words _ _).mp hm
    omega
  have eq : words N = insert w (words (N-1)) := by
    ext v
    rw [Finset.mem_insert,mem_words,mem_words]
    constructor
    · rintro ⟨ha,he⟩
      by_cases hv : endpoint v = N
      · exact Or.inl (unique v ⟨ha,hv⟩)
      · exact Or.inr ⟨ha,by omega⟩
    · rintro (rfl | ⟨ha,he⟩)
      · exact ⟨haw.1,haw.2.le⟩
      · exact ⟨ha,by omega⟩
  rw [← card_words N, ← card_words (N-1), eq, Finset.card_insert_of_notMem hw]

end A373097Path

namespace A373097

private def idx (n j : ℕ) := n * 2 ^ j / 3 ^ j

/-- The finite upper limit is the one in the OEIS source program. -/
def Recurrence (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n, 2 ≤ n →
    a n = ∑ j ∈ Finset.range n, a (idx n (j+1))

private lemma part {a : ℕ → ℕ} (h : Recurrence a) (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    (∑ j ∈ Finset.range k, a (idx n (j+1))) ≤ a n := by
  rw [h.2.2 n hn]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)

private lemma orderedUpTo {a : ℕ → ℕ} (h : Recurrence a) (N : ℕ) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → a i ≤ a j := by
  induction N with
  | zero =>
    intro i j hij hj
    have : i = j := by omega
    rw [this]
  | succ N ih =>
    have step : a N ≤ a (N+1) := by
      by_cases hn : 2 ≤ N
      · rw [h.2.2 N hn, h.2.2 (N+1) (by omega)]
        apply le_trans (Finset.sum_le_sum (g := fun j => a (idx (N+1) (j+1))) ?_)
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        · intro j hj
          apply ih
          · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega : N ≤ N+1))
          · have hi : idx (N+1) (j+1) < N+1 := by
              apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
              exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by omega)
            omega
      · interval_cases N
        · simp [h.1, h.2.1]
        · simpa [idx] using part h 2 1 (by decide) (by decide)
    intro i j hij hj
    by_cases small : j ≤ N
    · exact ih i j hij small
    · have he : j = N+1 := by omega
      subst j
      by_cases hil : i ≤ N
      · exact (ih i N hil le_rfl).trans step
      · have he : i = N+1 := by omega
        rw [he]

private lemma block {a : ℕ → ℕ} (h : Recurrence a) (u : ℕ) (hu : 0 < u) :
    8 * a (16*u) ≤ a (81*u) := by
  have h4 := part h (81*u) 4 (by omega) (by omega)
  have h3 := part h (54*u) 3 (by omega) (by omega)
  have h2 := part h (36*u) 2 (by omega) (by omega)
  have h1 := part h (24*u) 1 (by omega) (by omega)
  have atScale (n j b : ℕ) (he : n*2^j = b*3^j) : idx (n*u) j = b*u := by
    unfold idx
    rw [show n*u*2^j = (b*u)*3^j by
      calc n*u*2^j = (n*2^j)*u := by ring
           _ = (b*u)*3^j := by rw [he]; ring]
    simp
  norm_num [Finset.sum_range_succ,
    atScale 81 1 54 (by decide), atScale 81 2 36 (by decide),
    atScale 81 3 24 (by decide), atScale 81 4 16 (by decide),
    atScale 54 1 36 (by decide), atScale 54 2 24 (by decide),
    atScale 54 3 16 (by decide), atScale 36 1 24 (by decide),
    atScale 36 2 16 (by decide), atScale 24 1 16 (by decide)] at h4 h3 h2 h1
  omega

private lemma scale_six {a : ℕ → ℕ} (h : Recurrence a) (m : ℕ) (hm : 81 ≤ m) :
    8 * a m ≤ a (6*m) := by
  let u := (m+15)/16
  have h1 : m ≤ 16*u := by dsimp [u]; omega
  have h2 : 81*u ≤ 6*m := by dsimp [u]; omega
  calc
    8 * a m ≤ 8 * a (16*u) := Nat.mul_le_mul_left _ (orderedUpTo h _ _ _ h1 le_rfl)
    _ ≤ a (81*u) := block h _ (by dsimp [u]; omega)
    _ ≤ a (6*m) := orderedUpTo h _ _ _ h2 le_rfl

private lemma growth {a : ℕ → ℕ} (h : Recurrence a) (k : ℕ) :
    8^k ≤ a (81*6^k) := by
  induction k with
  | zero =>
    have h1 := orderedUpTo h 81 1 81 (by decide) le_rfl
    simpa [h.2.1] using h1
  | succ k ih =>
    have hp : 0 < (6:ℕ)^k := by positivity
    have hs := scale_six h (81*6^k) (by omega)
    rw [show 81*6^(k+1) = 6*(81*6^k) by ring]
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 8 ih).trans hs

private lemma exponential (k : ℕ) : (k+3)*6^k ≤ 3*8^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      (k+1+3)*6^(k+1) = ((k+1+3)*6)*6^k := by ring
      _ ≤ (8*(k+3))*6^k := Nat.mul_le_mul_right _ (by omega)
      _ = 8*((k+3)*6^k) := by ring
      _ ≤ 8*(3*8^k) := Nat.mul_le_mul_left _ ih
      _ = 3*8^(k+1) := by ring

theorem differences_unbounded (a : ℕ → ℕ) (h : Recurrence a) (B : ℕ) :
    ∃ n, B < a (n+1) - a n := by
  by_contra! hu
  have lin (n : ℕ) : a n ≤ B*n := by
    induction n with
    | zero => simp [h.1]
    | succ n ih =>
      have hh := hu n
      rw [Nat.mul_succ]
      omega
  let k := 243*B+1
  have he := (growth h k).trans (lin (81*6^k))
  have h1 := (exponential k).trans (Nat.mul_le_mul_left 3 he)
  have h2 : (k+3)*6^k ≤ (243*B)*6^k := calc
    (k+3)*6^k ≤ 3*(B*(81*6^k)) := h1
    _ = (243*B)*6^k := by ring
  have := Nat.le_of_mul_le_mul_right h2 (by positivity)
  dsimp [k] at this
  omega

end A373097

namespace A373097

open OMA.S_oeis_a373097

theorem exact_recurrence : Recurrence a := by
  refine ⟨?_, ?_, ?_⟩
  · simp [a]
  · simp [a]
  · intro n hn
    rw [a]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, dif_neg, if_neg] <;> rfl

/-- The unboundedness conjunct of Clark Kimberling's A373097 conjecture. -/
theorem exact_unbounded (B : ℕ) : ∃ n, a n + B < a (n+1) := by
  obtain ⟨n, hn⟩ := differences_unbounded a exact_recurrence B
  exact ⟨n, by omega⟩

end A373097

theorem OMA.solution : type_of% @OMA.S_oeis_a373097.main := by
  constructor
  · intro B
    obtain ⟨N, hN, hu⟩ := A373097Path.isolated_unbounded B
    have h := A373097Path.unit_jump_of_unique (by omega : 1 ≤ N) hu
    refine ⟨N-1, by omega, ?_⟩
    rwa [show N-1+1 = N by omega]
  · exact A373097.exact_unbounded
