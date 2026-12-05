import OMAStatements.S_oeis_a297789

import Mathlib

namespace InitialPermutable

open Finset

/-- Length `2*n+1`, so the resulting count at `n` is OEIS index `n+1`. -/
abbrev Word (n : ℕ) := Fin (2*n+1) → Fin 2

def bit {n : ℕ} (w : Word n) (i : ℕ) : ℕ :=
  if h : i < 2*n+1 then (w ⟨i,h⟩).val else 0

def prefixSum {n : ℕ} (w : Word n) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, bit w i

def balanced {n : ℕ} (w : Word n) : Prop :=
  ∀ k ≤ n, prefixSum w (k+1) + prefixSum w k = prefixSum w (2*k+1)

def pairs {n : ℕ} (w : Word n) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → bit w (2*k-1) + bit w (2*k) = bit w (k-1) + bit w k

private theorem prefix_succ {n : ℕ} (w : Word n) (k : ℕ) :
    prefixSum w (k+1) = prefixSum w k + bit w k := sum_range_succ _ _

theorem balanced_iff_pairs {n : ℕ} (w : Word n) : balanced w ↔ pairs w := by
  constructor
  · intro hb k hk hn
    have hprev := hb (k-1) (by omega)
    have hnow := hb k hn
    rw [show k-1+1=k by omega, show 2*(k-1)+1=2*k-1 by omega] at hprev
    rw [prefix_succ w k, prefix_succ w (2*k)] at hnow
    have hs := prefix_succ w (k-1)
    have ht := prefix_succ w (2*k-1)
    rw [show k-1+1=k by omega] at hs
    rw [show 2*k-1+1=2*k by omega] at ht
    omega
  · intro hp k
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnow := hp (k+1) (by omega) hk
      rw [show 2*(k+1)-1=2*k+1 by omega, show (k+1)-1=k by omega] at hnow
      rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega, prefix_succ w ((2*k+1)+1),
        prefix_succ w (2*k+1), prefix_succ w (k+1)]
      rw [show 2*k+1+1=2*(k+1) by omega]
      have hsum := prefix_succ w k
      omega

abbrev Valid (n : ℕ) := {w : Word n // bit w 0 = 1 ∧ pairs w}

noncomputable def count (n : ℕ) : ℕ := Nat.card (Valid n)

theorem bit_bound {n : ℕ} (w : Word n) (i : ℕ) : bit w i ≤ 1 := by
  unfold bit
  split
  · have := (w ⟨i, by assumption⟩).isLt
    omega
  · omega

theorem ext_of_bits {n : ℕ} {v w : Word n}
    (h : ∀ i < 2*n+1, bit v i = bit w i) : v = w := by
  funext i
  apply Fin.ext
  simpa [bit, i.isLt] using h i.val i.isLt

theorem pairs_determine_word {n : ℕ} {v w : Valid n}
    (h : ∀ k, 1 ≤ k → k ≤ n → bit v.val (2*k-1) = bit w.val (2*k-1)) : v = w := by
  apply Subtype.ext
  apply ext_of_bits
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih
  ·
    intro hi
    by_cases heq : i = 0
    · subst i
      exact v.property.1.trans w.property.1.symm
    by_cases hodd : i%2 = 1
    · have hi' : i = 2*(i/2+1)-1 := by omega
      conv_lhs => rw [hi']
      conv_rhs => rw [hi']
      exact h (i/2+1) (by omega) (by omega)
    · let k := i/2
      have hk : i = 2*k := by omega
      have hk0 : 1 ≤ k := by omega
      have hk1 : k ≤ n := by omega
      have hv := v.property.2 k hk0 hk1
      have hw := w.property.2 k hk0 hk1
      rw [h k hk0 hk1, ih k (by omega) (by omega), ih (k-1) (by omega) (by omega)] at hv
      rw [hk]
      omega

theorem constant_if_first_equal {n : ℕ} (w : Valid n)
    (he : bit w.val 0 = bit w.val 1) : ∀ i < 2*n+1, bit w.val i = 1 := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih
  ·
    intro hi
    rcases i with _ | _ | i
    · exact w.property.1
    · exact he.symm.trans w.property.1
    · let k := (i+3)/2
      have hk : 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      have hp := w.property.2 k hk hkn
      rw [ih k (by omega) (by omega), ih (k-1) (by omega) (by omega)] at hp
      have ha := bit_bound w.val (2*k-1)
      have hb := bit_bound w.val (2*k)
      have hindex : i+2 = 2*k-1 ∨ i+2 = 2*k := by omega
      rcases hindex with hindex | hindex <;> rw [hindex] <;> omega

theorem dyadic_parents_equal {n : ℕ} (w : Valid n) (j : ℕ) (hj : 2^j ≤ 2*n) :
    bit w.val (2^j-1) = bit w.val (2^j) ↔ bit w.val 0 = bit w.val 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2^j := pow_pos (by decide) _
    have hle : 2^j ≤ n := by rw [pow_succ] at hj; omega
    have eq := w.property.2 (2^j) hpos hle
    rw [pow_succ, mul_comm (2^j) 2, ← ih (by omega)]
    have h1 := bit_bound w.val (2 * 2^j - 1)
    have h2 := bit_bound w.val (2 * 2^j)
    have h3 := bit_bound w.val (2^j - 1)
    have h4 := bit_bound w.val (2^j)
    omega

/-- A pair with prescribed sum is determined by its first bit. -/
abbrev admissibleFirst (s : ℕ) (b : Fin 2) : Prop := b.val ≤ s ∧ s ≤ b.val+1

/-- First bits at consecutive stages and at the stage whose parents meet
at the boundary of those two pairs. -/
abbrev Triple (s t : Fin 3) :=
  {x : Fin 2 × Fin 2 × Fin 2 //
    admissibleFirst s.val x.1 ∧ admissibleFirst t.val x.2.1 ∧
    admissibleFirst (s.val - x.1.val + x.2.1.val) x.2.2}

theorem triple_card (s t : Fin 3) : Fintype.card (Triple s t) ≤ 6 := by
  fin_cases s <;> fin_cases t <;> decide +kernel


end InitialPermutable

namespace InitialPermutable

open Finset

noncomputable section

instance validFintype (n : ℕ) : Fintype (Valid n) := Fintype.ofFinite _

def first {n : ℕ} (w : Valid n) (k : ℕ) : Fin 2 :=
  ⟨bit w.val (2*k-1), by have := bit_bound w.val (2*k-1); omega⟩

def parents {n : ℕ} (w : Valid n) (k : ℕ) : Fin 3 :=
  ⟨bit w.val (k-1) + bit w.val k, by
    have := bit_bound w.val (k-1)
    have := bit_bound w.val k
    omega⟩

theorem first_admissible {n : ℕ} (w : Valid n) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    admissibleFirst (parents w k).val (first w k) := by
  have hs := w.property.2 k hk hkn
  have hb := bit_bound w.val (2*k)
  unfold admissibleFirst first parents
  dsimp
  omega

def restrictWord {m n : ℕ} (hm : m ≤ n) (w : Word n) : Word m :=
  fun i => w ⟨i.val, by have := i.isLt; omega⟩

theorem bit_restrictWord {m n : ℕ} (hm : m ≤ n) (w : Word n) {i : ℕ}
    (hi : i < 2*m+1) : bit (restrictWord hm w) i = bit w i := by
  have hi' : i < 2*n+1 := by omega
  simp [bit, hi, hi', restrictWord]

def restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) : Valid m := by
  refine ⟨restrictWord hm w.val, ?_, ?_⟩
  · rw [bit_restrictWord hm w.val (by omega)]
    exact w.property.1
  · intro k hk hkm
    rw [bit_restrictWord hm w.val (show 2*k-1 < 2*m+1 by omega),
      bit_restrictWord hm w.val (show 2*k < 2*m+1 by omega),
      bit_restrictWord hm w.val (show k-1 < 2*m+1 by omega),
      bit_restrictWord hm w.val (show k < 2*m+1 by omega)]
    exact w.property.2 k hk (by omega)

theorem parents_restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) (k : ℕ)
    (hk : k ≤ 2*m) : parents (restrict hm w) k = parents w k := by
  apply Fin.ext
  unfold parents restrict
  dsimp
  rw [bit_restrictWord hm w.val (show k-1 < 2*m+1 by omega),
    bit_restrictWord hm w.val (show k < 2*m+1 by omega)]

theorem first_restrict {m n : ℕ} (hm : m ≤ n) (w : Valid n) (k : ℕ)
    (hk : k ≤ m) : first (restrict hm w) k = first w k := by
  apply Fin.ext
  exact bit_restrictWord hm w.val (show 2*k-1 < 2*m+1 by omega)

theorem count_le_two_pow (n : ℕ) : Fintype.card (Valid n) ≤ 2^n := by
  let f : Valid n → (Fin n → Fin 2) := fun w i => first w (i.val+1)
  have hf : Function.Injective f := by
    intro v w he
    apply pairs_determine_word
    intro k hk hkn
    have hh := congrFun he ⟨k-1, by omega⟩
    change first v (k-1+1) = first w (k-1+1) at hh
    rw [show k-1+1=k by omega] at hh
    exact congrArg Fin.val hh
  simpa using Fintype.card_le_of_injective f hf

def firstStage {t : ℕ} (i : Fin t) : ℕ := 2*t+2*i.val+1
def lastStage (t : ℕ) (i : Fin t) : ℕ := 2*firstStage i+1

def tripleFromWord {n k : ℕ} (w : Valid n) (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) :
    Triple (parents w k) (parents w (k+1)) := by
  refine ⟨(first w k, first w (k+1), first w (2*k+1)), ?_, ?_, ?_⟩
  · exact first_admissible w hk (by omega)
  · exact first_admissible w (by omega) (by omega)
  · have hp := first_admissible w (show 1 ≤ 2*k+1 by omega) hn
    have hpar : (parents w (2*k+1)).val =
        (parents w k).val - (first w k).val + (first w (k+1)).val := by
      have hs := w.property.2 k hk (by omega)
      unfold parents first
      dsimp
      rw [show 2*(k+1)-1=2*k+1 by omega]
      omega
    rwa [hpar] at hp

end
end InitialPermutable

namespace InitialPermutable

noncomputable section

def appendPair {n : ℕ} (w : Word n) (b c : Fin 2) : Word (n+1) :=
  fun i => if h : i.val < 2*n+1 then w ⟨i.val,h⟩ else if i.val = 2*n+1 then b else c

theorem bit_append_old {n : ℕ} (w : Word n) (b c : Fin 2) {i : ℕ}
    (h : i < 2*n+1) : bit (appendPair w b c) i = bit w i := by
  simp [bit, appendPair, h, show i < 2*(n+1)+1 by omega]

theorem bit_append_first {n : ℕ} (w : Word n) (b c : Fin 2) :
    bit (appendPair w b c) (2*n+1) = b.val := by
  simp [bit, appendPair, show 2*n+1 < 2*(n+1)+1 by omega]

theorem bit_append_second {n : ℕ} (w : Word n) (b c : Fin 2) :
    bit (appendPair w b c) (2*n+2) = c.val := by
  simp [bit, appendPair, show 2*n+2 < 2*(n+1)+1 by omega,
    show ¬ 2*n+2 < 2*n+1 by omega]

abbrev Choice {n : ℕ} (w : Valid n) := {b : Fin 2 // admissibleFirst (parents w (n+1)).val b}

def prependChoice {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) : Valid (n+1) := by
  let c : Fin 2 := ⟨(parents w (n+1)).val - b.val.val, by
    have := b.property.2
    omega⟩
  refine ⟨appendPair w.val b.val c, ?_, ?_⟩
  · rw [bit_append_old w.val _ _ (by omega)]
    exact w.property.1
  · intro k hk hkn
    by_cases h : k ≤ n
    · rw [bit_append_old w.val _ _ (show 2*k-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show 2*k < 2*n+1 by omega),
        bit_append_old w.val _ _ (show k-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show k < 2*n+1 by omega)]
      exact w.property.2 k hk h
    · have hk' : k = n+1 := by omega
      subst k
      rw [show 2*(n+1)-1=2*n+1 by omega, show 2*(n+1)=2*n+2 by omega,
        bit_append_first, bit_append_second,
        bit_append_old w.val _ _ (show n+1-1 < 2*n+1 by omega),
        bit_append_old w.val _ _ (show n+1 < 2*n+1 by omega)]
      have hs := b.property.1
      change b.val.val + ((parents w (n+1)).val-b.val.val) = (parents w (n+1)).val
      exact Nat.add_sub_of_le hs

theorem restrict_prepend {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) :
    restrict (Nat.le_succ n) (prependChoice hn w b) = w := by
  apply Subtype.ext
  apply ext_of_bits
  intro i hi
  change bit (restrictWord (Nat.le_succ n) (prependChoice hn w b).val) i = bit w.val i
  rw [bit_restrictWord (Nat.le_succ n) _ hi]
  exact bit_append_old w.val _ _ hi

theorem first_prepend {n : ℕ} (hn : 1 ≤ n) (w : Valid n) (b : Choice w) :
    first (prependChoice hn w b) (n+1) = b.val := by
  apply Fin.ext
  change bit (prependChoice hn w b).val (2*(n+1)-1) = _
  rw [show 2*(n+1)-1=2*n+1 by omega]
  exact bit_append_first _ _ _

def extension_equiv {n : ℕ} (hn : 1 ≤ n) : Valid (n+1) ≃ (Σ w : Valid n, Choice w) := by
  let f (w : Valid (n+1)) : Σ u : Valid n, Choice u := by
    refine ⟨restrict (Nat.le_succ n) w, ⟨first w (n+1), ?_⟩⟩
    rw [parents_restrict (Nat.le_succ n) w (n+1) (by omega)]
    exact first_admissible w (by omega) le_rfl
  let g (x : Σ w : Valid n, Choice w) : Valid (n+1) := prependChoice hn x.1 x.2
  refine ⟨f,g,?_,?_⟩
  · intro w
    apply pairs_determine_word
    intro k hk hkn
    by_cases h : k ≤ n
    · have hh : first (g (f w)) k = first w k := by
        rw [← first_restrict (Nat.le_succ n) (g (f w)) k h]
        change first (restrict (Nat.le_succ n) (prependChoice hn (f w).1 (f w).2)) k = _
        rw [restrict_prepend]
        exact first_restrict (Nat.le_succ n) w k h
      exact congrArg Fin.val hh
    · have he : k = n+1 := by omega
      subst k
      exact congrArg Fin.val (first_prepend hn (f w).1 (f w).2)
  · rintro ⟨w,b⟩
    apply Sigma.ext (restrict_prepend hn w b)
    have hp (x : Fin 2) : admissibleFirst
        (parents (restrict (Nat.le_succ n) (prependChoice hn w b)) (n+1)).val x ↔
        admissibleFirst (parents w (n+1)).val x := by rw [restrict_prepend]
    exact (Subtype.heq_iff_coe_eq hp).mpr (first_prepend hn w b)

end
end InitialPermutable

namespace InitialPermutable

open Filter
open scoped Topology

noncomputable def ratios (b : ℕ → ℕ) (n : ℕ) : ℝ := (b (n+1) : ℝ) / (b n : ℝ)

/-- A subsequential ratio of two and a strict growth gap along multiples
of eight are incompatible with convergence of the ratios. -/
theorem no_ratio_limit_of_growth_gap (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hsub : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Tendsto (ratios b ∘ f) atTop (𝓝 2))
    (hbound : ∀ t, b (8*t) ≤ 192^t) :
    ¬ ∃ L : ℝ, Tendsto (ratios b) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  obtain ⟨f,hf,hf'⟩ := hsub
  have he : L = 2 := tendsto_nhds_unique (hL.comp hf) hf'
  subst L
  let q : ℝ := 199/100
  have hq0 : 0 ≤ q := by norm_num [q]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hL).1 q (by norm_num [q]))
  have hstep (n : ℕ) (hn : N ≤ n) : q * (b n : ℝ) ≤ (b (n+1) : ℝ) := by
    have hn' : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hpos n
    exact (lt_div_iff₀ hn').mp (hN n hn) |>.le
  have hiter (d : ℕ) : q^d ≤ (b (8*N+d) : ℝ) := by
    induction d with
    | zero =>
      rw [pow_zero]
      have hp : 1 ≤ b (8*N+0) := by have := hpos (8*N+0); omega
      exact_mod_cast hp
    | succ d ih =>
      rw [pow_succ, mul_comm (q^d) q]
      exact (mul_le_mul_of_nonneg_left ih hq0).trans (hstep (8*N+d) (by omega))
  have hq : (1 : ℝ) < q^8/192 := by norm_num [q]
  have hcontra (t : ℕ) : (q^8/192)^t ≤ (192 : ℝ)^N := by
    have hb : (b (8*(N+t)) : ℝ) ≤ (192 : ℝ)^(N+t) := by
      exact_mod_cast hbound (N+t)
    rw [mul_add, pow_add] at hb
    have hi := (hiter (8*t)).trans hb
    rw [pow_mul] at hi
    rw [div_pow]
    exact (div_le_iff₀ (by positivity)).mpr hi
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨t,ht'⟩ := eventually_atTop.mp (ht.eventually_gt_atTop ((192 : ℝ)^N))
  exact (not_lt_of_ge (hcontra t)) (ht' t le_rfl)


end InitialPermutable

namespace InitialPermutable

open Finset

noncomputable section

def unusedStage {t : ℕ} (i : Fin t) (j : Fin 3) : ℕ :=
  4*t + 4*i.val + 1 + (if j.val = 2 then 3 else j.val)

private theorem stage_cover {t k : ℕ} (hkt : k ≤ 8*t) :
    k ≤ 2*t ∨
    (∃ i : Fin t, k = firstStage i ∨ k = firstStage i + 1 ∨ k = lastStage t i) ∨
    ∃ i : Fin t, ∃ j : Fin 3, k = unusedStage i j := by
  by_cases hsmall : k ≤ 2*t
  · exact Or.inl hsmall
  right
  by_cases hmiddle : k ≤ 4*t
  · left
    let d := k-(2*t+1)
    let i : Fin t := ⟨d/2, by dsimp [d]; omega⟩
    refine ⟨i, ?_⟩
    unfold firstStage
    dsimp [i,d]
    omega
  · let d := k-(4*t+1)
    let i : Fin t := ⟨d/4, by dsimp [d]; omega⟩
    by_cases hr : d%4 = 2
    · left
      refine ⟨i, Or.inr (Or.inr ?_)⟩
      unfold lastStage firstStage
      dsimp [i,d] at *
      omega
    · right
      let j : Fin 3 := ⟨if d%4=3 then 2 else d%4, by split <;> omega⟩
      refine ⟨i,j,?_⟩
      unfold unusedStage
      dsimp [i,j]
      split_ifs <;> omega

def early (t : ℕ) : Valid (8*t) → Valid (2*t) := restrict (by omega)

abbrev Fiber {t : ℕ} (u : Valid (2*t)) := {w : Valid (8*t) // early t w = u}

abbrev Codes {t : ℕ} (u : Valid (2*t)) :=
  (Fin t → Fin 3 → Fin 2) × (∀ i : Fin t, Triple (parents u (firstStage i))
    (parents u (firstStage i+1)))

def pack {t : ℕ} {u : Valid (2*t)} (w : Fiber u) : Codes u := by
  refine ⟨fun i j => first w.val (unusedStage i j), fun i => ?_⟩
  let k := firstStage i
  have hk : 1 ≤ k := by unfold k firstStage; omega
  have ht : 2*k+1 ≤ 8*t := by
    have := i.isLt
    unfold k firstStage
    omega
  have hp : parents u k = parents w.val k := by
    have h := parents_restrict (m := 2*t) (by omega) w.val k (by
      have := i.isLt
      unfold k firstStage
      omega)
    change parents (early t w.val) k = parents w.val k at h
    rwa [w.property] at h
  have hq : parents u (k+1) = parents w.val (k+1) := by
    have h := parents_restrict (m := 2*t) (by omega) w.val (k+1) (by
      have := i.isLt
      unfold k firstStage
      omega)
    change parents (early t w.val) (k+1) = parents w.val (k+1) at h
    rwa [w.property] at h
  refine ⟨(first w.val k, first w.val (k+1), first w.val (2*k+1)), ?_⟩
  change admissibleFirst (parents u k).val _ ∧ admissibleFirst (parents u (k+1)).val _ ∧ _
  rw [hp,hq]
  exact (tripleFromWord w.val hk ht).property

theorem pack_injective {t : ℕ} (u : Valid (2*t)) : Function.Injective (@pack t u) := by
  intro v w he
  apply Subtype.ext
  apply pairs_determine_word
  intro k hk hkt
  have hv : early t v.val = early t w.val := v.property.trans w.property.symm
  rcases stage_cover hkt with h | ⟨i,rfl | rfl | rfl⟩ | ⟨i,j,rfl⟩
  · have hf := congrArg (fun x => first x k) hv
    change first (restrict (m := 2*t) _ v.val) k = first (restrict (m := 2*t) _ w.val) k at hf
    rw [first_restrict _ _ _ h, first_restrict _ _ _ h] at hf
    exact congrArg Fin.val hf
  · exact congrArg (fun d : Codes u => (d.2 i).val.1.val) he
  · exact congrArg (fun d : Codes u => (d.2 i).val.2.1.val) he
  · exact congrArg (fun d : Codes u => (d.2 i).val.2.2.val) he
  · exact congrArg (fun d : Codes u => (d.1 i j).val) he

theorem upper_bound (t : ℕ) : count (8*t) ≤ 192^t := by
  classical
  have hf (u : Valid (2*t)) : Fintype.card (Fiber u) ≤ (2^3 * 6)^t := by
    calc
      _ ≤ Fintype.card (Codes u) :=
        Fintype.card_le_of_injective _ (pack_injective u)
      _ = (2^3)^t * ∏ i : Fin t,
          Fintype.card (Triple (parents u (firstStage i)) (parents u (firstStage i+1))) := by
        simp only [Codes, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ]
      _ ≤ (2^3)^t * ∏ i : Fin t, 6 := by
        gcongr
        exact triple_card _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (early t))
  rw [Fintype.card_sigma] at he
  rw [count, Nat.card_eq_fintype_card, ← he]
  calc
    _ ≤ ∑ u : Valid (2*t), (2^3*6)^t := Finset.sum_le_sum fun u _ => hf u
    _ ≤ 2^(2*t) * (2^3*6)^t := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact Nat.mul_le_mul_right _ (count_le_two_pow (2*t))
    _ = _ := by rw [pow_mul, ← mul_pow]; norm_num


end
end InitialPermutable

namespace InitialPermutable

open Finset Filter
open scoped Topology

noncomputable section

def constantWord (n : ℕ) : Valid n := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simp [bit]
  · intro k hk hn
    simp [bit, show 2*k-1 < 2*n+1 by omega, show 2*k < 2*n+1 by omega,
      show k-1 < 2*n+1 by omega, show k < 2*n+1 by omega]

theorem count_pos (n : ℕ) : 0 < count n := by
  rw [count, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨constantWord n⟩

theorem count_one_lower : 2 ≤ count 1 := by
  let f (b : Fin 2) : Valid 1 := by
    refine ⟨fun i => if i.val = 1 then b else 1, ?_, ?_⟩
    · simp [bit]
    · intro k hk hn
      have he : k=1 := by omega
      subst k
      simp [bit, Nat.add_comm]
  rw [count, Nat.card_eq_fintype_card, ← Fintype.card_fin 2]
  apply Fintype.card_le_of_injective f
  intro a b h
  have he := congrArg (fun w : Valid 1 => w.val ⟨1,by decide⟩) h
  exact he

private theorem admissible_card (s : Fin 3) :
    Fintype.card {b : Fin 2 // admissibleFirst s.val b} = if s.val=1 then 2 else 1 := by
  fin_cases s <;> decide +kernel

theorem extension_count {n : ℕ} (hn : 1 ≤ n) :
    count (n+1) = ∑ w : Valid n, if (parents w (n+1)).val=1 then 2 else 1 := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_congr (extension_equiv hn),
    Fintype.card_sigma]
  exact sum_congr rfl fun w _ => admissible_card (parents w (n+1))

private theorem count_mono_from_one {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    count n ≤ count m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply ih.trans
    have hs : (∑ _w : Valid m, 1) = count m := by
      simp [count, Nat.card_eq_fintype_card]
    rw [extension_count (hn.trans hm), ← hs]
    exact Finset.sum_le_sum fun w _ => by split <;> decide

private theorem constant_characterization {n : ℕ} (hn : 1 ≤ n) (w : Valid n) :
    bit w.val 0 = bit w.val 1 ↔ w = constantWord n := by
  constructor
  · intro he
    apply Subtype.ext
    apply ext_of_bits
    intro i hi
    rw [constant_if_first_equal w he i hi]
    simp [constantWord, bit, hi]
  · rintro rfl
    simp [constantWord, bit, show 1 < 2*n+1 by omega]

theorem dyadic_double (j : ℕ) :
    count (2^(j+1)) + 1 = 2 * count (2^(j+1)-1) := by
  let n := 2^(j+1)-1
  have hp : 2 ≤ 2^(j+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^j := pow_pos (by decide) _
    omega
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : n+1 = 2^(j+1) := by unfold n; omega
  have hc (w : Valid n) :
      (parents w (n+1)).val ≠ 1 ↔ w = constantWord n := by
    classical
    rw [← constant_characterization hn]
    have h := dyadic_parents_equal w (j+1) (by unfold n; omega)
    rw [← hn'] at h
    have hb1 := bit_bound w.val (n+1-1)
    have hb2 := bit_bound w.val (n+1)
    change bit w.val (n+1-1) + bit w.val (n+1) ≠ 1 ↔ _
    omega
  classical
  rw [← hn', extension_count hn, count, Nat.card_eq_fintype_card]
  have h (w : Valid n) : (if (parents w (n+1)).val=1 then 2 else 1) +
      (if w = constantWord n then 1 else 0) = 2 := by
    by_cases he : w = constantWord n
    · have hp : (parents w (n+1)).val ≠ 1 := (hc w).mpr he
      simp only [hp, ite_false]
      simp [he]
    · have h1 : (parents w (n+1)).val = 1 := by by_contra h'; exact he ((hc w).mp h')
      simp [he,h1]
  have hs : (∑ w : Valid n, if w = constantWord n then 1 else 0) = 1 := by simp
  calc
    _ = ∑ w : Valid n, ((if (parents w (n+1)).val=1 then 2 else 1) +
          (if w = constantWord n then 1 else 0)) := by rw [sum_add_distrib, hs]
    _ = ∑ _w : Valid n, 2 := sum_congr rfl fun w _ => h w
    _ = _ := by simp [sum_const, mul_comm]

private theorem dyadic_count_unbounded (j : ℕ) : j+2 ≤ count (2^(j+1)-1) := by
  induction j with
  | zero => exact count_one_lower
  | succ j ih =>
    change (j+1)+2 ≤ count (2^(j+2)-1)
    have hd := dyadic_double j
    have hpos : 0 < (2:ℕ)^(j+1) := pow_pos (by decide) _
    have hmono := count_mono_from_one (n := 2^(j+1)) (m := 2^(j+2)-1)
      (by omega) (by rw [show j+2 = (j+1)+1 by omega, pow_succ]; omega)
    omega

theorem dyadic_subsequence : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    Tendsto (ratios count ∘ f) atTop (𝓝 2) := by
  let f (j : ℕ) := 2^(j+1)-1
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    have hg : Tendsto (fun j : ℕ => 2^(j+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hg.eventually_ge_atTop (N+1)] with j hj
    unfold f
    omega
  have hc : Tendsto (fun j => (count (f j) : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    obtain ⟨M,hM⟩ := exists_nat_ge N
    filter_upwards [eventually_ge_atTop M] with j hj
    have hcast : (M : ℝ) ≤ (count (f j) : ℝ) := by
      exact_mod_cast (hj.trans ((Nat.le_add_right j 2).trans (dyadic_count_unbounded j)))
    exact hM.trans hcast
  have hi := tendsto_inv_atTop_zero.comp hc
  have he (j : ℕ) : (ratios count ∘ f) j = 2 - (count (f j) : ℝ)⁻¹ := by
    have hj : f j + 1 = 2^(j+1) := by unfold f; have := pow_pos (show 0<(2:ℕ) by decide) (j+1); omega
    have hnat : count (f j+1)+1 = 2*count (f j) := by rw [hj]; exact dyadic_double j
    have hreal : (count (f j+1) : ℝ)+1 = 2*(count (f j) : ℝ) := by exact_mod_cast hnat
    have hp : (0:ℝ) < (count (f j) : ℝ) := by exact_mod_cast count_pos (f j)
    simp only [Function.comp_apply, ratios]
    field_simp
    linarith
  refine ⟨f,hf,?_⟩
  have heq : ratios count ∘ f = fun j => 2 - (count (f j) : ℝ)⁻¹ := funext he
  rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hi :
    Tendsto (fun j => (2:ℝ) - (count (f j) : ℝ)⁻¹) atTop (𝓝 (2-0)))


end
end InitialPermutable

namespace InitialPermutable

open Filter
open scoped Topology

/-- The OEIS count at index `n+1` using the original odd-prefix condition.
Fixing the first bit to one chooses one representative modulo complement. -/
noncomputable def originalCount (n : ℕ) : ℕ :=
  Nat.card {w : Word n // bit w 0 = 1 ∧ balanced w}

theorem original_eq (n : ℕ) : originalCount n = count n := by
  unfold originalCount count
  apply Nat.card_congr
  refine ⟨fun w => ⟨w.val, w.property.1, (balanced_iff_pairs w.val).mp w.property.2⟩,
    fun w => ⟨w.val, w.property.1, (balanced_iff_pairs w.val).mpr w.property.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The ratios conjectured to converge in OEIS A297789 have no real limit. -/
theorem conjecture_false :
    ¬ ∃ L : ℝ, Tendsto (ratios originalCount) atTop (𝓝 L) := by
  have he : originalCount = count := funext original_eq
  rw [he]
  exact no_ratio_limit_of_growth_gap count count_pos dyadic_subsequence upper_bound


end InitialPermutable

namespace InitialPermutable

noncomputable section

end


end InitialPermutable

namespace InitialPermutable

end InitialPermutable

open Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a297789.main) := by
  intro h
  obtain ⟨L, _, hL⟩ := h
  exact InitialPermutable.conjecture_false ⟨L,hL⟩
