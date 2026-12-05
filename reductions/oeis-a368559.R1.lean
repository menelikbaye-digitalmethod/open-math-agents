import OMAStatements.S_oeis_a368559

/-! Reduce the permutation question to recurrence of absolute differences
whose digits are all equal. Positivity and injectivity are unconditional.
For a fixed positive m, arbitrarily late eligible rounds force m to occur:
otherwise these rounds select distinct smaller positive integers forever.
Conversely, a permutation hits arbitrarily large repdigits of each digit.

The first two digits have a common approach via runs of consecutive
pandigital integers and the jump across a decimal carry. For digits 3–9
we allow any positive length of the repeated digit in the difference.
Credit: @cellwithdeath. -/
namespace OMA.R_oeis_a368559_R1
open OMA.S_oeis_a368559

private theorem le_pack (ds : List ℕ) (t : ℕ) : t ≤ ds.foldr (fun d n => d + 10 * n) t := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons]; omega

private theorem digits_pack (ds : List ℕ) (t : ℕ) (ht : 0 < t)
    (hds : ∀ d ∈ ds, d < 10) : Nat.digits 10 (ds.foldr (fun d n => d + 10 * n) t) = ds ++ Nat.digits 10 t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hpos := le_pack ds t
    rw [List.foldr_cons, Nat.digits_add 10 (by decide) d (ds.foldr (fun d n => d + 10 * n) t) (hds d (by simp)) (Or.inr (by omega))]
    rw [ih (fun e he => hds e (by simp [he]))]; rfl

private theorem le_listMax {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem accepts_complete (l : List ℕ) {k : ℕ} (h : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) k) : (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k := by
  intro d hd
  exact List.mem_toFinset.mpr (h d (Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd)))

theorem next_legal (l : List ℕ) : 0 < next l ∧ next l ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l (next l) := by
  let t := l.foldr max 0 + 1
  let w := (List.range 10).foldr (fun d n => d + 10 * n) t
  have hw : l.foldr max 0 < w := by have := le_pack (List.range 10) t; dsimp [t,w] at *; omega
  have hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) w := by
    intro d hd
    change d ∈ Nat.digits 10 ((List.range 10).foldr (fun d n => d + 10 * n) t)
    rw [digits_pack _ _ (by dsimp [t]; omega) (fun _ h => List.mem_range.mp h)]
    exact List.mem_append_left _ (List.mem_range.mpr hd)
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k})
    ⟨w, by omega, fun hl => (Nat.not_lt_of_ge (le_listMax hl)) hw, accepts_complete l hc⟩

theorem next_le_candidate {l : List ℕ} {m : ℕ} (hp : 0 < m) (hu : m ∉ l)
    (ha : (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l m) : next l ≤ m :=
  Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k}) ⟨hp, hu, ha⟩

theorem terms_nodup (j : ℕ) : (terms j).Nodup := by
  induction j with
  | zero => decide
  | succ j ih => exact List.nodup_cons.mpr ⟨(next_legal _).2.1, ih⟩

theorem terms_len (j : ℕ) : (terms j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

theorem small_while_missing {m : ℕ} (hm : 2 < m) (hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) m)
    (j : ℕ) (hu : m ∉ terms j) : ∀ x ∈ terms j, x < m := by
  induction j with
  | zero => intro x hx; simp [terms] at hx; omega
  | succ j ih =>
    change m ∉ next (terms j) :: terms j at hu
    have ht : m ∉ terms j := fun h => hu (List.mem_cons_of_mem _ h)
    intro x hx
    change x ∈ next (terms j) :: terms j at hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      have hle := next_le_candidate (by omega : 0 < m) ht (accepts_complete _ hc)
      have hne : next (terms j) ≠ m := fun e => hu (e ▸ List.mem_cons_self)
      omega
    · exact ih ht x h

theorem complete_in_prefix {m : ℕ} (hm : 2 < m) (hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) m) : m ∈ terms (m - 2) := by
  by_contra hu
  have hs : (terms (m - 2)).toFinset ⊆ (Finset.range m).erase 0 := by
    intro x hx
    have hmem := List.mem_toFinset.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (small_while_missing hm hc _ hu x hmem)⟩
    suffices h : ∀ j, ∀ y ∈ terms j, 0 < y by have := h _ _ hmem; omega
    intro j; induction j with
    | zero => intro y hy; simp [terms] at hy; omega
    | succ j ih => intro y hy; rcases List.mem_cons.mp hy with e | h
                   · exact e ▸ (next_legal _).1
                   · exact ih y h
  have hh := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (terms_nodup _), terms_len,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < m)), Finset.card_range] at hh
  omega

theorem term_mono {i j : ℕ} (h : i ≤ j) : ∀ {x : ℕ}, x ∈ terms i → x ∈ terms j := by
  induction h with
  | refl => exact id
  | step h ih => exact fun hx => List.mem_cons_of_mem _ (ih hx)

theorem next_injective : Function.Injective (fun j => next (terms j)) := by
  have no_repeat {i j : ℕ} (h : i < j) : next (terms i) ≠ next (terms j) := by
    intro e
    have hi : next (terms i) ∈ terms (i + 1) := List.mem_cons_self
    exact (next_legal _).2.1 (e ▸ term_mono h hi)
  intro i j e
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (no_repeat hij e)
  · rfl
  · exact False.elim (no_repeat hji e.symm)

theorem next_eventually_large (m : ℕ) : ∃ J, ∀ j, J ≤ j → m ≤ next (terms j) := by
  induction m with
  | zero => exact ⟨0, fun j _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨J,hJ⟩ := ih
    by_cases hit : ∃ i, next (terms i) = m
    · obtain ⟨i,hi⟩ := hit
      refine ⟨max J (i+1), fun j hj => ?_⟩
      have hj' : J ≤ j := le_trans (le_max_left _ _) hj
      have hij : i + 1 ≤ j := le_trans (le_max_right _ _) hj
      have hne : next (terms j) ≠ m := fun e => (by omega : j ≠ i) (next_injective (e.trans hi.symm))
      have := hJ j hj'; omega
    · refine ⟨J,fun j hj => ?_⟩
      have hne : next (terms j) ≠ m := fun e => hit ⟨_,e⟩
      have := hJ j hj; omega

theorem a_later (j : ℕ) : a (j + 3) = next (terms j) := by
  simp [a, show j + 3 - 2 = j + 1 by omega, terms]

theorem index_of_mem {m j : ℕ} (hm : m ∈ terms j) : ∃ i, 1 ≤ i ∧ a i = m := by
  induction j with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  | succ j ih =>
    rcases List.mem_cons.mp hm with e | h
    · exact ⟨j+3, by omega, (a_later j).trans e.symm⟩
    · exact ih h

theorem respond_cofinally {m : ℕ} (hm : 0 < m)
    (he : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) (terms j) m) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨N,hN⟩ := next_eventually_large (m+1)
  obtain ⟨j,hj,ha⟩ := he N
  apply index_of_mem (j := j)
  by_contra h
  have := next_le_candidate hm h ha
  have := hN j hj
  omega

theorem prefix_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have pref (j : ℕ) : next (terms j) ≠ 1 ∧ next (terms j) ≠ 2 := by
    constructor <;> intro e
    · exact (next_legal _).2.1 (e ▸ term_mono (Nat.zero_le j) (by decide : 1 ∈ terms 0))
    · exact (next_legal _).2.1 (e ▸ term_mono (Nat.zero_le j) (by decide : 2 ∈ terms 0))
  intro x hx y hy e
  change 1 ≤ x at hx; change 1 ≤ y at hy
  have one : a 1 = 1 := rfl
  have two : a 2 = 2 := rfl
  rcases x with _ | _ | _ | i <;> rcases y with _ | _ | _ | j <;>
    simp_all only [a_later] <;> first | omega | exact (next_injective e) ▸ rfl

theorem covered_by_digit {m d : ℕ} (hm : 0 < m) (hd : d ∈ Nat.digits 10 m)
    (hr : (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d)) : ∃ i, 1 ≤ i ∧ a i = m := by
  apply respond_cofinally hm
  intro N
  obtain ⟨j, hj, he⟩ := hr N
  refine ⟨j, hj, fun e h => ?_⟩
  exact List.mem_toFinset.mpr ((he e (List.mem_toFinset.mp h)).symm ▸ hd)

private theorem large_repdigit (d : ℕ) (hd : 0 < d) (hb : d < 10) (T : ℕ) :
    ∃ m, T < m ∧ ∀ e ∈ Nat.digits 10 m, e = d := by
  induction T with
  | zero => exact ⟨d, hd, by simp [Nat.digits_of_lt 10 d (by omega) hb]⟩
  | succ T ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨d + 10*m, by omega, ?_⟩
    rw [Nat.digits_add 10 (by decide) d m hb (Or.inl (by omega))]
    intro e h
    exact (List.mem_cons.mp h).elim id (he e)

private theorem pos_has_digit {m : ℕ} (hm : 0 < m) :
    ∃ d, 0 < d ∧ d < 10 ∧ d ∈ Nat.digits 10 m := by
  by_contra! h
  have hz : ∀ e ∈ Nat.digits 10 m, e = 0 := by
    intro e he
    have hb := Nat.digits_lt_base (by decide : 1 < 10) he
    by_contra hne
    exact h e (by omega) hb he
  have aux (l : List ℕ) (H : ∀ e ∈ l, e = 0) : Nat.ofDigits 10 l = 0 := by
    induction l with
    | nil => rfl
    | cons z zs ih => rw [Nat.ofDigits_cons, H z (by simp), ih (fun e he => H e (by simp [he]))]
  have := aux _ hz
  rw [Nat.ofDigits_digits] at this
  omega

theorem permutation_iff_digit_returns :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ d : ℕ, 0 < d → d < 10 → (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d) := by
  constructor
  · rintro ⟨_, _, onto⟩ d hd hb N
    obtain ⟨m, hm, he⟩ := large_repdigit d hd hb ((terms N).foldr max 0 + 2)
    have hu : m ∉ terms N := fun h => (by omega : ¬m ≤ (terms N).foldr max 0) (le_listMax h)
    obtain ⟨i, hi, hai⟩ := onto (show m ∈ {x : ℕ | 1 ≤ x} by change 1 ≤ m; omega)
    change 1 ≤ i at hi
    rcases i with _ | _ | _ | j
    · omega
    · change 1 = m at hai; omega
    · change 2 = m at hai; omega
    rw [a_later] at hai
    have hN : N ≤ j := by
      by_contra! hj
      have hmem : next (terms j) ∈ terms (j+1) := List.mem_cons_self
      exact hu (hai ▸ term_mono hj hmem)
    refine ⟨j, hN, fun e he' => ?_⟩
    have hh := (next_legal (terms j)).2.2 (List.mem_toFinset.mpr he')
    rw [hai] at hh
    exact he _ (List.mem_toFinset.mp hh)
  · intro h
    refine ⟨?_, prefix_injective, ?_⟩
    · intro i hi
      change 1 ≤ i at hi; change 1 ≤ a i
      rcases i with _ | _ | _ | j
      · omega
      · decide
      · decide
      · rw [a_later]; exact (next_legal _).1
    · intro m hm
      change 1 ≤ m at hm
      obtain ⟨d, hd, hb, he⟩ := pos_has_digit hm
      exact covered_by_digit hm he (h d hd hb)

/-- The two digits accessible at the end of consecutive decimal runs. -/
def H1 : Prop := (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = 1) ∧ (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = 2)

/-- Arbitrarily late single-digit-type differences for the other seven digits. -/
def H2 : Prop := ∀ d : ℕ, 3 ≤ d → d < 10 → (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368559.main := by
  intro h₁ h₂
  apply permutation_iff_digit_returns.mpr
  intro d hd hb
  by_cases h : d = 1
  · exact h ▸ h₁.1
  by_cases h' : d = 2
  · exact h' ▸ h₁.2
  exact h₂ d (by omega) hb

end OMA.R_oeis_a368559_R1
