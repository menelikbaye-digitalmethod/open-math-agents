import OMAReductions.R_oeis_a393029_R1
import Mathlib

namespace A393029H1

open OMA.S_oeis_a393029

/-- All lists of pairs `(s, x)` with `lo < s ≤ B`, `1 < x < hi`, bases strictly increasing,
exponents strictly decreasing, and `∑ s ^ x = n`. -/
def gen (B : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, n, _, _ => if n = 0 then [[]] else []
  | f + 1, n, lo, hi =>
    (if n = 0 then [[]] else []) ++
      (List.range' (lo + 1) (B - lo)).flatMap fun s =>
        if s * s ≤ n then
          (List.range' 2 (hi - 2)).flatMap fun x =>
            if s ^ x ≤ n then (gen B f (n - s ^ x) s x).map ((s, x) :: ·) else []
        else []

theorem nil_mem_gen (B f lo hi : ℕ) : [] ∈ gen B f 0 lo hi := by
  cases f <;> simp [gen]

theorem complete (B : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (f n lo hi : ℕ),
      L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
      (∀ a ∈ L, lo < a.1 ∧ a.1 ≤ B ∧ 1 < a.2 ∧ a.2 < hi) →
      (L.map (fun a => a.1 ^ a.2)).sum = n →
      L.length ≤ f → L ∈ gen B f n lo hi := by
  intro L
  induction L with
  | nil =>
    intro f n lo hi _ _ hs _
    simp at hs
    subst hs
    exact nil_mem_gen B f lo hi
  | cons a t ih =>
    intro f n lo hi hpw hb hs hf
    obtain ⟨s, x⟩ := a
    rw [List.pairwise_cons] at hpw
    obtain ⟨hhead, htail⟩ := hpw
    have ha := hb (s, x) (by simp)
    simp only at ha
    obtain ⟨hlo, hB, hx1, hxhi⟩ := ha
    simp only [List.map_cons, List.sum_cons] at hs
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
      have hpow : s ^ x ≤ n := by omega
      have hss : s * s ≤ n := by
        calc s * s = s ^ 2 := by ring
          _ ≤ s ^ x := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ n := hpow
      have hrec : t ∈ gen B f (n - s ^ x) s x := by
        apply ih
        · exact htail
        · intro b hbt
          have h1 := hhead b hbt
          have h2 := hb b (by simp [hbt])
          simp only at h1
          omega
        · omega
        · exact hf
      simp only [gen, List.mem_append, List.mem_flatMap, List.mem_range'_1]
      right
      refine ⟨s, ⟨by omega, by omega⟩, ?_⟩
      rw [if_pos hss, List.mem_flatMap]
      refine ⟨x, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [if_pos hpow]
      exact List.mem_map.mpr ⟨t, hrec, rfl⟩

theorem gen1446 : gen 38 400 1446 1 12 = [[(2, 7), (4, 5), (5, 3), (13, 2)]] := by
  decide +kernel

theorem gen1445 : gen 38 400 1445 1 12 = [[(3, 5), (5, 4), (6, 3), (19, 2)]] := by
  decide +kernel

theorem mem_le_sum : ∀ (L : List (ℕ × ℕ)) (a : ℕ × ℕ), a ∈ L →
    a.1 ^ a.2 ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  intro L
  induction L with
  | nil => intro a ha; simp at ha
  | cons b t ih =>
    intro a ha
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih a h; omega

theorem len_le_sum : ∀ (L : List (ℕ × ℕ)), (∀ a ∈ L, 2 ≤ a.1 ∧ 2 ≤ a.2) →
    4 * L.length ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons b t ih =>
    intro hb
    have h1 := hb b (by simp)
    have h2 := ih (fun a ha => hb a (by simp [ha]))
    have h4 : 4 ≤ b.1 ^ b.2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ b.1 ^ 2 := Nat.pow_le_pow_left h1.1 2
        _ ≤ b.1 ^ b.2 := Nat.pow_le_pow_right (by omega) h1.2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem in_gen (M : List (ℕ × ℕ)) (n lo : ℕ)
    (hpw : M.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (hb : ∀ a ∈ M, lo < a.1 ∧ 1 < a.2) (hlo : 1 ≤ lo)
    (hs : (M.map (fun a => a.1 ^ a.2)).sum = n) (hn : n ≤ 1446) :
    M ∈ gen 38 400 n lo 12 := by
  apply complete 38 M 400 n lo 12 hpw
  · intro a ha
    obtain ⟨h1, h2⟩ := hb a ha
    have hle := mem_le_sum M a ha
    refine ⟨h1, ?_, h2, ?_⟩
    · by_contra hc
      have : 39 ^ 2 ≤ a.1 ^ a.2 :=
        calc 39 ^ 2 ≤ a.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ a.1 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · by_contra hc
      have : 2 ^ 12 ≤ a.1 ^ a.2 :=
        calc 2 ^ 12 ≤ 2 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ a.1 ^ a.2 := Nat.pow_le_pow_left (by omega) _
      omega
  · exact hs
  · have := len_le_sum M (fun a ha => by have := hb a ha; omega)
    omega

theorem sol : ways 1446 = 2 := by
  have hset : {L : List (ℕ × ℕ) | Rep 1446 L} =
      {[(1, 6), (3, 5), (5, 4), (6, 3), (19, 2)], [(2, 7), (4, 5), (5, 3), (13, 2)]} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hne, hpw, hpos, hsum, h1, h2⟩
      cases L with
      | nil => exact absurd rfl hne
      | cons a t =>
        obtain ⟨s, x⟩ := a
        have hsx := hpos (s, x) (by simp)
        simp only at hsx
        by_cases hs1 : s = 1
        · subst hs1
          rw [List.pairwise_cons] at hpw
          obtain ⟨hhead, htail⟩ := hpw
          simp only [List.map_cons, List.sum_cons, one_pow] at hsum
          have ht : t ∈ gen 38 400 1445 1 12 := by
            apply in_gen t 1445 1 htail
            · intro b hbt
              have := hhead b hbt
              have := hpos b (by simp [hbt])
              simp only at *
              omega
            · omega
            · omega
            · omega
          rw [gen1445, List.mem_singleton] at ht
          subst ht
          have hx := h2 x (3, 5) [(5, 4), (6, 3), (19, 2)] rfl
          simp only at hx
          subst hx
          left
          rfl
        · have hm := in_gen ((s, x) :: t) 1446 1 hpw
            (fun b hb => by
              have hb2 := hpos b hb
              refine ⟨?_, hb2.2⟩
              rcases List.mem_cons.mp hb with h | h
              · subst h; simp only; omega
              · have := (List.pairwise_cons.mp hpw).1 b h
                simp only at this
                omega) le_rfl hsum le_rfl
          rw [gen1446, List.mem_singleton] at hm
          right
          exact hm
    · rintro (rfl | rfl)
      · refine ⟨by simp, by decide, by decide, by decide, ?_, ?_⟩
        · intro x hx
          simp at hx
        · intro x b M hx
          simp only [List.cons.injEq, Prod.mk.injEq] at hx
          obtain ⟨⟨-, rfl⟩, rfl, -⟩ := hx
          rfl
      · refine ⟨by simp, by decide, by decide, by decide, ?_, ?_⟩
        · intro x hx
          simp at hx
        · intro x b M hx
          simp at hx
  rw [ways, hset, Set.ncard_pair (by decide)]

end A393029H1

theorem OMA.solution : OMA.R_oeis_a393029_R1.H1 := by
  exact A393029H1.sol
