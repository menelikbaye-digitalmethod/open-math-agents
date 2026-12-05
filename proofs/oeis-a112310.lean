import OMAStatements.S_oeis_a112310
import Mathlib

/-!
Proof of Adamson's group-sum conjecture for A112310. The lazy representations with largest index k
are listed by the block recursion `Gs (k+2) = (Gs k ++ Gs (k+1)).map (insert (k+2))`; their sums
run through the consecutive integers F(k+1) - 1, ..., F(k+2) - 2, every lazy representation occurs
in some block, so the lazy representation exists and is unique, and the block sums of the numbers
of terms satisfy T(k+2) = T(k) + T(k+1) + F(k+2), the recurrence of the convolution A023610.
-/

namespace OMA.P_oeis_a112310

open Finset OMA.S_oeis_a112310

/-- The sum of the Fibonacci numbers with indices in s. -/
def fsum (s : Finset ℕ) : ℕ := ∑ i ∈ s, Nat.fib i

/-- Lazy sets of indices, unbounded form. -/
def IsLazy (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, 2 ≤ i) ∧ ∀ i, 2 ≤ i → i ∉ s → i + 1 ∉ s → ∀ j ∈ s, j < i

/-- Block k: the lazy sets with largest index k (block 1 is the empty set), in increasing order
of their sums. -/
def Gs : ℕ → List (Finset ℕ)
  | 0 => []
  | 1 => [∅]
  | (k+2) => (Gs k ++ Gs (k+1)).map (insert (k+2))

theorem Gs_inv : ∀ k, ∀ s ∈ Gs k, (∀ j ∈ s, 2 ≤ j ∧ j ≤ k) ∧ (2 ≤ k → k ∈ s)
  | 0, s, h => by simp [Gs] at h
  | 1, s, h => by
      simp [Gs] at h; subst h; simp
  | (k+2), s, h => by
      simp only [Gs, List.mem_map, List.mem_append] at h
      obtain ⟨t, ht, rfl⟩ := h
      have h1 : ∀ j ∈ t, 2 ≤ j ∧ j ≤ k + 1 := by
        rcases ht with ht | ht
        · intro j hj; have := (Gs_inv k t ht).1 j hj; omega
        · exact (Gs_inv (k+1) t ht).1
      refine ⟨?_, fun _ => mem_insert_self _ _⟩
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · omega
      · have := h1 j hj; omega

theorem Gs_lazy : ∀ k, ∀ s ∈ Gs k, IsLazy s
  | 0, s, h => by simp [Gs] at h
  | 1, s, h => by
      simp [Gs] at h; subst h; exact ⟨by simp, by simp⟩
  | (k+2), s, h => by
      simp only [Gs, List.mem_map, List.mem_append] at h
      obtain ⟨t, ht, rfl⟩ := h
      have hinv : ∀ j ∈ t, 2 ≤ j ∧ j ≤ k + 1 := by
        rcases ht with ht | ht
        · intro j hj; have := (Gs_inv k t ht).1 j hj; omega
        · exact (Gs_inv (k+1) t ht).1
      have hlz : IsLazy t := by
        rcases ht with ht | ht
        · exact Gs_lazy k t ht
        · exact Gs_lazy (k+1) t ht
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · omega
        · exact (hinv i hi).1
      · intro i hi2 hi hi1 j hj
        have hne : i ≠ k + 2 := fun e => hi (e ▸ mem_insert_self _ _)
        have hne1 : i + 1 ≠ k + 2 := fun e => hi1 (e ▸ mem_insert_self _ _)
        have hit : i ∉ t := fun e => hi (mem_insert_of_mem e)
        have hit1 : i + 1 ∉ t := fun e => hi1 (mem_insert_of_mem e)
        by_cases hik : k + 2 < i
        · rcases mem_insert.1 hj with rfl | hj
          · exact hik
          · have := hinv j hj; omega
        · exfalso
          have hik' : i ≤ k := by omega
          rcases ht with ht | ht
          · have := hlz.2 i hi2 hit hit1 k ((Gs_inv k t ht).2 (by omega)); omega
          · have := hlz.2 i hi2 hit hit1 (k+1) ((Gs_inv (k+1) t ht).2 (by omega)); omega

theorem range_arith (A B : ℕ) (hB : 0 < B) :
    List.map (fun x => A + B + x) (List.range' (B - 1) A ++ List.range' (A + B - 1) B)
      = List.range' (B + (A + B) - 1) (A + B) := by
  have e : A + B - 1 = (B - 1) + A := by omega
  rw [e, List.range'_append_1, List.map_add_range']
  congr 1; omega

theorem Gs_sums : ∀ k, (Gs k).map fsum = List.range' (Nat.fib (k+1) - 1) (Nat.fib k)
  | 0 => by simp [Gs]
  | 1 => by simp [Gs, fsum]
  | (k+2) => by
      have h0 := Gs_sums k
      have h1 := Gs_sums (k+1)
      have key : (Gs k ++ Gs (k+1)).map (fun s => fsum (insert (k+2) s))
          = (Gs k ++ Gs (k+1)).map (fun s => Nat.fib (k+2) + fsum s) := by
        apply List.map_congr_left
        intro t ht
        apply sum_insert
        intro hmem
        rcases List.mem_append.1 ht with ht | ht
        · have := (Gs_inv k t ht).1 _ hmem; omega
        · have := (Gs_inv (k+1) t ht).1 _ hmem; omega
      have key2 : (Gs k ++ Gs (k+1)).map (fun s => Nat.fib (k+2) + fsum s)
          = ((Gs k ++ Gs (k+1)).map fsum).map (fun x => Nat.fib (k+2) + x) := by
        rw [List.map_map]; rfl
      rw [Gs, List.map_map]
      show List.map (fun s => fsum (insert (k+2) s)) _ = _
      rw [key, key2, List.map_append, h0, h1]
      have hB : 0 < Nat.fib (k+1) := Nat.fib_pos.2 (show 0 < k + 1 by omega)
      have e2 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
      have e3 : Nat.fib (k+2+1) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two
      rw [e3, e2]
      exact range_arith _ _ hB

theorem lazy_mem (s : Finset ℕ) : IsLazy s → ∃ k, s ∈ Gs k := by
  induction s using Finset.induction_on_max with
  | empty => intro _; exact ⟨1, by simp [Gs]⟩
  | insert a s hlt ih =>
    intro hl
    have hs : IsLazy s := by
      refine ⟨fun i hi => hl.1 i (mem_insert_of_mem hi), ?_⟩
      intro i hi2 hi hi1 j hj
      by_contra hji
      have hja := hlt j hj
      have hia : i ∉ insert a s := by
        simp only [mem_insert, hi, or_false]; omega
      have hi1a : i + 1 ∉ insert a s := by
        simp only [mem_insert, hi1, or_false]; intro e
        have : j = i := by omega
        exact hi (this ▸ hj)
      have := hl.2 i hi2 hia hi1a a (mem_insert_self _ _); omega
    obtain ⟨k, hk⟩ := ih hs
    have hinv := Gs_inv k s hk
    have hk0 : k ≠ 0 := by rintro rfl; simp [Gs] at hk
    have ha2 := hl.1 a (mem_insert_self _ _)
    have hak : k < a := by
      by_cases h2 : 2 ≤ k
      · exact hlt k (hinv.2 h2)
      · omega
    have hak2 : a ≤ k + 2 := by
      by_contra hc
      have h1 : k + 1 ∉ insert a s := by
        simp only [mem_insert, not_or]
        refine ⟨by omega, fun h => ?_⟩
        have := (hinv.1 _ h).2; omega
      have h2 : k + 1 + 1 ∉ insert a s := by
        simp only [mem_insert, not_or]
        refine ⟨by omega, fun h => ?_⟩
        have := (hinv.1 _ h).2; omega
      have := hl.2 (k+1) (by omega) h1 h2 a (mem_insert_self _ _); omega
    rcases (by omega : a = k + 1 ∨ a = k + 2) with rfl | rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      refine ⟨m + 2, ?_⟩
      simp only [Gs, List.mem_map, List.mem_append]
      exact ⟨s, Or.inr hk, rfl⟩
    · refine ⟨k + 2, ?_⟩
      simp only [Gs, List.mem_map, List.mem_append]
      exact ⟨s, Or.inl hk, rfl⟩

theorem Gs_range {k : ℕ} {s : Finset ℕ} (h : s ∈ Gs k) :
    Nat.fib (k+1) - 1 ≤ fsum s ∧ fsum s < Nat.fib (k+1) - 1 + Nat.fib k := by
  have : fsum s ∈ (Gs k).map fsum := List.mem_map_of_mem h
  rw [Gs_sums] at this
  simpa [List.mem_range'_1] using this

theorem Gs_uniq {k k' : ℕ} {s t : Finset ℕ} (hs : s ∈ Gs k) (ht : t ∈ Gs k')
    (h : fsum s = fsum t) : s = t := by
  have hk : k = k' := by
    by_contra hne
    have r1 := Gs_range hs
    have r2 := Gs_range ht
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.fib_mono (show k + 2 ≤ k' + 1 by omega)
      have := Nat.fib_add_two (n := k)
      have := Nat.fib_pos.2 (show 0 < k + 1 by omega)
      omega
    · have := Nat.fib_mono (show k' + 2 ≤ k + 1 by omega)
      have := Nat.fib_add_two (n := k')
      have := Nat.fib_pos.2 (show 0 < k' + 1 by omega)
      omega
  subst hk
  have hnd : ((Gs k).map fsum).Nodup := by
    rw [Gs_sums]; exact List.nodup_range' ..
  exact List.inj_on_of_nodup_map hnd hs ht h

theorem a_eq {k : ℕ} {s : Finset ℕ} (hs : s ∈ Gs k) : a (fsum s) = s.card := by
  have hl := Gs_lazy k s hs
  have key : lazyReps (fsum s) = {s} := by
    ext t
    simp only [lazyReps, mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hsub, hsum, hlz⟩
      have htl : IsLazy t := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have := hsub hi
          simp only [idx, mem_filter, mem_Icc] at this
          omega
        · intro i hi2 hi hi1 j hj
          by_cases hidx : i ∈ idx (fsum s)
          · exact hlz i hidx hi hi1 j hj
          · by_contra hji
            apply hidx
            have hj' := hsub hj
            simp only [idx, mem_filter, mem_Icc] at hj' ⊢
            exact ⟨⟨hi2, by omega⟩, le_trans (Nat.fib_mono (by omega)) hj'.2⟩
      obtain ⟨k', hk'⟩ := lazy_mem t htl
      exact Gs_uniq hk' hs hsum
    · intro hts
      subst hts
      refine ⟨?_, rfl, fun i hi' hi hi1 j hj => hl.2 i ?_ hi hi1 j hj⟩
      · intro j hj
        have h1 : Nat.fib j ≤ fsum t :=
          single_le_sum (f := Nat.fib) (fun _ _ => Nat.zero_le _) hj
        simp only [idx, mem_filter, mem_Icc]
        exact ⟨⟨hl.1 j hj, le_trans (Nat.le_fib_add_one j) (by omega)⟩, h1⟩
      · simp only [idx, mem_filter, mem_Icc] at hi'
        exact hi'.1.1
  rw [a, key, sum_singleton]

theorem sum_range' (f : ℕ → ℕ) (c m : ℕ) :
    ∑ i ∈ range m, f (c + i) = ((List.range' c m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, List.range'_concat, ih]; simp

/-- The sum of the numbers of terms over block k. -/
def T (k : ℕ) : ℕ := ((Gs k).map card).sum

theorem group_sum (k : ℕ) :
    ∑ i ∈ range (Nat.fib k), a (Nat.fib (k + 1) - 1 + i) = T k := by
  rw [sum_range', ← Gs_sums, List.map_map, T]
  congr 1
  apply List.map_congr_left
  intro s hs
  exact a_eq hs

theorem Gs_length : ∀ k, (Gs k).length = Nat.fib k
  | 0 => rfl
  | 1 => rfl
  | (k+2) => by
      rw [Gs, List.length_map, List.length_append, Gs_length k, Gs_length (k+1), Nat.fib_add_two]

theorem T_rec (k : ℕ) : T (k+2) = T k + T (k+1) + Nat.fib (k+2) := by
  have key : (Gs k ++ Gs (k+1)).map (fun s => card (insert (k+2) s))
      = (Gs k ++ Gs (k+1)).map (fun s => card s + 1) := by
    apply List.map_congr_left
    intro t ht
    apply card_insert_of_notMem
    intro hmem
    rcases List.mem_append.1 ht with ht | ht
    · have := (Gs_inv k t ht).1 _ hmem; omega
    · have := (Gs_inv (k+1) t ht).1 _ hmem; omega
  unfold T
  rw [Gs, List.map_map]
  show (List.map (fun s => card (insert (k+2) s)) _).sum = _
  rw [key, List.sum_map_add, List.map_append, List.sum_append]
  simp only [List.map_const', List.sum_replicate, List.length_append, Gs_length, smul_eq_mul,
    mul_one]
  rw [Nat.fib_add_two]

theorem c_rec (n : ℕ) : A023610 (n+2) = A023610 (n+1) + A023610 n + Nat.fib (n+4) := by
  unfold A023610
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ' (n := n)]
  have e : ∀ p : ℕ × ℕ, Nat.fib (p.1 + 1) * Nat.fib (p.2 + 1 + 1 + 2)
      = Nat.fib (p.1 + 1) * Nat.fib (p.2 + 2) + Nat.fib (p.1 + 1) * Nat.fib (p.2 + 1 + 2) := by
    intro p
    rw [show p.2 + 1 + 1 + 2 = (p.2 + 2) + 2 from rfl, Nat.fib_add_two]
    ring
  simp only [e, sum_add_distrib]
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 2 + 1) := Nat.fib_add_two
  have h2 : Nat.fib (0 + 2) = 1 := rfl
  have h3 : Nat.fib (0 + 1 + 2) = 2 := rfl
  rw [h4, h2, h3]
  ring

theorem T_eq : ∀ k, T (k+2) = A023610 k
  | 0 => by decide
  | 1 => by decide
  | (k+2) => by
      rw [T_rec, T_eq k, T_eq (k+1), c_rec]; ring

end OMA.P_oeis_a112310

theorem OMA.solution : type_of% @OMA.S_oeis_a112310.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [OMA.P_oeis_a112310.group_sum]
  exact OMA.P_oeis_a112310.T_eq m
