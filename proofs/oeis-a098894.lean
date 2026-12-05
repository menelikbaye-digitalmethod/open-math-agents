import OMAStatements.S_oeis_a098894
import Mathlib

namespace OMA.X
open OMA.S_oeis_a098894

def rsub (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false, true, true] else [true]

lemma sub_cons (b : Bool) (w : List Bool) :
    substitute (b :: w) = (if b then [true, true, false] else [true]) ++ substitute w := by
  simp [substitute]

lemma sub_append (a b : List Bool) : substitute (a ++ b) = substitute a ++ substitute b := by
  simp [substitute]

lemma rsub_cons (b : Bool) (w : List Bool) :
    rsub (b :: w) = (if b then [false, true, true] else [true]) ++ rsub w := by
  simp [rsub]

lemma sub_11 (p : List Bool) : substitute p ++ [true, true] = [true, true] ++ rsub p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [sub_cons, rsub_cons, List.append_assoc, ih]
    cases b <;> simp

lemma rev_sub (p : List Bool) : (substitute p).reverse = rsub p.reverse := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [sub_cons, List.reverse_append, ih, List.reverse_cons]
    have : rsub (p.reverse ++ [b]) = rsub p.reverse ++ rsub [b] := by simp [rsub]
    rw [this]
    cases b <;> simp [rsub]

lemma rsub_inj : ∀ p q : List Bool, rsub p = rsub q → p = q
  | [], [], _ => rfl
  | [], b :: q, h => by cases b <;> simp [rsub] at h
  | b :: p, [], h => by cases b <;> simp [rsub] at h
  | b :: p, c :: q, h => by
    rw [rsub_cons, rsub_cons] at h
    cases b <;> cases c <;> simp at h <;> simp [rsub_inj p q h]

lemma pal_iff (p : List Bool) :
    (substitute p ++ [true, true]).reverse = substitute p ++ [true, true] ↔ p.reverse = p := by
  rw [List.reverse_append, rev_sub, sub_11]
  constructor
  · intro h
    exact rsub_inj _ _ (by simpa using h)
  · intro h; rw [h]; rfl

lemma len_sub (w : List Bool) : (substitute w).length = w.length + 2 * w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [sub_cons]; cases b <;> simp [ih, List.count_cons] <;> omega

lemma count_sub (w : List Bool) : (substitute w).count true = w.length + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [sub_cons]; cases b <;> simp [ih, List.count_cons] <;> omega

lemma take_sub_take (k : ℕ) (w : List Bool) :
    (substitute (w.take k)).take k = (substitute w).take k := by
  rcases le_or_gt w.length k with h | h
  · rw [List.take_of_length_le h]
  · conv_rhs => rw [← List.take_append_drop k w, sub_append]
    rw [List.take_append_of_le_length]
    rw [len_sub, List.length_take]; omega

lemma parse : ∀ (w q : List Bool), q ++ [true, true] <+: substitute w →
    ∃ p, p <+: w ∧ substitute p = q
  | [], q, h => by
    simp [substitute] at h
  | b :: w, [], _ => ⟨[], List.nil_prefix, rfl⟩
  | true :: w, c :: q, h => by
    rw [sub_cons] at h
    simp only [if_true] at h
    rcases q with _ | ⟨d, q⟩
    · simp at h
    rcases q with _ | ⟨e, q⟩
    · simp at h
    simp only [List.cons_append, List.cons_prefix_cons] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨p, hp, hq⟩ := parse w q h
    exact ⟨true :: p, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, by rw [sub_cons, hq]; rfl⟩
  | false :: w, c :: q, h => by
    rw [sub_cons] at h
    simp only [Bool.false_eq_true, if_false, List.cons_append, List.cons_prefix_cons,
      List.nil_append] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, hp, hq⟩ := parse w q h
    exact ⟨false :: p, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, by rw [sub_cons, hq]; rfl⟩

def W : ℕ → List Bool
  | 0 => [true]
  | m + 1 => substitute (W m)

lemma W_head : ∀ m, ∃ t, W m = true :: t
  | 0 => ⟨[], rfl⟩
  | m + 1 => by
    obtain ⟨t, ht⟩ := W_head m
    exact ⟨[true, false] ++ substitute t, by simp [W, ht, sub_cons]⟩

lemma W_len : ∀ m, m + 1 ≤ (W m).length
  | 0 => by simp [W]
  | m + 1 => by
    obtain ⟨t, ht⟩ := W_head m
    have := W_len m
    rw [ht] at this
    show m + 2 ≤ (substitute (W m)).length
    rw [ht, len_sub]; simp at this ⊢; omega

lemma sub_prefix {a b : List Bool} (h : a <+: b) : substitute a <+: substitute b := by
  obtain ⟨c, rfl⟩ := h
  rw [sub_append]; exact List.prefix_append _ _

lemma W_succ : ∀ m, W m <+: W (m + 1)
  | 0 => by simp [W, substitute]
  | m + 1 => sub_prefix (W_succ m)

lemma W_mono {m m' : ℕ} (h : m ≤ m') : W m <+: W m' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (W_succ _)

lemma approx_eq (k : ℕ) : ∀ m, prefixApprox k m = (W m).take k
  | 0 => rfl
  | m + 1 => by
    rw [prefixApprox, approx_eq k m, take_sub_take]; rfl

lemma take_of_prefix {a b : List Bool} (h : a <+: b) {k : ℕ} (hk : k ≤ a.length) :
    a.take k = b.take k := by
  rw [List.prefix_iff_eq_take.mp h, List.take_take]
  congr 1; omega

lemma fpp_eq {k m : ℕ} (hk : k ≤ (W m).length) : fixedPointPrefix k = (W m).take k := by
  rw [fixedPointPrefix, approx_eq,
    take_of_prefix (W_mono (le_max_left k m)) (by have := W_len k; omega),
    take_of_prefix (W_mono (le_max_right k m)) hk]

lemma fpp_len (k : ℕ) : (fixedPointPrefix k).length = k := by
  rw [fixedPointPrefix, approx_eq, List.length_take]
  have := W_len k; omega

lemma fpp_of_prefix {p : List Bool} {m : ℕ} (h : p <+: W m) : fixedPointPrefix p.length = p := by
  rw [fpp_eq h.length_le, ← List.prefix_iff_eq_take.mp h]

lemma two_prefix (r : List Bool) (h : 2 ≤ r.length) : [true, true] <+: substitute r := by
  rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at h
  · simp at h
  · rw [sub_cons, sub_cons]
    cases x <;> cases y <;> simp

lemma keyA (j : ℕ) :
    fixedPointPrefix (j + 2 * (fixedPointPrefix j).count true + 2) =
      substitute (fixedPointPrefix j) ++ [true, true] := by
  have hW := W_len (j + 2)
  have hj : fixedPointPrefix j = (W (j + 2)).take j := fpp_eq (by omega)
  have hpre : substitute (fixedPointPrefix j) ++ [true, true] <+: W (j + 3) := by
    show _ <+: substitute (W (j + 2))
    conv_rhs => rw [← List.take_append_drop j (W (j + 2)), sub_append]
    rw [← hj]
    exact (List.prefix_append_right_inj _).mpr (two_prefix _ (by simp; omega))
  have := fpp_of_prefix hpre
  rw [List.length_append, len_sub, fpp_len] at this
  exact this


lemma fpp_two : fixedPointPrefix 2 = [true, true] := by decide

lemma keyB {k : ℕ} (hk : 2 ≤ k) (hp : (fixedPointPrefix k).reverse = fixedPointPrefix k) :
    ∃ j, k = j + 2 * (fixedPointPrefix j).count true + 2 ∧
      (fixedPointPrefix j).reverse = fixedPointPrefix j := by
  have hWk := W_len k
  have hWk1 := W_len (k + 1)
  have e1 : fixedPointPrefix k = (W (k + 1)).take k := fpp_eq (by omega)
  have e2 : fixedPointPrefix 2 = (W (k + 1)).take 2 := fpp_eq (by omega)
  have h2 : (fixedPointPrefix k).take 2 = [true, true] := by
    rw [← fpp_two, e2, e1, List.take_take]; congr 1; omega
  set t := (fixedPointPrefix k).drop 2 with ht
  have hsplit : fixedPointPrefix k = [true, true] ++ t := by
    rw [← h2, List.take_append_drop]
  have hsplit2 : fixedPointPrefix k = t.reverse ++ [true, true] := by
    rw [← hp, hsplit]; simp
  have hpre : t.reverse ++ [true, true] <+: substitute (W k) := by
    rw [← hsplit2]
    show _ <+: W (k + 1)
    rw [e1]; exact List.take_prefix _ _
  obtain ⟨p, hpw, hsp⟩ := parse (W k) t.reverse hpre
  have hfp := fpp_of_prefix hpw
  refine ⟨p.length, ?_, ?_⟩
  · have hl := fpp_len k
    rw [hsplit2, List.length_append, ← hsp, len_sub] at hl
    rw [hfp]; simp at hl; omega
  · rw [hfp, ← pal_iff, hsp, ← hsplit2, hp]

def PC : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | n + 2 => ((PC n).1 + 2 * (PC n).2 + 2, (PC n).1 + (PC n).2 + 2)

lemma inv : ∀ n, (fixedPointPrefix (PC n).1).count true = (PC n).2
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := inv n
    have h1 : (PC (n + 2)).1 = (PC n).1 + 2 * (fixedPointPrefix (PC n).1).count true + 2 := by
      rw [ih]; rfl
    rw [h1, keyA, List.count_append, count_sub, fpp_len, ih]
    simp [PC]

lemma pal_char : ∀ k, (fixedPointPrefix k).reverse = fixedPointPrefix k ↔ ∃ n, (PC n).1 = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
    constructor
    · intro hp
      obtain ⟨j, hj, hpj⟩ := keyB hk hp
      obtain ⟨n, hn⟩ := (ih j (by omega)).mp hpj
      refine ⟨n + 2, ?_⟩
      have := inv n
      rw [hn] at this
      show (PC n).1 + 2 * (PC n).2 + 2 = k
      rw [hj, hn, this]
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · simp [PC] at hn; omega
      · simp [PC] at hn; omega
      have hc := inv n
      have hk' : k = (PC n).1 + 2 * (fixedPointPrefix (PC n).1).count true + 2 := by
        rw [hc, ← hn]; rfl
      have hpj := (ih (PC n).1 (by omega)).mpr ⟨n, rfl⟩
      rw [hk', keyA, pal_iff]; exact hpj

def S (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, a152113 j

lemma S_succ (n : ℕ) : S (n + 1) = S n + a152113 (n + 1) := by
  unfold S; rw [Finset.sum_Icc_succ_top (by omega)]

lemma S_rec : ∀ n, S (n + 4) = 2 * S (n + 2) + S n + 4
  | 0 => by decide
  | n + 1 => by
    have ih := S_rec n
    rw [S_succ (n + 4), S_succ (n + 2), S_succ n, ih]
    show _ + (2 * a152113 (n + 3) + a152113 (n + 1)) = _
    ring

lemma P_rec (n : ℕ) : (PC (n + 4)).1 = 2 * (PC (n + 2)).1 + (PC n).1 + 4 := by
  simp only [PC]; ring

lemma PS : ∀ n, (PC n).1 = S n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by rw [P_rec, S_rec, PS n, PS (n + 2)]

lemma a_pos : ∀ n, 1 ≤ a152113 (n + 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
    show 1 ≤ 2 * a152113 (n + 3) + a152113 (n + 1)
    have := a_pos n; omega

lemma S_mono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [S_succ]; have := a_pos n; omega

lemma pl_iff (k : ℕ) : palindromicLength k ↔ ∃ i, S (i + 1) = k := by
  unfold palindromicLength
  rw [pal_char]
  constructor
  · rintro ⟨hk, n, hn⟩
    rw [PS] at hn
    rcases n with _ | n
    · simp [S] at hn; omega
    · exact ⟨n, hn⟩
  · rintro ⟨i, rfl⟩
    refine ⟨?_, i + 1, PS _⟩
    have := S_mono (Nat.succ_pos i)
    simp [S] at this ⊢
    exact this

lemma nth_eq (i : ℕ) : Nat.nth palindromicLength i = S (i + 1) := by
  have hf : StrictMono (fun i => S (i + 1)) := fun a b h => S_mono (by omega)
  have hinf : ¬ (Set.ofPred palindromicLength).Finite := by
    intro hfin
    apply Set.infinite_range_of_injective hf.injective
    apply hfin.subset
    rintro _ ⟨j, rfl⟩
    exact (pl_iff _).mpr ⟨j, rfl⟩
  have hs : ∀ n, n ∈ {n : ℕ | ∀ hf : Set.Finite (Set.ofPred palindromicLength),
      n < hf.toFinset.card} := fun n hfin => absurd hfin hinf
  have := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := palindromicLength)
    (fun i => S (i + 1)) ?_ ?_ (hf.strictMonoOn _) (hs i)
  · exact this.symm
  · intro k hk
    obtain ⟨j, hj⟩ := (pl_iff k).mp hk
    exact ⟨j, hs j, hj⟩
  · intro j _
    exact (pl_iff _).mpr ⟨j, rfl⟩

theorem final : ∀ n : ℕ, 1 ≤ n →
    a098894 n = ∑ j ∈ Finset.Icc 1 n, a152113 j := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Nat.nth palindromicLength (m + 1 - 1) = S (m + 1)
  rw [Nat.add_sub_cancel, nth_eq]

end OMA.X

theorem OMA.solution : type_of% @OMA.S_oeis_a098894.main := OMA.X.final
