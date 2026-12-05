import OMAStatements.S_mo_91417
import Mathlib

open OMA.S_mo_91417

private theorem prepend_append {A : Type} (a b : List A) (x : Word A) :
    prepend (a ++ b) x = prepend a (prepend b x) := by
  funext n
  unfold prepend
  simp only [List.length_append]
  split <;> rename_i h
  · split <;> rename_i h'
    · exact List.getElem_append_left h'
    · rw [dif_pos (by omega : n - a.length < b.length)]
      exact List.getElem_append_right (by omega)
  · rw [dif_neg (by omega : ¬ n < a.length), dif_neg (by omega : ¬ n - a.length < b.length)]
    congr 1
    omega

private theorem comparable {A : Type} {p q : List A} {x y : Word A}
    (h : prepend p x = prepend q y) (hl : p.length ≤ q.length) :
    p ++ q.drop p.length = q := by
  have ht : p = q.take p.length := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hl]
    · intro n hn hm
      have hnq : n < q.length := by omega
      have he := congrFun h n
      simp only [prepend, dif_pos hn, dif_pos hnq] at he
      simpa using he
  conv_lhs => rw [show p = q.take p.length from ht]
  simpa only [← ht] using List.take_append_drop p.length q

private theorem period {A : Type} {V : Language A} {v : List A} (hv : v ∈ positive V) :
    ∃ y ∈ omega V, y = prepend v y := by
  have hp : 0 < v.length := List.length_pos_iff.mpr hv.2
  let y : Word A := fun n => v[n % v.length]'(Nat.mod_lt _ hp)
  have hy : y = prepend v y := by
    funext n
    unfold prepend y
    split <;> rename_i h
    · simp [Nat.mod_eq_of_lt h]
    · have hh : n % v.length = (n - v.length) % v.length := by
        conv_lhs => rw [show n = (n - v.length) + v.length by omega]
        simp
      simp [hh]
  exact ⟨y, ⟨fun _ => v, fun _ => y, rfl, fun _ => ⟨hv, hy⟩⟩, hy⟩

private theorem omega_prepend {A : Type} {V : Language A} {v : List A} {y : Word A}
    (hv : v ∈ positive V) (hy : y ∈ omega V) : prepend v y ∈ omega V := by
  obtain ⟨b, t, h0, ht⟩ := hy
  refine ⟨Nat.rec v (fun n _ => b n), Nat.rec (prepend v y) (fun n _ => t n), rfl, ?_⟩
  intro n
  cases n with
  | zero => exact ⟨hv, by simp [h0]⟩
  | succ n => exact ht n

private theorem omega_star {A : Type} {V : Language A} {w : List A} {y : Word A}
    (hw : w ∈ KStar.kstar (positive V)) (hy : y ∈ omega V) : prepend w y ∈ omega V := by
  have aux (S : List (List A)) (hS : ∀ b ∈ S, b ∈ positive V) :
      prepend S.flatten y ∈ omega V := by
    induction S with
    | nil => change y ∈ omega V; exact hy
    | cons a S ih =>
      rw [List.flatten_cons, prepend_append]
      exact omega_prepend (hS a (by simp)) (ih (fun b hb => hS b (by simp [hb])))
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
  exact aux S hS

private theorem blocks {A : Type} {V : Language A} {b : ℕ → List A} {t : ℕ → Word A}
    (ht : ∀ n, b n ∈ positive V ∧ t n = prepend (b n) (t (n+1))) (n : ℕ) :
    ∃ w ∈ KStar.kstar (positive V), n ≤ w.length ∧ t 0 = prepend w (t n) := by
  induction n with
  | zero => exact ⟨[], Language.nil_mem_kstar _, by simp, by rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, hl, he⟩ := ih
    refine ⟨w ++ b n, ?_, ?_, ?_⟩
    · obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
      apply Language.mem_kstar.mpr
      refine ⟨S ++ [b n], by simp, ?_⟩
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hS a ha
      · exact (ht n).1
    · have := List.length_pos_iff.mpr (ht n).1.2
      simp only [List.length_append]
      omega
    · rw [prepend_append, ← (ht n).2, he]

private theorem term {A : Type} (U V : Language A) (p : List A) :
    p ∈ Prefixes (dot U (omega V)) ↔ (positive V).Nonempty ∧ p ∈ FinPrefixes (U * KStar.kstar (positive V)) := by
  constructor
  · rintro ⟨x, u, hu, y, ⟨b, t, h0, ht⟩, hxy⟩
    obtain ⟨w, hw, hl, he⟩ := blocks ht p.length
    have hh : prepend p x = prepend (u ++ w) (t p.length) := by
      rw [hxy, prepend_append, ← he, h0]
    refine ⟨⟨b 0, (ht 0).1⟩, (u ++ w).drop p.length, ?_⟩
    rw [comparable hh (by simp only [List.length_append]; omega)]
    exact Language.mem_mul.mpr ⟨u, hu, w, hw, rfl⟩
  · rintro ⟨⟨v, hv⟩, s, hs⟩
    obtain ⟨u, hu, w, hw, he⟩ := Language.mem_mul.mp hs
    obtain ⟨y, hy, _⟩ := period hv
    refine ⟨prepend s y, u, hu, prepend w y, omega_star hw hy, ?_⟩
    rw [← prepend_append, ← prepend_append, he]

theorem OMA.solution : type_of% @OMA.S_mo_91417.main := by
  intro A I _ U V
  ext p
  change (∃ x, prepend p x ∈ ⋃ i, dot (U i) (omega (V i))) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, (term (U i) (V i) p).mp ⟨x, hi⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (term (U i) (V i) p).mpr hi
    exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
