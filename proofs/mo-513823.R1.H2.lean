import OMAReductions.R_mo_513823_R1
import Mathlib

open Finset

private lemma sq_mul_right {n : ℕ} (op : Fin n → Fin n → Fin n)
    (hdist : ∀ a b c, op (op a b) c = op (op a c) (op b c)) (a b : Fin n) :
    op (op a a) b = op (op a b) (op a b) :=
  hdist a a b

private lemma mul_sq_right {n : ℕ} (op : Fin n → Fin n → Fin n)
    (hcomm : ∀ a b, op a b = op b a)
    (hdist : ∀ a b c, op (op a b) c = op (op a c) (op b c)) (a b : Fin n) :
    op a (op b b) = op (op a b) (op a b) := by
  rw [hcomm a (op b b), sq_mul_right op hdist b a, hcomm b a]

private lemma sq_prod_idemp {n : ℕ} (op : Fin n → Fin n → Fin n)
    (hcomm : ∀ a b, op a b = op b a)
    (hdist : ∀ a b c, op (op a b) c = op (op a c) (op b c)) (a b : Fin n) :
    op (op (op a b) (op a b)) (op (op a b) (op a b)) = op (op a b) (op a b) := by
  set p := op a b
  have h1 : op (op b b) p = op b p := by
    rw [hcomm (op b b) p, hcomm b p]
    exact (hdist a b b).symm
  have h2 : op (op a (op b b)) p = op (op a p) (op (op b b) p) := hdist a (op b b) p
  have h3 : op a (op b b) = op p p := mul_sq_right op hcomm hdist a b
  have h4 : op (op p p) p = op p p := by
    calc
      op (op p p) p = op (op a (op b b)) p := by rw [h3]
      _ = op (op a p) (op (op b b) p) := h2
      _ = op (op a p) (op b p) := by rw [h1]
      _ = op (op a b) p := (hdist a b p).symm
      _ = op p p := rfl
  calc
    op (op p p) (op p p) = op (op p p) p := (hdist p p p).symm
    _ = op p p := h4

private lemma exists_equal_rows {n : ℕ} (op : Fin n → Fin n → Fin n)
    (hcomm : ∀ a b, op a b = op b a)
    (hdist : ∀ a b c, op (op a b) c = op (op a c) (op b c))
    (hnonid : ∃ a, op a a ≠ a) :
    ∃ a b : Fin n, a ≠ b ∧ ∀ x, op a x = op b x := by
  classical
  let sq : Fin n → Fin n := fun x => op x x
  by_cases hsq2 : ∃ a, sq (sq a) ≠ sq a
  · obtain ⟨a, ha⟩ := hsq2
    refine ⟨sq a, sq (sq a), ha.symm, fun x => ?_⟩
    have h1 : op (sq a) x = sq (op a x) := sq_mul_right op hdist a x
    have h2 : op (sq (sq a)) x = sq (sq (op a x)) := by
      calc
        op (sq (sq a)) x = sq (op (sq a) x) := sq_mul_right op hdist (sq a) x
        _ = sq (sq (op a x)) := by rw [h1]
    rw [h1, h2]
    exact (sq_prod_idemp op hcomm hdist a x).symm
  · push Not at hsq2
    let N : Finset (Fin n) := univ.filter (fun x => sq x ≠ x)
    have hN : N.Nonempty := by
      obtain ⟨a, ha⟩ := hnonid
      exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
    let Z : Fin n → Finset (Fin n) := fun u => univ.filter (fun x => sq (op u x) = op u x)
    have hself : ∀ u : Fin n, u ∈ Z u := fun u =>
      mem_filter.mpr ⟨mem_univ u, hsq2 u⟩
    have hmono : ∀ u v : Fin n, Z u ⊆ Z (op u v) := by
      intro u v x hx
      have hux : sq (op u x) = op u x := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ x, ?_⟩
      calc
        sq (op (op u v) x) = sq (op (op u x) (op v x)) := by rw [hdist u v x]
        _ = op (sq (op u x)) (op v x) := (sq_mul_right op hdist (op u x) (op v x)).symm
        _ = op (op u x) (op v x) := by rw [hux]
        _ = op (op u v) x := (hdist u v x).symm
    obtain ⟨u, huN, hmax⟩ := Finset.exists_max_image N (fun w => (Z w).card) hN
    have hu_all : ∀ x : Fin n, x ∈ Z u := by
      intro x
      by_contra hx
      have huxN : op u x ∈ N := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro heq
        exact hx (mem_filter.mpr ⟨mem_univ x, heq⟩)
      have hsub : Z u ⊆ Z (op u x) := hmono u x
      have hx_in : x ∈ Z (op u x) := by
        have hsub2 : Z x ⊆ Z (op x u) := hmono x u
        rw [hcomm x u] at hsub2
        exact hsub2 (hself x)
      have hssub : Z u ⊂ Z (op u x) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hx (h ▸ hx_in)⟩
      have hlt : (Z u).card < (Z (op u x)).card := card_lt_card hssub
      exact not_lt_of_ge (hmax (op u x) huxN) hlt
    have hu_ne : u ≠ sq u := (mem_filter.mp huN).2.symm
    refine ⟨u, sq u, hu_ne, fun x => ?_⟩
    have hux : sq (op u x) = op u x := (mem_filter.mp (hu_all x)).2
    calc
      op u x = sq (op u x) := hux.symm
      _ = op (sq u) x := (sq_mul_right op hdist u x).symm

theorem OMA.solution : OMA.R_mo_513823_R1.H2 := by
  classical
  intro n hn op hcomm hdist hnonid _
  obtain ⟨a, b, hab, hrow⟩ := exists_equal_rows op hcomm hdist hnonid
  refine ⟨a, b, hab, ?_⟩
  have hdiag : op a a = op b b := by
    calc
      op a a = op b a := hrow a
      _ = op a b := hcomm b a
      _ = op b b := hrow b
  have hcard : ∀ z : Fin n,
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card =
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card := by
    intro z
    refine Finset.card_bij (fun x _ => Equiv.swap a b x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hxb, hax⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro hswap
        have hx' : x = b := by
          have := congrArg (Equiv.swap a b) hswap
          simpa using this
        exact hxb hx'
      · by_cases hxa : x = a
        · subst hxa
          simp only [Equiv.swap_apply_left]
          exact hdiag.symm.trans hax
        · simp only [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          exact (hrow x).symm.trans hax
    · intro x₁ _ x₂ _ h
      exact (Equiv.swap a b).injective h
    · intro y hy
      obtain ⟨_, hya, hby⟩ := mem_filter.mp hy
      refine ⟨Equiv.swap a b y, ?_, by simp⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro hswap
        have hy' : y = a := by
          have := congrArg (Equiv.swap a b) hswap
          simpa using this
        exact hya hy'
      · by_cases hyb : y = b
        · subst hyb
          simp only [Equiv.swap_apply_right]
          exact hdiag.trans hby
        · simp only [Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact (hrow y).trans hby
  have hsum :
      (∑ z : Fin n, min
        (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
        (univ.filter (fun y => y ≠ a ∧ op b y = z)).card) = n - 1 := by
    calc
      (∑ z : Fin n, min
          (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
          (univ.filter (fun y => y ≠ a ∧ op b y = z)).card)
          = ∑ z : Fin n, (univ.filter (fun x => x ≠ b ∧ op a x = z)).card := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hcard z, min_self]
      _ = ∑ z : Fin n, ((univ.erase b).filter (fun x => op a x = z)).card := by
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 1
            ext x
            simp [mem_erase, and_comm]
      _ = (univ.erase b).card := by
            simpa using (Finset.card_eq_sum_card_fiberwise
              (f := op a) (s := univ.erase b) (t := univ) (fun _ _ => mem_univ _)).symm
      _ = n - 1 := by
            rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  omega
