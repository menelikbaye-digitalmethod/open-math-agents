import OMAStatements.S_mo_229179
import Mathlib.Algebra.Colimit.Module

-- Problem: mo-229179 (statement written in this run, statements/mo-229179.lean)
-- Credit: @julianibarz

namespace OMA.Mo229179
open OMA.S_mo_229179

lemma extend_nonzero {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {x : M} (hx : x ∈ smulSubmodule (jacobsonRadical R) M) :
    ∀ p : R, p • x ≠ 0 →
      ∃ t : R × M, t.1 ∈ jacobsonRadical R ∧ (p * t.1) • t.2 ≠ 0 := by
  unfold smulSubmodule at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, y, rfl⟩ := hx
    exact fun p hp => ⟨(r, y), hr, by simpa only [mul_smul] using hp⟩
  | zero =>
    intro p hp
    exact (hp (smul_zero p)).elim
  | add x y hx hy ihx ihy =>
    intro p hp
    by_cases h : p • x = 0
    · exact ihy p (by simpa only [smul_add, h, zero_add] using hp)
    · exact ihx p h
  | smul c x hx ih =>
    intro p hp
    obtain ⟨⟨r, y⟩, hr, hn⟩ := ih (p * c) (by simpa only [mul_smul] using hp)
    refine ⟨(c * r, y), ?_, ?_⟩
    · intro s
      simpa only [mul_assoc] using hr (s * c)
    · simpa only [mul_assoc] using hn

lemma module_subsingleton {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (hT : IsLeftTNilpotent (jacobsonRadical R))
    (hM : smulSubmodule (jacobsonRadical R) M = ⊤) : Subsingleton M := by
  have vanish (x : M) : x = 0 := by
    by_contra hx
    -- Keep a prefix product together with an element it does not annihilate.
    let State := {s : R × M // s.1 • s.2 ≠ 0}
    let step (s : State) :=
      Classical.indefiniteDescription _
        (extend_nonzero (x := s.1.2) (by rw [hM]; exact Submodule.mem_top) s.1.1 s.2)
    let advance (s : State) : State :=
      ⟨(s.1.1 * (step s).1.1, (step s).1.2), (step s).2.2⟩
    let states : ℕ → State :=
      Nat.rec ⟨(1, x), by simpa only [one_smul] using hx⟩ (fun _ s => advance s)
    let a (n : ℕ) : R := (step (states n)).1.1
    have prod_eq (n : ℕ) : seqProd a n = (states n).1.1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change seqProd a n * a n = (states n).1.1 * a n
        rw [ih]
    obtain ⟨n, hn⟩ := hT a (fun n => (step (states n)).2.1)
    have h := (states n).2
    rw [← prod_eq n, hn, zero_smul] at h
    exact h rfl
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩


def transition {R : Type} [Ring R] (a : ℕ → R) (i j : ℕ) (hij : i ≤ j) : R →ₗ[R] R :=
  Nat.leRecOn (C := fun _ => R →ₗ[R] R) hij
    (fun {k} f => (LinearMap.mulRight R (a k)).comp f) LinearMap.id

lemma transition_self {R : Type} [Ring R] (a : ℕ → R) (i : ℕ) (r : R) :
    transition a i i le_rfl r = r := by
  simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]

lemma transition_succ {R : Type} [Ring R] (a : ℕ → R) {i j : ℕ} (hij : i ≤ j) (r : R) :
    transition a i (j + 1) (Nat.le_succ_of_le hij) r = transition a i j hij r * a j := by
  simp only [transition, Nat.leRecOn_succ hij, LinearMap.comp_apply, LinearMap.mulRight_apply]

lemma transition_system {R : Type} [Ring R] (a : ℕ → R) :
    DirectedSystem (fun _ : ℕ => R) (transition a · · ·) where
  map_self := fun {i} => transition_self a i
  map_map := by
    intro k j i hij hjk r
    induction k, hjk using Nat.le_induction with
    | base => rw [transition_self]
    | succ k hjk ih =>
      rw [transition_succ a hjk, transition_succ a (hij.trans hjk), ih]

lemma transition_from_zero {R : Type} [Ring R] (a : ℕ → R) (n : ℕ) (h : 0 ≤ n) :
    transition a 0 n h 1 = seqProd a n := by
  induction n with
  | zero => exact transition_self a 0 1
  | succ n ih =>
    rw [transition_succ a (Nat.zero_le n), seqProd, ih]

lemma radical_tnilpotent {R : Type} [Ring R]
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M],
      smulSubmodule (jacobsonRadical R) M = ⊤ → Subsingleton M) :
    IsLeftTNilpotent (jacobsonRadical R) := by
  intro a ha
  -- The image of 1 at stage i is a i times the image of 1 at stage i + 1.
  let _ := transition_system a
  let D := Module.DirectLimit (fun _ : ℕ => R) (transition a)
  let ι := Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (transition a)
  have step (i : ℕ) (r : R) : ι i r = ι (i + 1) (r * a i) := by
    have eq := Module.DirectLimit.of_f (G := fun _ : ℕ => R) (f := transition a)
      (hij := Nat.le_succ i) (x := r)
    change ι (i + 1) (transition a i (i + 1) (Nat.le_succ i) r) = ι i r at eq
    rw [transition_succ a (Nat.le_refl i), transition_self] at eq
    exact eq.symm
  have gen (i : ℕ) : ι i 1 ∈ smulSubmodule (jacobsonRadical R) D := by
    apply Submodule.subset_span
    refine ⟨a i, ha i, ι (i + 1) 1, ?_⟩
    rw [step i 1, one_mul, ← map_smul, smul_eq_mul, mul_one]
  have full : smulSubmodule (jacobsonRadical R) D = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, r, hr⟩ := Module.DirectLimit.exists_of x
    change ι i r = x at hr
    rw [← hr]
    have hr' := (smulSubmodule (jacobsonRadical R) D).smul_mem r (gen i)
    simpa only [← map_smul, smul_eq_mul, mul_one] using hr'
  have : Subsingleton D := h D full
  have hz : ι 0 (1 : R) = 0 := Subsingleton.elim _ _
  obtain ⟨j, hj, he⟩ := Module.DirectLimit.of.zero_exact hz
  exact ⟨j, (transition_from_zero a j hj).symm.trans he⟩

end OMA.Mo229179

theorem OMA.solution : type_of% @OMA.S_mo_229179.main := by
  intro R _
  constructor
  · intro hT M _ _ hM
    exact OMA.Mo229179.module_subsingleton hT hM
  · exact OMA.Mo229179.radical_tnilpotent
