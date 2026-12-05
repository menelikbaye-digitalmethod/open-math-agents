import OMAStatements.S_arxiv_2410_04069
import Mathlib

-- Lemma 2.2 of arXiv:2410.04069. The continuous function z -> d(z, T z) attains its minimum at
-- some p; proximality of (x, T x) makes the infimum 0, so T p = p. For a minimal point x with
-- positive orbit closure O, minimality gives T(O) = O, so the backward orbit also stays in O;
-- proximality of (x, p) then puts p in O, and the invariant set {p} must be all of O.

namespace OMA.Proof_arxiv_2410_04069

open OMA.S_arxiv_2410_04069 Filter

theorem fixed_minimal {X : Type*} [MetricSpace X] (T : X → X) (p : X) (hp : T p = p) :
    IsMinimalPoint T p := by
  have horb : closure (Set.range fun n : ℕ => T^[n] p) = {p} := by
    have : (Set.range fun n : ℕ => T^[n] p) = {p} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff, Function.iterate_fixed hp]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro h; exact ⟨0, h.symm⟩
    rw [this, closure_singleton]
  intro A _ hne _ hsub
  rw [horb] at hsub ⊢
  exact (Set.Nonempty.subset_singleton_iff hne).mp hsub

end OMA.Proof_arxiv_2410_04069

open OMA.S_arxiv_2410_04069 OMA.Proof_arxiv_2410_04069 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04069.main := by
  intro X _ _ _ T h
  obtain ⟨p, -, hpmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun z : X => dist z (T z)) (by fun_prop : Continuous fun z : X => dist z (T z)).continuousOn
  have hmin : ∀ a : X, dist p (T p) ≤ dist a (T a) := fun a => hpmin (Set.mem_univ a)
  have hp : T p = p := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have key : ∀ ε > 0, dist p (T p) < ε := by
      intro ε hε
      rcases h x (T x) with h1 | h1
      · obtain ⟨n, hn⟩ := (h1 ε hε).exists
        have e : T (T^[n] x) = T^[n] (T x) :=
          (Function.iterate_succ_apply' T n x).symm.trans (Function.iterate_succ_apply T n x)
        exact lt_of_le_of_lt (hmin _) (by rw [e]; exact hn)
      · obtain ⟨n, hn⟩ := (h1 ε hε).exists
        have hc : Function.Commute (⇑T) (⇑T.symm) := fun z => by simp
        have e : T (T.symm^[n] x) = T.symm^[n] (T x) := (hc.iterate_right n).eq x
        exact lt_of_le_of_lt (hmin _) (by rw [e]; exact hn)
    by_contra hne
    exact lt_irrefl _ (key _ (dist_pos.2 (Ne.symm hne)))
  have huniq : ∀ x : X, IsMinimalPoint T x → x = p := by
    intro x hx
    set O := closure (Set.range fun n : ℕ => T^[n] x) with hO
    have hxO : x ∈ O := subset_closure ⟨0, rfl⟩
    have hinv : T '' O ⊆ O := by
      refine (image_closure_subset_closure_image T.continuous).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩
    have hTO : T '' O = O :=
      hx (T '' O) ((isClosed_closure.isCompact.image T.continuous).isClosed)
        (Set.Nonempty.image _ ⟨x, hxO⟩) (Set.image_mono hinv) hinv
    have hback : ∀ n : ℕ, T.symm^[n] x ∈ O := by
      intro n
      induction n with
      | zero => exact hxO
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h2 : T.symm^[n] x ∈ T '' O := hTO.symm ▸ ih
        obtain ⟨z, hz, hzz⟩ := h2
        rw [← hzz]
        simpa using hz
    have hpO : p ∈ O := by
      rcases h x p with h1 | h1
      · rw [hO, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := (h1 ε hε).exists
        rw [Function.iterate_fixed hp] at hn
        exact ⟨_, ⟨n, rfl⟩, by rwa [dist_comm]⟩
      · have h3 : p ∈ closure O := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := (h1 ε hε).exists
          have hp' : T.symm p = p := by rw [T.symm_apply_eq, hp]
          rw [Function.iterate_fixed hp'] at hn
          exact ⟨_, hback n, by rwa [dist_comm]⟩
        rwa [isClosed_closure.closure_eq] at h3
    have h4 := hx {p} isClosed_singleton (Set.singleton_nonempty p) (by simp [hp])
      (by simpa using hpO)
    have h5 : x ∈ ({p} : Set X) := h4 ▸ hxO
    exact h5
  exact ⟨p, hp, fun q hq => huniq q (fixed_minimal T q hq), fixed_minimal T p hp, huniq⟩
