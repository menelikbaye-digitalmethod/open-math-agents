import OMAStatements.S_arxiv_2310_05735

namespace OMA.P_arxiv_2310_05735

open OMA.S_arxiv_2310_05735

variable {Q : Type*} [LinearOrder Q] {op : Q → Q → Q}

theorem lt_iff (h : IsLeftOrderedInvolutoryQuandle op) (z x y : Q) :
    op z x < op z y ↔ x < y := by
  refine ⟨fun hlt => ?_, h.left_order x y z⟩
  by_contra hn
  rcases (not_lt.mp hn).lt_or_eq with h1 | h1
  · exact lt_asymm hlt (h.left_order y x z h1)
  · rw [h1] at hlt
    exact lt_irrefl _ hlt

theorem eq_iff (h : IsLeftOrderedInvolutoryQuandle op) (z x y : Q) :
    op z x = op z y ↔ x = y := by
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd he (h.left_order x y z h1).ne
  · exact h1
  · exact absurd he (h.left_order y x z h1).ne'

theorem iv_lt (h : IsLeftOrderedInvolutoryQuandle op) (x y : Q) :
    op y x < x ↔ x < y := by
  rw [← lt_iff h (op y x) (op y x) x, h.idem, h.invol]
  conv_lhs => rw [← h.idem y]
  rw [h.idem y]
  conv_lhs => rhs; rw [← h.idem y]
  exact lt_iff h y x y

theorem iv_gt (h : IsLeftOrderedInvolutoryQuandle op) (x y : Q) :
    x < op y x ↔ y < x := by
  rw [← lt_iff h (op y x) x (op y x), h.idem, h.invol]
  conv_lhs => lhs; rw [← h.idem y]
  exact lt_iff h y y x

theorem iv_eq (h : IsLeftOrderedInvolutoryQuandle op) (x y : Q) :
    op y x = x ↔ x = y := by
  constructor
  · intro he
    have h1 := h.invol y x
    rw [he, h.idem] at h1
    exact h1
  · intro he
    rw [he, h.idem]

theorem key (h : IsLeftOrderedInvolutoryQuandle op) (R : Q → Q → Prop) (hR : IsSymbol R) :
    (∀ z x y, R (op z x) (op z y) ↔ R x y) ∧ (∀ x y, R (op y x) x ↔ R x y) ∧
      (∀ x y, R y (op x y) ↔ R x y) := by
  rcases hR with rfl | rfl | rfl
  · refine ⟨eq_iff h, iv_eq h, fun x y => ?_⟩
    show y = op x y ↔ x = y
    rw [eq_comm, iv_eq h y x, eq_comm]
  · exact ⟨lt_iff h, iv_lt h, fun x y => iv_gt h y x⟩
  · exact ⟨fun z x y => lt_iff h z y x, fun x y => iv_gt h x y, fun x y => iv_lt h y x⟩

theorem iter_hom (h : IsLeftOrderedInvolutoryQuandle op) (x y : Q) (i : ℕ) (a b : Q) :
    (fun z => op (op z x) y)^[i] (op a b) =
      op ((fun z => op (op z x) y)^[i] a) ((fun z => op (op z x) y)^[i] b) := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    show op (op (op _ _) x) y = op (op (op _ x) y) (op (op _ x) y)
    rw [h.distrib _ _ x, h.distrib _ _ y]

end OMA.P_arxiv_2310_05735

open OMA.S_arxiv_2310_05735 OMA.P_arxiv_2310_05735 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_05735.main := by
  intro Q _ op h
  refine ⟨fun R hR x y => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · obtain ⟨k1, k2, -⟩ := key h R hR
    tfae_have 1 → 2 := fun ⟨z, hz⟩ => (k1 z x y).mp hz
    tfae_have 2 → 3 := fun hxy z => (k1 z x y).mpr hxy
    tfae_have 3 → 1 := fun hz => ⟨x, hz x⟩
    tfae_have 4 ↔ 2 := k2 x y
    tfae_finish
  · obtain ⟨-, -, k3⟩ := key h R hR
    have hX : ∀ i, (fun z => op (op z x) y)^[i + 1] x =
        op ((fun z => op (op z x) y)^[i] x) ((fun z => op (op z x) y)^[i] y) := by
      intro i
      rw [Function.iterate_succ_apply, ← iter_hom h]
      show (fun z => op (op z x) y)^[i] (op (op x x) y) = _
      rw [h.idem]
    have hY : ∀ i, (fun z => op (op z x) y)^[i + 1] y =
        op ((fun z => op (op z x) y)^[i] y) ((fun z => op (op z x) y)^[i + 1] x) := by
      intro i
      rw [hX, ← iter_hom h, ← iter_hom h, Function.iterate_succ_apply]
      show (fun z => op (op z x) y)^[i] (op (op y x) y) = _
      rw [h.distrib, h.idem]
    have hP : ∀ i : ℕ, R ((fun z => op (op z x) y)^[i] y) ((fun z => op (op z x) y)^[i + 1] x)
        ↔ R x y := by
      intro i
      induction i with
      | zero =>
        rw [hX]
        exact k3 x y
      | succ n ih =>
        rw [hX (n + 1), k3, hY n, k3]
        exact ih
    exact ⟨fun hxy i => (hP i).mpr hxy, fun hi => (hP 0).mp (hi 0)⟩
  · have step : ∀ R : Q → Q → Prop, IsSymbol R → R (s 0) (s 1) → ∀ i, R (s i) (s (i + 1)) := by
      intro R hR h0 i
      obtain ⟨-, -, k3⟩ := key h R hR
      induction i with
      | zero => exact h0
      | succ n ih =>
        rw [hs n]
        exact (k3 _ _).mpr ih
    rcases lt_trichotomy (s 0) (s 1) with h1 | h1 | h1
    · exact ⟨_, Or.inr (Or.inl rfl), step _ (Or.inr (Or.inl rfl)) h1⟩
    · exact ⟨_, Or.inl rfl, step _ (Or.inl rfl) h1⟩
    · exact ⟨_, Or.inr (Or.inr rfl), step _ (Or.inr (Or.inr rfl)) h1⟩
