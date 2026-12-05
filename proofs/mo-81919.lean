import OMAStatements.S_mo_81919
import Mathlib

namespace OMA.W252G

open OMA.S_mo_81919

def d (u v : ℤ × ℤ) : ℕ := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

theorem adj_iff (u v : ℤ × ℤ) : grid.Adj u v ↔ d u v = 1 := by
  unfold grid d
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩ <;> omega
  · intro h
    refine ⟨fun e => ?_, Or.inl h⟩
    subst e; simp at h

theorem le_len {u v : ℤ × ℤ} (p : grid.Walk u v) : d u v ≤ p.length := by
  induction p with
  | nil => simp [d]
  | cons h p ih =>
    rw [adj_iff] at h
    simp only [SimpleGraph.Walk.length_cons]
    unfold d at *
    omega

theorem ex_walk : ∀ n : ℕ, ∀ u v : ℤ × ℤ, d u v = n → ∃ p : grid.Walk u v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u v h
    have : u = v := by
      unfold d at h
      exact Prod.ext (by omega) (by omega)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro u v h
    obtain ⟨u', h1, h2⟩ : ∃ u' : ℤ × ℤ, d u u' = 1 ∧ d u' v = n := by
      unfold d at *
      rcases lt_trichotomy u.1 v.1 with c | c | c
      · exact ⟨(u.1 + 1, u.2), by simp, by simp; omega⟩
      · rcases lt_trichotomy u.2 v.2 with c' | c' | c'
        · exact ⟨(u.1, u.2 + 1), by simp, by simp; omega⟩
        · omega
        · exact ⟨(u.1, u.2 - 1), by simp, by simp; omega⟩
      · exact ⟨(u.1 - 1, u.2), by simp, by simp; omega⟩
    obtain ⟨p, hp⟩ := ih u' v h2
    exact ⟨SimpleGraph.Walk.cons ((adj_iff u u').2 h1) p, by simp [hp]⟩

theorem conn : grid.Connected := by
  have : Nonempty (ℤ × ℤ) := ⟨(0, 0)⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := ex_walk _ u v rfl
  exact ⟨p⟩

theorem dist_eq (u v : ℤ × ℤ) : grid.dist u v = d u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := ex_walk _ u v rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u v
    exact hp ▸ le_len p

def g (n : ℕ) (q : ℕ × ℕ) : ℤ × ℤ :=
  if q.1 = 0 then ((n : ℤ) - q.2, q.2)
  else if q.1 = 1 then (-(q.2 : ℤ), (n : ℤ) - q.2)
  else if q.1 = 2 then ((q.2 : ℤ) - n, -(q.2 : ℤ))
  else ((q.2 : ℤ), (q.2 : ℤ) - n)

theorem sphere_eq (n : ℕ) (hn : 1 ≤ n) :
    {w : ℤ × ℤ | w.1.natAbs + w.2.natAbs = n} =
      ((Finset.range 4 ×ˢ Finset.range n).image (g n) : Set (ℤ × ℤ)) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · intro h
    by_cases h0 : 0 < a ∧ 0 ≤ b
    · refine ⟨0, b.toNat, ⟨by omega, by omega⟩, ?_⟩
      simp only [g, if_pos]; ext <;> simp <;> omega
    by_cases h1 : a ≤ 0 ∧ 0 < b
    · refine ⟨1, (-a).toNat, ⟨by omega, by omega⟩, ?_⟩
      simp only [g]; ext <;> simp <;> omega
    by_cases h2 : a < 0 ∧ b ≤ 0
    · refine ⟨2, (-b).toNat, ⟨by omega, by omega⟩, ?_⟩
      simp only [g]; ext <;> simp <;> omega
    · refine ⟨3, a.toNat, ⟨by omega, by omega⟩, ?_⟩
      simp only [g]; ext <;> simp <;> omega
  · rintro ⟨q, r, ⟨hq, hr⟩, h⟩
    simp only [g] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem g_inj (n : ℕ) : Set.InjOn (g n) ((Finset.range 4 ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨q, r⟩ hqr ⟨q', r'⟩ hqr' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hqr hqr'
  simp only [g] at h
  simp only [Prod.mk.injEq]
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

end OMA.W252G

theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  refine ⟨OMA.W252G.conn, fun v n hn => ?_⟩
  have e : {w : ℤ × ℤ | OMA.S_mo_81919.grid.dist v w = n} =
      (fun w : ℤ × ℤ => (w.1 + v.1, w.2 + v.2)) '' {w : ℤ × ℤ | w.1.natAbs + w.2.natAbs = n} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, OMA.W252G.dist_eq, OMA.W252G.d, Set.mem_image, Prod.exists,
      Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a - v.1, b - v.2, by omega, by omega, by omega⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      omega
  rw [e, Set.ncard_image_of_injective _ (fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)),
    OMA.W252G.sphere_eq n hn, Set.ncard_coe_finset, Finset.card_image_of_injOn (OMA.W252G.g_inj n)]
  simp [mul_comm]

