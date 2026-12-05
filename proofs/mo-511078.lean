import OMAStatements.S_mo_511078
import Mathlib

open Filter OMA.S_mo_511078

private theorem extend_member {α : Type} (E : ℕ → Set α)
    (s : ℕ → ℕ) (y : ℕ → α) (hs : StrictMono s) (hy : IsMember E s y) :
    (∃ x : ℕ → α, IsMember E id x ∧ ∀ᶠ k in atTop, x (s k) = y k) ↔
      ∀ᶠ n in atTop, (E n).Nonempty := by
  classical
  constructor
  · rintro ⟨x, hx, _⟩
    exact hx.mono fun n hn => ⟨x n, hn⟩
  · intro hne
    let z : ℕ → α := fun n => if h : (E n).Nonempty then h.choose else y 0
    have hz : IsMember E id z := hne.mono fun n hn => by
      change z n ∈ E n
      simpa [z, hn] using hn.choose_spec
    let x : ℕ → α := fun n =>
      if h : ∃ k, s k = n ∧ y k ∈ E n then y h.choose else z n
    refine ⟨x, ?_, ?_⟩
    · apply hz.mono
      intro n hn
      change x n ∈ E n
      by_cases h : ∃ k, s k = n ∧ y k ∈ E n
      · simpa [x, h] using h.choose_spec.2
      · simpa [x, h] using hn
    · apply hy.mono
      intro k hk
      have h : ∃ j, s j = s k ∧ y j ∈ E (s k) := ⟨k, rfl, hk⟩
      have he : h.choose = k := hs.injective h.choose_spec.1
      simp [x, h, he]

private theorem pull_uniform {α : Type} {E : ℕ → Set α} {f : ℕ → α → ℂ}
    (h : UniformlyBounded E f id) {s : ℕ → ℕ} (hs : StrictMono s) :
    UniformlyBounded E f s := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hs.tendsto_atTop.eventually hC⟩

private theorem uniform_of_hereditary {α : Type} (E : ℕ → Set α) (f : ℕ → α → ℂ)
    (h : ∀ s : ℕ → ℕ, StrictMono s → PointwiseBounded E f s) :
    UniformlyBounded E f id := by
  classical
  by_contra H
  have hbad (k N : ℕ) : ∃ n > N, ∃ a ∈ E n, (k : ℝ) < ‖f n a‖ := by
    have he : ¬ (∀ᶠ n in atTop, ∀ a ∈ E n, ‖f n a‖ ≤ (k : ℝ)) :=
      fun hc => H ⟨k, hc⟩
    obtain ⟨n, hn, hb⟩ := frequently_atTop.mp (not_eventually.mp he) (N + 1)
    push_neg at hb
    exact ⟨n, by omega, hb⟩
  choose next hgt hnext using hbad
  let s : ℕ → ℕ := Nat.rec (next 0 0) (fun k n => next (k + 1) n)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun k => hgt (k + 1) (s k)
  have hw (k : ℕ) : ∃ a ∈ E (s k), (k : ℝ) < ‖f (s k) a‖ := by
    cases k with
    | zero => exact hnext 0 0
    | succ k => exact hnext (k + 1) (s k)
  choose y hy hlarge using hw
  have hymem : IsMember E s y := Eventually.of_forall hy
  obtain ⟨C, hC⟩ := h s hs y hymem
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hm' : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
  exact (not_lt_of_ge (hN (max N m) (le_max_left N m)))
    (hm.trans_le (hm'.trans (hlarge (max N m)).le))

theorem OMA.solution : type_of% @OMA.S_mo_511078.main := by
  classical
  constructor
  · intro α E f
    have full (hne : ∀ᶠ n in atTop, (E n).Nonempty) (hp : PointwiseBounded E f id) :
        UniformlyBounded E f id := by
      apply uniform_of_hereditary E f
      intro s hs y hy
      obtain ⟨x, hx, heq⟩ := (extend_member E s y hs hy).mpr hne
      obtain ⟨C, hC⟩ := hp x hx
      refine ⟨C, ?_⟩
      have hCs : ∀ᶠ k in atTop, ‖f (s k) (x (s k))‖ ≤ C := hs.tendsto_atTop.eventually hC
      filter_upwards [hCs, heq] with k hk he
      simpa only [he] using hk
    refine ⟨extend_member E, ?_, full, ⟨uniform_of_hereditary E f, ?_⟩⟩
    · intro hp
      by_cases he : ∀ᶠ n in atTop, (E n).Nonempty
      · exact ⟨id, fun _ _ hab => hab, full he hp⟩
      · have ha (N : ℕ) : ∃ n > N, ¬ (E n).Nonempty := by
          obtain ⟨n, hn, h⟩ := frequently_atTop.mp (not_eventually.mp he) (N + 1)
          exact ⟨n, by omega, h⟩
        obtain ⟨s, hs, hse⟩ := Nat.exists_strictMono_subsequence ha
        exact ⟨s, hs, 0, Eventually.of_forall (fun k a ha => (hse k ⟨a, ha⟩).elim)⟩
    · intro hu s hs x hx
      obtain ⟨C, hC⟩ := pull_uniform hu hs
      refine ⟨C, ?_⟩
      filter_upwards [hC, hx] with k hk hmem
      exact hk (x k) hmem
  · let E : ℕ → Set Unit := fun n => if n % 2 = 0 then Set.univ else ∅
    let f : ℕ → Unit → ℂ := fun n _ => (n : ℂ)
    refine ⟨E, f, ?_, ?_⟩
    · intro x hx
      obtain ⟨N, hN⟩ := eventually_atTop.mp hx
      have hn : ¬ ((2 * N + 1) % 2 = 0) := by omega
      have hb := hN (2 * N + 1) (by omega)
      change x (2 * N + 1) ∈ E (2 * N + 1) at hb
      simp [E, hn] at hb
    · rintro ⟨C, hC⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp hC
      obtain ⟨m, hm⟩ := exists_nat_gt C
      let n := 2 * (N + m)
      have hn : n % 2 = 0 := by dsimp [n]; omega
      have hnN : N ≤ n := by dsimp [n]; omega
      have hnm : m ≤ n := by dsimp [n]; omega
      have hmem : () ∈ E (id n) := by simp [E, hn]
      have hb := hN n hnN () hmem
      have hb' : (n : ℝ) ≤ C := by simpa [f] using hb
      exact (not_lt_of_ge hb') (hm.trans_le (by exact_mod_cast hnm))
