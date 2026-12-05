import OMAStatements.S_mo_141377

/-!
Proof. The recursion `states N B L` enumerates exactly the distance matrices, capped at `B`,
of the families `v : Fin N → Fin L → Bool` together with the zero word (index `none`): adding a
column adds its mismatch indicator to every entry, and `min B (min B a + δ) = min B (a + δ)` for
`δ ≤ 1`. With `B = 2W + 1` the cap changes none of the tested conditions (`d > 0`, `d = W`,
`d < 2W`, `2W ≤ d`), and a positive distance between distinct words is injectivity. So the
spectrum is exactly the set of attainable packing numbers, for every choice of parameters.
-/

namespace OMA.S_mo_141377

/-- The words indexed by `Option (Fin N)`, with `none` the zero word. -/
def ext {N L : ℕ} (v : Fin N → Fin L → Bool) (o : Option (Fin N)) : Fin L → Bool :=
  fun c => bits (fun i => v i c) o

/-- The capped distance matrix of `v`. -/
def capD {N L : ℕ} (B : ℕ) (v : Fin N → Fin L → Bool) : MatrixN N :=
  fun o o' => min B (distance (ext v o) (ext v o'))

theorem distance_succ {L : ℕ} (a b : Fin (L + 1) → Bool) :
    distance a b = distance (Fin.init a) (Fin.init b) +
      (if a (Fin.last L) = b (Fin.last L) then 0 else 1) := by
  unfold distance
  rw [Fin.sum_univ_castSucc]
  rfl

theorem cap_step {N L : ℕ} (B : ℕ) (v : Fin N → Fin (L + 1) → Bool) :
    capD B v = step B (capD B (fun i => Fin.init (v i))) (fun i => v i (Fin.last L)) := by
  funext o o'
  have h1 : ∀ o, Fin.init (ext v o) = ext (fun i => Fin.init (v i)) o := by
    intro o; funext c; cases o <;> rfl
  have h2 : ∀ o, ext v o (Fin.last L) = bits (fun i => v i (Fin.last L)) o := by
    intro o; cases o <;> rfl
  simp only [capD, step, distance_succ, h1, h2]
  split_ifs <;> omega

theorem states_iff (N B L : ℕ) (s : MatrixN N) :
    s ∈ states N B L ↔ ∃ v : Fin N → Fin L → Bool, s = capD B v := by
  induction L generalizing s with
  | zero =>
    simp only [states, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨fun _ c => c.elim0, ?_⟩
      funext o o'; simp [capD, distance]
    · rintro ⟨v, rfl⟩
      funext o o'; simp [capD, distance]
  | succ L ih =>
    simp only [states, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s', hs', u, rfl⟩
      obtain ⟨v', rfl⟩ := (ih s').1 hs'
      refine ⟨fun i => Fin.snoc (v' i) (u i), ?_⟩
      rw [cap_step]
      simp [Fin.init_snoc, Fin.snoc_last]
    · rintro ⟨v, rfl⟩
      exact ⟨_, (ih _).2 ⟨_, rfl⟩, _, (cap_step B v).symm⟩

theorem distance_eq_zero {L : ℕ} (a b : Fin L → Bool) : distance a b = 0 ↔ a = b := by
  unfold distance
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext c; have := h c (Finset.mem_univ c); split_ifs at this with hc; exact hc
  · rintro rfl c _; simp

theorem general (N L W D a : ℕ) (cs : Bool) :
    attainable N L W D a cs ↔ a ∈ spectrum N L W D cs := by
  unfold attainable spectrum
  simp only [Finset.mem_image, Finset.mem_filter, states_iff]
  have hpack : ∀ v : Fin N → Fin L → Bool,
      packing W (fun a b => capD (2 * W + 1) v (some a) (some b)) =
        packing W (fun i j => distance (v i) (v j)) := by
    intro v; unfold packing capD; congr 1
    apply Finset.filter_congr; intro A _
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    show 2 * W ≤ min (2 * W + 1) (distance (v i) (v j)) ↔ 2 * W ≤ distance (v i) (v j)
    omega
  have hdeg : ∀ v : Fin N → Fin L → Bool, ∀ i,
      degree cs W (fun a b => capD (2 * W + 1) v (some a) (some b)) i =
        degree cs W (fun i j => distance (v i) (v j)) i := by
    intro v i; unfold degree capD; congr 1
    apply Finset.filter_congr; intro j _
    show _ ∧ min (2 * W + 1) (distance (v i) (v j)) < 2 * W ↔ _ ∧ distance (v i) (v j) < 2 * W
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  constructor
  · rintro ⟨v, hinj, hW, hD, hp⟩
    refine ⟨capD (2 * W + 1) v, ⟨⟨v, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro i j hij
      show 0 < min (2 * W + 1) (distance (v i) (v j))
      have : distance (v i) (v j) ≠ 0 := fun h => hij (hinj ((distance_eq_zero _ _).1 h))
      omega
    · intro i
      show min (2 * W + 1) (distance (fun _ => false) (v i)) = W
      rw [hW i]; omega
    · intro i; rw [hdeg]; exact hD i
    · rw [hpack]; exact hp
  · rintro ⟨s, ⟨⟨v, rfl⟩, h0, hW, hD⟩, hp⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have := h0 i j hne
      change 0 < min (2 * W + 1) (distance (v i) (v j)) at this
      rw [hij, (distance_eq_zero _ _).2 rfl] at this
      omega
    · intro i
      have := hW i
      change min (2 * W + 1) (distance (fun _ => false) (v i)) = W at this
      omega
    · intro i; rw [← hdeg]; exact hD i
    · rw [← hpack]; exact hp

end OMA.S_mo_141377

open OMA.S_mo_141377 in
theorem OMA.solution : type_of% @OMA.S_mo_141377.main := by
  intro p k w N _ _ a cs
  exact general _ _ _ _ _ _
